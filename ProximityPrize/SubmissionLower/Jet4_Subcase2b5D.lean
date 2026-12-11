import ProximityPrize.SubmissionLower.Jet4_PrimaryBank
import ProximityPrize.SubmissionLower.Jet4_Step2Descent
import ProximityPrize.SubmissionLower.Jet4_Step3Descent
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4
import ProximityPrize.SubmissionLower.Jet4_TaylorChart5
import ProximityPrize.SubmissionLower.PortLow6

set_option Elab.async true
-- merged module: Jet4_Subcase2bCase2a
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# Dual-Bank `Row 4` Regular/Singular Handlers & `Case 2a` (`Jet4_Subcase2bCase2a`)

Module Group 4, Flat Extension of `Jet4_Subcase2bRow4.lean` (zero edits to frozen modules).

Provides:
1. **Section 1 (`MixedDegree6Slot3`, `DualBank2354`, `BKK4CutBoth5D`):**
   - `mixedDegree6_indep_01`, `mixedDegree6_scale_slot3`, `mixedDegree6_add_scale_slot3`:
     exact linearity of `mixedDegree6 (capFamily6 caps) P {2, 3, 4}` in slot 3 (`c3`) for `DimLE P 3`.
   - `bank8000_2354` (`s = 0`), `bank24000_2354` (`s = 2`), `IsKeptSurfaceBoth`, and
     `not_isKeptSurfaceBoth_cut` (the `Q_0^3` trick → single `⟨32160, 14001, 4320⟩`, `l_Z = 3`).
   - `bkk_4cut_both_5D_enext`: unified `useEnext = true` 5D BKK 4-cut combining `¬IsKeptSurfaceBoth`
     and `¬Invariant` in ONE disjoint `cycleComparison6` sum (`c3_base = (10720, 4667, 0)` shared
     disjointly + `2*p` add-on via `tangentCut` `v`-cancellation).
2. **Section 2 (`UniversalRow4Handlers`):**
   - `row4_regular_split_77`: routes kept invariant non-continued marks into `GoodSurface2b`,
     continued marks into `continued_marks_bound_gen_77`, and all remaining marks via `bkk_4cut_both_5D_enext`.
   - `row4_singular_split_77`: single `(F, separant F)` unique-`k(ZP)` handler covering all singular
     marks `Γ_sing(F)` without `deg_3(F)` recursion overhead!
   - `row4_nonpers_cut_77` & `row4_pers_list_cut_77`: bank cuts on `U_PR` / `U_8000_2354` with
     `decide +kernel` verified global linear rate bounds!
-/

namespace Koala6978.Jet4.Subcase2bCase2a

noncomputable section

open Polynomial Finset MvPolynomial
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal markIdeal cycleLength)
open K1_13_6_2_4 (pointIdeal cylinder sectionIdeal oldEmbedding DimLE OfDim LengthAt)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5 polyToGeneric)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder orderAt_hasseDeriv mem_support_hasseDeriv
  hasseDeriv_map VanishesTo exists_minimal_proper_hasse_cut mem_maximalIdeal_pow_of_vanishesTo
  principalCut_cycleLength_ge)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 evalAlg5
  jetPoint5Alg liftRow4To5 flowRow4To5 toAlg5
  cutCycle_bounds_77 cycleLength_intersection_ge_of_vanishesTo hasseDeriv_comp_vanishesTo
  allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5 allowed3_hasseDeriv allowed3_mono
  allowed3Row5_mono atJet_flowRow4To5)
open Koala6978.Jet4.Case2C (BJHCap Allowed3 Chamber3 capFamily6 zero_mem6 pow_support_cap6
  ambient_budget6 mixedDegree6 mixedDegree6_nonneg cycleComparison6 properCut6 divisorBound6
  bjhMix bjhScale bjhAdd bjhSum capSum6 diagonal_cap6 latticePoints6 chamber3_scale)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bRoute (enextPoly enextPoly_allowed3 enextPoly_mem_iff_membershipTest_mem
  evalAlg5_enextPoly_eq_zero)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface IsKeptFactor not_isKeptSurface_cut
  hasseDeriv_inBox inBox_of_support_subset_cols genToGeo_toGen cycleLength_comap_map_lt_p
  continued_marks_bound_gen_77)
open scoped BigOperators

/-! ## Section 1A: Linearity of `mixedDegree6` in Slot 3 (`{2, 3, 4}`) -/

section MixedDegree6Slot3

open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade Form squarefree gradedHilbert Represents forms_of_counts)
open Low48BentCycle (Family diagonalExponents gradedIdeal slot diagonalIdeal mixedDegree
  mixedDegree_eq diagonal_hilbert gradedIdeal_degree_le gradedIdeal_homogeneous)

private theorem chamber3_zero : Chamber3 (0, 0, 0) := ⟨by decide, by decide⟩

private theorem chamber3_add {a b : BJHCap} (ha : Chamber3 a) (hb : Chamber3 b) :
    Chamber3 (bjhAdd a b) := by
  unfold Chamber3 bjhAdd at *
  dsimp only
  exact ⟨by omega, by omega⟩

private theorem finrank_restrictSupport_eq_affineHilbert
    (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5Alg) (t : Grade) :
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
      (Ideal.Quotient.mkₐ GeoField P).toLinearMap) =
      MvPolynomial.affineHilbertFunction (diagonalIdeal B P t) 1 := by
  let S := diagonalExponents B t
  let R := MvPolynomial.restrictSupport GeoField S
  let q := Ideal.Quotient.mkₐ GeoField P
  let φ := MvPolynomial.monomialMap GeoField S
  let f : MvPolynomial S GeoField →ₐ[GeoField] GeoJets5Alg ⧸ P := q.comp φ
  have hker : RingHom.ker f.toRingHom = diagonalIdeal B P t := by
    ext x
    change (Ideal.Quotient.mk P) (φ x) = 0 ↔ φ x ∈ P
    exact Ideal.Quotient.eq_zero_iff_mem
  have hR_eq : (MvPolynomial.restrictTotalDegree S GeoField 1).map φ.toLinearMap = R := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      have hp' : p.totalDegree ≤ 1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
      have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := p.as_sum
      rw [hsum, map_sum] at hm
      obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have hs1 : s.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hp'
      have hφm : φ (MvPolynomial.monomial s (p.coeff s)) =
          MvPolynomial.monomial (s.sum fun u k => k • u.val) (p.coeff s) := by
        simp only [φ, MvPolynomial.monomialMap, MvPolynomial.aeval_monomial,
          MvPolynomial.algebraMap_eq, Finsupp.prod]
        rw [← MvPolynomial.monomial_zero']
        unfold Finsupp.sum
        clear hs hs1 hms hm hp hp' hsum
        induction s.support using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          rw [mul_left_comm, ih, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, one_pow, one_mul]
      change m ∈ (φ (MvPolynomial.monomial s (p.coeff s))).support at hms
      rw [hφm] at hms
      have hmeq : m = s.sum fun u k => k • u.val :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
      subst hmeq
      by_cases hs0 : s = 0
      · subst hs0; simp only [Finsupp.sum_zero_index]
        exact ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
      · obtain ⟨u, hu⟩ : ∃ u, u ∈ s.support := Finsupp.support_nonempty_iff.mpr hs0
        have hu1 : 1 ≤ s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
        have hsu : s u ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu).trans hs1
        have hseq : s = Finsupp.single u 1 := by
          ext v; by_cases hv : v = u
          · subst hv; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hv]
            by_contra hvn
            have hvm : v ∈ s.support := Finsupp.mem_support_iff.mpr hvn
            have h2 : s u + s v ≤ s.sum (fun _ k => k) := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => s w)
                (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hvm⟩)
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hv)] at this; exact this
            omega
        rw [hseq, Finsupp.sum_single_index (by simp : (0 : ℕ) • (u : Fin 5 →₀ ℕ) = 0), one_smul]
        exact u.property
    · intro p hp
      rw [MvPolynomial.mem_restrictSupport_iff] at hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      refine ⟨MvPolynomial.C (p.coeff m) * MvPolynomial.X ⟨m, hp hm⟩, ?_, ?_⟩
      · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
      · simp [φ, MvPolynomial.monomialMap, MvPolynomial.C_mul_monomial]
  have hmap_eq : R.map q.toLinearMap =
      (MvPolynomial.restrictTotalDegree S GeoField 1).map f.toLinearMap := by
    rw [← hR_eq, ← Submodule.map_comp]; rfl
  rw [hmap_eq]
  let g := (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap
  let hbar := Ideal.Quotient.lift (diagonalIdeal B P t) f.toRingHom (fun x hx => by
    rw [← hker] at hx; exact hx)
  have hbar_inj : Function.Injective hbar := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    rw [← hker, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hab
  let hbarL : (MvPolynomial S GeoField ⧸ diagonalIdeal B P t) →ₗ[GeoField] (GeoJets5Alg ⧸ P) :=
    { toFun := hbar
      map_add' := map_add hbar
      map_smul' := fun c x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change hbar (Ideal.Quotient.mk _ (c • x)) = c • hbar (Ideal.Quotient.mk _ x)
        simp only [hbar, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul] }
  have hcomp : f.toLinearMap = hbarL.comp g := by ext x; rfl
  rw [hcomp, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective hbarL hbar_inj _).symm.finrank_eq

/-- Monotonicity of `gradedHilbert` when `diagonalExponents B₁ t₁ ⊆ diagonalExponents B₂ t₂`. -/
private theorem gradedHilbert_le_of_diagonal_subset
    (B₁ B₂ : Family) [∀ i, Finite (B₁ i)] [∀ i, Finite (B₂ i)]
    (h0₁ : ∀ i, 0 ∈ B₁ i) (h0₂ : ∀ i, 0 ∈ B₂ i)
    (P : Ideal GeoJets5Alg) (t₁ t₂ : Grade)
    (hsub : diagonalExponents B₁ t₁ ⊆ diagonalExponents B₂ t₂) :
    gradedHilbert (slot B₁) (gradedIdeal B₁ P) t₁ ≤
      gradedHilbert (slot B₂) (gradedIdeal B₂ P) t₂ := by
  have h1 := diagonal_hilbert B₁ h0₁ P t₁ 1
  have h2 := diagonal_hilbert B₂ h0₂ P t₂ 1
  simp only [one_smul] at h1 h2
  rw [h1, h2, ← finrank_restrictSupport_eq_affineHilbert B₁ h0₁ P t₁,
    ← finrank_restrictSupport_eq_affineHilbert B₂ h0₂ P t₂]
  have : Module.Finite GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B₂ t₂)).map
      (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
    have : Finite (diagonalExponents B₂ t₂) := inferInstance
    let : Fintype (diagonalExponents B₂ t₂) := Fintype.ofFinite _
    have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (diagonalExponents B₂ t₂)) := by
      refine Module.Finite.of_surjective
        (Finsupp.linearCombination GeoField (fun m : diagonalExponents B₂ t₂ =>
          (⟨MvPolynomial.monomial m.val 1, by
            rw [MvPolynomial.mem_restrictSupport_iff]; intro s hs
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]; exact m.property⟩ :
            MvPolynomial.restrictSupport GeoField (diagonalExponents B₂ t₂)))) ?_
      intro ⟨p, hp⟩
      rw [MvPolynomial.mem_restrictSupport_iff] at hp
      refine ⟨Finsupp.equivFunOnFinite.symm (fun m => p.coeff m.val), Subtype.ext ?_⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Submodule.coe_sum]
      ext s
      rw [MvPolynomial.coeff_sum]
      simp only [SetLike.val_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases hs : s ∈ diagonalExponents B₂ t₂
      · rw [Finset.sum_eq_single ⟨s, hs⟩]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb (Subtype.ext h))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp (fun h => hs (hp h))).symm
        · intro b _; simp [show b.val ≠ s from fun h => hs (h ▸ b.property)]
    exact Module.Finite.map _ _
  have hle : MvPolynomial.restrictSupport GeoField (diagonalExponents B₁ t₁) ≤
      MvPolynomial.restrictSupport GeoField (diagonalExponents B₂ t₂) := fun p hp => by
    rw [MvPolynomial.mem_restrictSupport_iff] at hp ⊢
    exact hp.trans hsub
  exact Submodule.finrank_mono (Submodule.map_mono hle)

private theorem gradedHilbert_eq_of_diagonal_eq
    (B₁ B₂ : Family) [∀ i, Finite (B₁ i)] [∀ i, Finite (B₂ i)]
    (h0₁ : ∀ i, 0 ∈ B₁ i) (h0₂ : ∀ i, 0 ∈ B₂ i)
    (P : Ideal GeoJets5Alg) (t₁ t₂ : Grade)
    (heq : diagonalExponents B₁ t₁ = diagonalExponents B₂ t₂) :
    gradedHilbert (slot B₁) (gradedIdeal B₁ P) t₁ =
      gradedHilbert (slot B₂) (gradedIdeal B₂ P) t₂ :=
  le_antisymm
    (gradedHilbert_le_of_diagonal_subset B₁ B₂ h0₁ h0₂ P t₁ t₂ heq.le)
    (gradedHilbert_le_of_diagonal_subset B₂ B₁ h0₂ h0₁ P t₂ t₁ heq.symm.le)

private theorem exists_form_of_family (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5Alg) :
    ∃ p : Form, Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t) := by
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (slot B) (gradedIdeal B P) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B P) le_rfl
  exact ⟨p, hp⟩

/-- If two degree-`≤ 3` polynomials `f, g : Polynomial ℚ` satisfy `g.eval n ≤ f.eval n ≤ g.eval n + r.eval n`
    for all `n ≥ N` where `r.natDegree ≤ 2`, then `f.coeff 3 = g.coeff 3`. -/
private theorem poly_coeff3_eq_of_sandwich {f g r : Polynomial ℚ}
    (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3) (hr : r.natDegree ≤ 2)
    (N : ℕ) (hsw : ∀ n : ℕ, N ≤ n → g.eval (n : ℚ) ≤ f.eval (n : ℚ) ∧ f.eval (n : ℚ) ≤ g.eval (n : ℚ) + r.eval (n : ℚ)) :
    f.coeff 3 = g.coeff 3 := by
  set d := f - g
  have hd : d.natDegree ≤ 3 := Polynomial.natDegree_sub_le_of_le hf hg
  have hdeval (n : ℕ) : d.eval (n : ℚ) =
      d.coeff 3 * (n : ℚ) ^ 3 + d.coeff 2 * (n : ℚ) ^ 2 + d.coeff 1 * (n : ℚ) + d.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one]
    ring
  have hreval (n : ℕ) : r.eval (n : ℚ) =
      r.coeff 2 * (n : ℚ) ^ 2 + r.coeff 1 * (n : ℚ) + r.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one]
    ring
  have hd3 : d.coeff 3 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · set c : ℚ := -d.coeff 3
      have hc : 0 < c := by linarith
      set Kq : ℚ := |d.coeff 2| + |d.coeff 1| + |d.coeff 0| + 1
      obtain ⟨M, hM⟩ := exists_nat_gt (Kq / c)
      set n := max N (max M 1)
      have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans (le_max_right M 1) (le_max_right N _)
      have hnN : N ≤ n := le_max_left _ _
      have hnM : Kq / c < (n : ℚ) := lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left M 1) (le_max_right N _))
      have hcn : Kq < c * (n : ℚ) := by linarith [(div_lt_iff₀ hc).mp hnM]
      have h0 : 0 ≤ d.eval (n : ℚ) := by
        have := (hsw n hnN).1
        simp only [d, Polynomial.eval_sub]; linarith
      rw [hdeval n] at h0
      have h2 : d.coeff 2 * (n : ℚ) ^ 2 ≤ |d.coeff 2| * (n : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h1 : d.coeff 1 * (n : ℚ) ≤ |d.coeff 1| * (n : ℚ) ^ 2 := by
        have : (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
        nlinarith [le_abs_self (d.coeff 1), abs_nonneg (d.coeff 1)]
      have h0' : d.coeff 0 ≤ |d.coeff 0| * (n : ℚ) ^ 2 := by
        have : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
        nlinarith [le_abs_self (d.coeff 0), abs_nonneg (d.coeff 0)]
      have htop : (n : ℚ) ^ 2 * Kq < (n : ℚ) ^ 2 * (c * (n : ℚ)) :=
        mul_lt_mul_of_pos_left hcn (by positivity)
      nlinarith [show d.coeff 3 = -c by linarith]
    · set c : ℚ := d.coeff 3
      have hc : 0 < c := hpos
      set Kq : ℚ := |r.coeff 2 - d.coeff 2| + |r.coeff 1 - d.coeff 1| + |r.coeff 0 - d.coeff 0| + 1
      obtain ⟨M, hM⟩ := exists_nat_gt (Kq / c)
      set n := max N (max M 1)
      have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans (le_max_right M 1) (le_max_right N _)
      have hnN : N ≤ n := le_max_left _ _
      have hnM : Kq / c < (n : ℚ) := lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left M 1) (le_max_right N _))
      have hcn : Kq < c * (n : ℚ) := by linarith [(div_lt_iff₀ hc).mp hnM]
      have hle : d.eval (n : ℚ) ≤ r.eval (n : ℚ) := by
        have := (hsw n hnN).2
        simp only [d, Polynomial.eval_sub]; linarith
      rw [hdeval n, hreval n] at hle
      have h2 : (r.coeff 2 - d.coeff 2) * (n : ℚ) ^ 2 ≤ |r.coeff 2 - d.coeff 2| * (n : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h1 : (r.coeff 1 - d.coeff 1) * (n : ℚ) ≤ |r.coeff 1 - d.coeff 1| * (n : ℚ) ^ 2 := by
        have : (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
        nlinarith [le_abs_self (r.coeff 1 - d.coeff 1), abs_nonneg (r.coeff 1 - d.coeff 1)]
      have h0' : (r.coeff 0 - d.coeff 0) ≤ |r.coeff 0 - d.coeff 0| * (n : ℚ) ^ 2 := by
        have : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
        nlinarith [le_abs_self (r.coeff 0 - d.coeff 0), abs_nonneg (r.coeff 0 - d.coeff 0)]
      have htop : (n : ℚ) ^ 2 * Kq < (n : ℚ) ^ 2 * (c * (n : ℚ)) :=
        mul_lt_mul_of_pos_left hcn (by positivity)
      nlinarith
  rw [Polynomial.coeff_sub] at hd3
  linarith

/-- Evaluate a `Form` (`MvPolynomial (Fin 5) ℚ`) along `(t0, t1, a*X, b*X, c*X)` as a univariate polynomial in `X`,
    and extract its `X^3` coefficient when `p.totalDegree ≤ 3`. -/
private def line234 (p : Form) (t0 t1 a b c : ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval ![Polynomial.C t0, Polynomial.C t1,
    Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X, Polynomial.C c * Polynomial.X] p

private theorem grade5_apply (a b c d e : ℕ) (i : Fin 5) :
    (Finsupp.equivFunOnFinite.symm ![a, b, c, d, e] : Grade) i = ![a, b, c, d, e] i := rfl

private theorem eval_aeval_poly_form (p : Form) (f : Fin 5 → Polynomial ℚ) (x : ℚ) :
    (MvPolynomial.aeval f p).eval x = MvPolynomial.eval (fun i => (f i).eval x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b iha ihb => simp only [map_add, Polynomial.eval_add, iha, ihb]
  | mul_X a i ih => simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

private theorem eval_aeval_form (p : Form) (f : Fin 5 → Form) (v : Fin 5 → ℚ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) = MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | mul_X a i ih => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

private theorem line234_eval (p : Form) (t0 t1 a b c x : ℚ) :
    (line234 p t0 t1 a b c).eval x = MvPolynomial.eval ![t0, t1, a * x, b * x, c * x] p := by
  unfold line234
  rw [eval_aeval_poly_form]
  refine congrArg (fun v => MvPolynomial.eval v p) ?_
  ext i; fin_cases i <;> simp

private theorem line234_natDegree_le (p : Form) (hp : p.totalDegree ≤ 3) (t0 t1 a b c : ℚ) :
    (line234 p t0 t1 a b c).natDegree ≤ 3 := by
  unfold line234
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : m.sum (fun _ k => k) ≤ 3 := (MvPolynomial.le_totalDegree hm).trans hp
  calc ∑ i ∈ m.support, ((![Polynomial.C t0, Polynomial.C t1, Polynomial.C a * Polynomial.X,
          Polynomial.C b * Polynomial.X, Polynomial.C c * Polynomial.X] i) ^ m i).natDegree
      ≤ ∑ i ∈ m.support, m i := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Polynomial.natDegree_pow_le).trans ?_
        have h1 : (![Polynomial.C t0, Polynomial.C t1, Polynomial.C a * Polynomial.X,
            Polynomial.C b * Polynomial.X, Polynomial.C c * Polynomial.X] i).natDegree ≤ 1 := by
          fin_cases i
          · simp
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left _ h1).trans (by simp)
    _ ≤ 3 := hsum

private theorem line234_coeff3 (p : Form) (hp : p.totalDegree ≤ 3) (t0 t1 a b c : ℚ) :
    (line234 p t0 t1 a b c).coeff 3 =
      ∑ m ∈ p.support.filter (fun m => m 2 + m 3 + m 4 = 3),
        p.coeff m * a ^ m 2 * b ^ m 3 * c ^ m 4 := by
  unfold line234
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm (m : Fin 5 →₀ ℕ) (hm : m ∈ p.support) :
      (MvPolynomial.aeval ![Polynomial.C t0, Polynomial.C t1, Polynomial.C a * Polynomial.X,
        Polynomial.C b * Polynomial.X, Polynomial.C c * Polynomial.X]
        (MvPolynomial.monomial m (p.coeff m))).coeff 3 =
      if m 2 + m 3 + m 4 = 3 then p.coeff m * a ^ m 2 * b ^ m 3 * c ^ m 4 else 0 := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpow : ∀ (r : ℚ) (k : ℕ), (Polynomial.C r * Polynomial.X) ^ k = Polynomial.C (r ^ k) * Polynomial.X ^ k := by
      intro r k; rw [mul_pow, ← map_pow]
    rw [hpow, hpow, hpow, ← map_pow, ← map_pow]
    have hrew : Polynomial.C (p.coeff m) * (Polynomial.C (t0 ^ m 0) * Polynomial.C (t1 ^ m 1) *
        (Polynomial.C (a ^ m 2) * Polynomial.X ^ m 2) * (Polynomial.C (b ^ m 3) * Polynomial.X ^ m 3) *
        (Polynomial.C (c ^ m 4) * Polynomial.X ^ m 4)) =
        Polynomial.C (p.coeff m * t0 ^ m 0 * t1 ^ m 1 * a ^ m 2 * b ^ m 3 * c ^ m 4) *
          Polynomial.X ^ (m 2 + m 3 + m 4) := by
      simp only [map_mul, pow_add]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    have htot : m 0 + m 1 + m 2 + m 3 + m 4 ≤ 3 := by
      have h := (MvPolynomial.le_totalDegree hm).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at h; omega
    by_cases h3 : m 2 + m 3 + m 4 = 3
    · rw [ite_eq_left h3.symm, ite_eq_left h3]
      have hm0 : m 0 = 0 := by omega
      have hm1 : m 1 = 0 := by omega
      rw [hm0, hm1, pow_zero, pow_zero, mul_one, mul_one]
    · rw [ite_eq_right (Ne.symm h3), ite_eq_right h3]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun m hm => hterm m hm

/-- Extracting `p.coeff (squarefree {2, 3, 4})` from the 8 values of `(line234 p t0 t1 a b c).coeff 3`
    on `(a, b, c) ∈ {0, 1}^3` (actually `a, b, c ∈ {1, 2}`: `∑_{u,v,w ∈ {1,2}} (-1)^(6-u-v-w) ...`). -/
private theorem coeff_sq234_eq_of_line234_coeff3_eq {p q : Form}
    (hp : p.totalDegree ≤ 3) (hq : q.totalDegree ≤ 3) (t0 t1 s0 s1 : ℚ)
    (heq : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (line234 p t0 t1 a b c).coeff 3 = (line234 q s0 s1 a b c).coeff 3) :
    p.coeff (squarefree ({2, 3, 4} : Finset (Fin 5))) =
      q.coeff (squarefree ({2, 3, 4} : Finset (Fin 5))) := by
  -- Alternating sum over `(a, b, c) ∈ {1, 2}^3`: for `m2 + m3 + m4 = 3`:
  -- `∑_{a,b,c ∈ {1,2}} (-1)^(a+b+c) * a^m2 * b^m3 * c^m4 = (2^m2 - 1)*(2^m3 - 1)*(2^m4 - 1)`
  -- which is `1` iff `m2 = m3 = m4 = 1`, and `0` whenever any of `m2, m3, m4` is `0`!
  have halt (r : Form) (hr : r.totalDegree ≤ 3) (u0 u1 : ℚ) :
      (∑ a ∈ ({1, 2} : Finset ℕ), ∑ b ∈ ({1, 2} : Finset ℕ), ∑ c ∈ ({1, 2} : Finset ℕ),
        (-1 : ℚ) ^ (a + b + c) * (line234 r u0 u1 a b c).coeff 3) =
      r.coeff (squarefree ({2, 3, 4} : Finset (Fin 5))) := by
    have hrw : ∀ a b c : ℕ, (-1 : ℚ) ^ (a + b + c) * (line234 r u0 u1 a b c).coeff 3 =
        ∑ m ∈ r.support.filter (fun m => m 2 + m 3 + m 4 = 3),
          r.coeff m * (((-1 : ℚ) ^ a * (a : ℚ) ^ m 2) * ((-1 : ℚ) ^ b * (b : ℚ) ^ m 3) *
            ((-1 : ℚ) ^ c * (c : ℚ) ^ m 4)) := by
      intro a b c
      rw [line234_coeff3 r hr u0 u1 a b c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [pow_add, pow_add]; ring
    simp_rw [hrw]
    trans ∑ m ∈ r.support.filter (fun m => m 2 + m 3 + m 4 = 3),
        r.coeff m * (((2 : ℚ) ^ m 2 - 1) * ((2 : ℚ) ^ m 3 - 1) * ((2 : ℚ) ^ m 4 - 1))
    · simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      norm_num; ring
    · set sq : Fin 5 →₀ ℕ := squarefree ({2, 3, 4} : Finset (Fin 5))
      have hsq_app : sq 0 = 0 ∧ sq 1 = 0 ∧ sq 2 = 1 ∧ sq 3 = 1 ∧ sq 4 = 1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [sq, K1_13_6_2_4_1.squarefree_apply]
      have honly (m : Fin 5 →₀ ℕ) (hm : m ∈ r.support.filter (fun m => m 2 + m 3 + m 4 = 3)) :
          r.coeff m * (((2 : ℚ) ^ m 2 - 1) * ((2 : ℚ) ^ m 3 - 1) * ((2 : ℚ) ^ m 4 - 1)) =
          if m = sq then r.coeff sq else 0 := by
        have hmf := Finset.mem_filter.mp hm
        have htot : m 0 + m 1 + m 2 + m 3 + m 4 ≤ 3 := by
          have h := (MvPolynomial.le_totalDegree hmf.1).trans hr
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at h; omega
        by_cases h111 : m 2 = 1 ∧ m 3 = 1 ∧ m 4 = 1
        · have hm0 : m 0 = 0 := by omega
          have hm1 : m 1 = 0 := by omega
          have hmeq : m = sq := by
            ext i; fin_cases i
            · exact hm0.trans hsq_app.1.symm
            · exact hm1.trans hsq_app.2.1.symm
            · exact h111.1.trans hsq_app.2.2.1.symm
            · exact h111.2.1.trans hsq_app.2.2.2.1.symm
            · exact h111.2.2.trans hsq_app.2.2.2.2.symm
          subst hmeq; rw [if_pos rfl, h111.1, h111.2.1, h111.2.2]; norm_num
        · have hzero : m 2 = 0 ∨ m 3 = 0 ∨ m 4 = 0 := by omega
          have hne : m ≠ sq := fun h => h111 (h ▸ ⟨hsq_app.2.2.1, hsq_app.2.2.2.1, hsq_app.2.2.2.2⟩)
          rw [if_neg hne]
          rcases hzero with h0 | h0 | h0 <;> simp [h0]
      rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (MvPolynomial.notMem_support_iff.mp (fun hc =>
          hmem (Finset.mem_filter.mpr ⟨hc, by omega⟩))).symm
  rw [← halt p hp t0 t1, ← halt q hq s0 s1]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  have ha1 : 1 ≤ a := by simp at ha; omega
  have hb1 : 1 ≤ b := by simp at hb; omega
  have hc1 : 1 ≤ c := by simp at hc; omega
  rw [heq a b c ha1 hb1 hc1]

/-- **Slot-`{0,1}` Independence (`mixedDegree6_indep_01`):**
    For `DimLE P 3` and `0 < (caps 2).1 ∧ 0 < (caps 2).2.1 ∧ 0 < (caps 2).2.2`,
    `mixedDegree6 (capFamily6 caps) P {2, 3, 4}` depends ONLY on `caps 2, caps 3, caps 4`! -/
theorem mixedDegree6_indep_01 (caps : Fin 5 → BJHCap) (hch : ∀ i, Chamber3 (caps i))
    (hc2 : 0 < (caps 2).1 ∧ 0 < (caps 2).2.1 ∧ 0 < (caps 2).2.2)
    (P : Ideal GeoJets5Alg) (hdim : DimLE P 3) :
    let caps0 : Fin 5 → BJHCap := ![(0, 0, 0), (0, 0, 0), caps 2, caps 3, caps 4]
    mixedDegree6 (capFamily6 caps) P {2, 3, 4} =
      mixedDegree6 (capFamily6 caps0) P {2, 3, 4} := by
  intro caps0
  have hch0 : ∀ i, Chamber3 (caps0 i) := fun i => by
    fin_cases i
    · exact chamber3_zero
    · exact chamber3_zero
    · exact hch 2
    · exact hch 3
    · exact hch 4
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have h00 (i : Fin 5) : 0 ∈ capFamily6 caps0 i := zero_mem6 (caps0 i)
  obtain ⟨p, hp⟩ := exists_form_of_family (capFamily6 caps) P
  obtain ⟨q, hq⟩ := exists_form_of_family (capFamily6 caps0) P
  have hdp : p.totalDegree ≤ 3 := gradedIdeal_degree_le _ P hdim hp (fun t _ n => diagonal_hilbert _ h0 P t n)
  have hdq : q.totalDegree ≤ 3 := gradedIdeal_degree_le _ P hdim hq (fun t _ n => diagonal_hilbert _ h00 P t n)
  unfold mixedDegree6
  rw [mixedDegree_eq _ P {2, 3, 4} hp (fun t _ n => diagonal_hilbert _ h0 P t n),
    mixedDegree_eq _ P {2, 3, 4} hq (fun t _ n => diagonal_hilbert _ h00 P t n)]
  congr 2
  obtain ⟨Np, hNp⟩ := hp
  obtain ⟨Nq, hNq⟩ := hq
  set N := max (max Np Nq) 1
  -- Fix `t0 = N, t1 = N`!
  apply coeff_sq234_eq_of_line234_coeff3_eq hdp hdq N N N N
  intro a b c ha hb hc
  set M : ℕ := N * ((caps 0).1 + (caps 0).2.1 + (caps 0).2.2 + (caps 1).1 + (caps 1).2.1 + (caps 1).2.2) + 1
  -- Define shifted polynomial `q_shift(n) = q(N, N, a*n + M, b*n, c*n)` and `r = q_shift - line234 q N N a b c`.
  let qShift : Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.C (N : ℚ), Polynomial.C (N : ℚ),
      Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ),
      Polynomial.C (b : ℚ) * Polynomial.X, Polynomial.C (c : ℚ) * Polynomial.X] q
  let r : Polynomial ℚ := qShift - line234 q N N a b c
  have hqShift_eval (n : ℕ) : qShift.eval (n : ℚ) =
      MvPolynomial.eval ![(N : ℚ), (N : ℚ), (a : ℚ) * n + M, (b : ℚ) * n, (c : ℚ) * n] q := by
    unfold qShift
    rw [eval_aeval_poly_form]
    refine congrArg (fun v => MvPolynomial.eval v q) ?_
    ext i; fin_cases i <;> simp
  have hqShift_deg : qShift.natDegree ≤ 3 := by
    unfold qShift
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hsum : m.sum (fun _ k => k) ≤ 3 := (MvPolynomial.le_totalDegree hm).trans hdq
    calc ∑ i ∈ m.support, _ ≤ ∑ i ∈ m.support, m i := by
          refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans ?_
          have h1 : (![Polynomial.C (N : ℚ), Polynomial.C (N : ℚ),
              Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ),
              Polynomial.C (b : ℚ) * Polynomial.X, Polynomial.C (c : ℚ) * Polynomial.X] i).natDegree ≤ 1 := by
            fin_cases i
            · simp
            · simp
            · exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_left _ h1).trans (by simp)
      _ ≤ 3 := hsum
  have hr_deg : r.natDegree ≤ 2 := by
    have hr3 : r.natDegree ≤ 3 := Polynomial.natDegree_sub_le_of_le
      hqShift_deg (line234_natDegree_le q hdq N N a b c)
    have hc3 : r.coeff 3 = 0 := by
      -- Compare `qShift.coeff 3` and `(line234 q N N a b c).coeff 3` term by term!
      rw [Polynomial.coeff_sub]
      suffices hEq : qShift.coeff 3 = (line234 q N N a b c).coeff 3 by linarith
      rw [line234_coeff3 q hdq N N a b c]
      unfold qShift
      conv_lhs => rw [q.as_sum]
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_filter]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have htot : m 0 + m 1 + m 2 + m 3 + m 4 ≤ 3 := by
        have h := (MvPolynomial.le_totalDegree hm).trans hdq
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at h; omega
      have hpow (x : ℚ) (k : ℕ) : (Polynomial.C x * Polynomial.X) ^ k = Polynomial.C (x ^ k) * Polynomial.X ^ k := by
        rw [mul_pow, ← map_pow]
      rw [hpow, hpow, ← map_pow, ← map_pow]
      have hrew : Polynomial.C (q.coeff m) * (Polynomial.C ((N : ℚ) ^ m 0) * Polynomial.C ((N : ℚ) ^ m 1) *
          (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ m 2 *
          (Polynomial.C ((b : ℚ) ^ m 3) * Polynomial.X ^ m 3) *
          (Polynomial.C ((c : ℚ) ^ m 4) * Polynomial.X ^ m 4)) =
          Polynomial.C (q.coeff m * (N : ℚ) ^ m 0 * (N : ℚ) ^ m 1 * (b : ℚ) ^ m 3 * (c : ℚ) ^ m 4) *
            ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ m 2 *
              Polynomial.X ^ (m 3 + m 4)) := by
        simp only [map_mul, pow_add]; ring
      rw [hrew, Polynomial.coeff_C_mul]
      have hdeg_lin : ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ m 2 *
          Polynomial.X ^ (m 3 + m 4)).natDegree ≤ m 2 + m 3 + m 4 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ m 2).natDegree ≤ m 2 :=
          (Polynomial.natDegree_pow_le).trans (by
            have hlin : (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
            exact (Nat.mul_le_mul_left _ hlin).trans (by simp))
        have h2 : (Polynomial.X ^ (m 3 + m 4) : Polynomial ℚ).natDegree ≤ m 3 + m 4 := Polynomial.natDegree_X_pow_le _
        omega
      split_ifs with h3
      · have hm0 : m 0 = 0 := by omega
        have hm1 : m 1 = 0 := by omega
        rw [hm0, hm1, pow_zero, mul_one, mul_one]
        have hlin_c : ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ m 2 *
            Polynomial.X ^ (m 3 + m 4)).coeff 3 = (a : ℚ) ^ m 2 := by
          rw [show (3 : ℕ) = m 2 + (m 3 + m 4) by omega, Polynomial.coeff_mul_X_pow]
          clear hdeg_lin hrew h3 hm0 hm1 htot hm
          induction m 2 with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, mul_add, Polynomial.coeff_add,
              show (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k * (Polynomial.C (a : ℚ) * Polynomial.X) =
                Polynomial.C (a : ℚ) * ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k * Polynomial.X) by ring,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih,
              show (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k * Polynomial.C (M : ℚ) =
                Polynomial.C (M : ℚ) * (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k by ring,
              Polynomial.coeff_C_mul]
            have h0 : ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k).coeff (k + 1) = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have hk : ((Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)) ^ k).natDegree ≤ k :=
                (Polynomial.natDegree_pow_le).trans (by
                  have hlin : (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (M : ℚ)).natDegree ≤ 1 :=
                    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
                  exact (Nat.mul_le_mul_left _ hlin).trans (by simp))
              omega
            rw [h0, mul_zero, add_zero, pow_succ]; ring
        rw [hlin_c]; ring
      · have hlt : m 2 + m 3 + m 4 < 3 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_lin.trans_lt hlt), mul_zero]
    by_contra hgt
    have heq3 : r.natDegree = 3 := by omega
    have hlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at heq3)
    rw [Polynomial.leadingCoeff, heq3] at hlc
    exact hlc hc3
  apply poly_coeff3_eq_of_sandwich (line234_natDegree_le p hdp N N a b c)
    (line234_natDegree_le q hdq N N a b c) hr_deg N
  intro n hn
  let t : Grade := Finsupp.equivFunOnFinite.symm ![N, N, a * n, b * n, c * n]
  let tS : Grade := Finsupp.equivFunOnFinite.symm ![N, N, a * n + M, b * n, c * n]
  have ht_ge : ∀ j : Fin 5, N ≤ t j := fun j => by
    fin_cases j
    · change N ≤ N; exact le_rfl
    · change N ≤ N; exact le_rfl
    · change N ≤ a * n; nlinarith
    · change N ≤ b * n; nlinarith
    · change N ≤ c * n; nlinarith
  have htS_ge : ∀ j : Fin 5, N ≤ tS j := fun j => by
    fin_cases j
    · change N ≤ N; exact le_rfl
    · change N ≤ N; exact le_rfl
    · change N ≤ a * n + M; nlinarith
    · change N ≤ b * n; nlinarith
    · change N ≤ c * n; nlinarith
  have hp_eq : (line234 p N N a b c).eval (n : ℚ) = (gradedHilbert (slot (capFamily6 caps)) (gradedIdeal (capFamily6 caps) P) t : ℚ) := by
    rw [line234_eval]
    have h1 := hNp t (fun j => (le_trans (le_max_left _ _) (le_max_left _ _)).trans (ht_ge j))
    dsimp only at h1
    rw [← h1]; refine congrArg (fun v => MvPolynomial.eval v p) ?_; ext j; fin_cases j <;> simp [t, grade5_apply]
  have hq_eq : (line234 q N N a b c).eval (n : ℚ) = (gradedHilbert (slot (capFamily6 caps0)) (gradedIdeal (capFamily6 caps0) P) t : ℚ) := by
    rw [line234_eval]
    have h1 := hNq t (fun j => (le_trans (le_max_right _ _) (le_max_left _ _)).trans (ht_ge j))
    dsimp only at h1
    rw [← h1]; refine congrArg (fun v => MvPolynomial.eval v q) ?_; ext j; fin_cases j <;> simp [t, grade5_apply]
  have hqS_eq : qShift.eval (n : ℚ) = (gradedHilbert (slot (capFamily6 caps0)) (gradedIdeal (capFamily6 caps0) P) tS : ℚ) := by
    rw [hqShift_eval]
    have h1 := hNq tS (fun j => (le_trans (le_max_right _ _) (le_max_left _ _)).trans (htS_ge j))
    dsimp only at h1
    rw [← h1]; refine congrArg (fun v => MvPolynomial.eval v q) ?_; ext j; fin_cases j <;> simp [tS, grade5_apply]
  have hsub1 : diagonalExponents (capFamily6 caps0) t ⊆ diagonalExponents (capFamily6 caps) t := by
    rw [diagonal_cap6 caps0 hch0 t, diagonal_cap6 caps hch t]
    intro m hm
    have hle : (capSum6 caps0 t).1 ≤ (capSum6 caps t).1 ∧
        (capSum6 caps0 t).2.1 ≤ (capSum6 caps t).2.1 ∧
        (capSum6 caps0 t).2.2 ≤ (capSum6 caps t).2.2 := by
      simp only [capSum6, bjhSum, bjhScale, Fin.sum_univ_five, caps0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by omega, by omega, by omega⟩
    exact ⟨hm.1.trans (Nat.mul_le_mul_left 6 hle.1), hm.2.1.trans (Nat.mul_le_mul_left 6 hle.2.1),
      hm.2.2.trans (Nat.mul_le_mul_left 6 hle.2.2)⟩
  have hsub2 : diagonalExponents (capFamily6 caps) t ⊆ diagonalExponents (capFamily6 caps0) tS := by
    rw [diagonal_cap6 caps hch t, diagonal_cap6 caps0 hch0 tS]
    intro m hm
    have hle : (capSum6 caps t).1 ≤ (capSum6 caps0 tS).1 ∧
        (capSum6 caps t).2.1 ≤ (capSum6 caps0 tS).2.1 ∧
        (capSum6 caps t).2.2 ≤ (capSum6 caps0 tS).2.2 := by
      simp only [capSum6, bjhSum, bjhScale, Fin.sum_univ_five, caps0, t, tS, grade5_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.mul_zero, zero_add]
      have h1 : N * (caps 0).1 + N * (caps 1).1 ≤ M * (caps 2).1 := by
        have hM1 : N * (caps 0).1 + N * (caps 1).1 ≤ M := by dsimp only [M]; nlinarith
        exact hM1.trans (Nat.le_mul_of_pos_right M hc2.1)
      have h2 : N * (caps 0).2.1 + N * (caps 1).2.1 ≤ M * (caps 2).2.1 := by
        have hM2 : N * (caps 0).2.1 + N * (caps 1).2.1 ≤ M := by dsimp only [M]; nlinarith
        exact hM2.trans (Nat.le_mul_of_pos_right M hc2.2.1)
      have h3 : N * (caps 0).2.2 + N * (caps 1).2.2 ≤ M * (caps 2).2.2 := by
        have hM3 : N * (caps 0).2.2 + N * (caps 1).2.2 ≤ M := by dsimp only [M]; nlinarith
        exact hM3.trans (Nat.le_mul_of_pos_right M hc2.2.2)
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact ⟨hm.1.trans (Nat.mul_le_mul_left 6 hle.1), hm.2.1.trans (Nat.mul_le_mul_left 6 hle.2.1),
      hm.2.2.trans (Nat.mul_le_mul_left 6 hle.2.2)⟩
  have hle1 : gradedHilbert (slot (capFamily6 caps0)) (gradedIdeal (capFamily6 caps0) P) t ≤
      gradedHilbert (slot (capFamily6 caps)) (gradedIdeal (capFamily6 caps) P) t :=
    gradedHilbert_le_of_diagonal_subset _ _ h00 h0 P t t hsub1
  have hle2 : gradedHilbert (slot (capFamily6 caps)) (gradedIdeal (capFamily6 caps) P) t ≤
      gradedHilbert (slot (capFamily6 caps0)) (gradedIdeal (capFamily6 caps0) P) tS :=
    gradedHilbert_le_of_diagonal_subset _ _ h0 h00 P t tS hsub2
  refine ⟨?_, ?_⟩
  · rw [hq_eq, hp_eq]; exact_mod_cast hle1
  · have hr_ev : r.eval (n : ℚ) = qShift.eval (n : ℚ) - (line234 q N N a b c).eval (n : ℚ) := by
      simp [r]
    rw [hr_ev, hp_eq, hqS_eq]
    have hq2 : (gradedHilbert (slot (capFamily6 caps)) (gradedIdeal (capFamily6 caps) P) t : ℚ) ≤
        (gradedHilbert (slot (capFamily6 caps0)) (gradedIdeal (capFamily6 caps0) P) tS : ℚ) := by
      exact_mod_cast hle2
    linarith

/-- **Slot-3 Scaling (`mixedDegree6_scale_slot3`):**
    Replacing `caps 3` by `bjhScale m (caps 3)` (`1 ≤ m`) scales `mixedDegree6 (capFamily6 caps) P {2, 3, 4}` by `m`! -/
theorem mixedDegree6_scale_slot3 (caps : Fin 5 → BJHCap) (hch : ∀ i, Chamber3 (caps i))
    (m : ℕ) (hm1 : 1 ≤ m) (P : Ideal GeoJets5Alg) :
    let caps_m : Fin 5 → BJHCap := ![caps 0, caps 1, caps 2, bjhScale m (caps 3), caps 4]
    mixedDegree6 (capFamily6 caps_m) P {2, 3, 4} =
      (m : ℚ) * mixedDegree6 (capFamily6 caps) P {2, 3, 4} := by
  intro caps_m
  have hch_m : ∀ i, Chamber3 (caps_m i) := fun i => by
    fin_cases i
    · exact hch 0
    · exact hch 1
    · exact hch 2
    · exact chamber3_scale (hch 3) m
    · exact hch 4
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have h0m (i : Fin 5) : 0 ∈ capFamily6 caps_m i := zero_mem6 (caps_m i)
  obtain ⟨p, hp⟩ := exists_form_of_family (capFamily6 caps) P
  let pm : Form := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C (m : ℚ) * MvPolynomial.X 3, MvPolynomial.X 4] p
  have hpm : Represents pm (fun t => gradedHilbert (slot (capFamily6 caps_m)) (gradedIdeal (capFamily6 caps_m) P) t) := by
    obtain ⟨N, hN⟩ := hp
    refine ⟨N, fun t ht => ?_⟩
    let tm : Grade := Finsupp.equivFunOnFinite.symm ![t 0, t 1, t 2, m * t 3, t 4]
    have htm : ∀ j, N ≤ tm j := fun j => by
      fin_cases j
      · exact ht 0
      · exact ht 1
      · exact ht 2
      · change N ≤ m * t 3; nlinarith [ht 3]
      · exact ht 4
    have hdiag_eq : diagonalExponents (capFamily6 caps_m) t = diagonalExponents (capFamily6 caps) tm := by
      rw [diagonal_cap6 caps_m hch_m t, diagonal_cap6 caps hch tm]
      congr 1
      simp only [capSum6, bjhSum, bjhScale, Fin.sum_univ_five, caps_m, tm, grade5_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hhilb := gradedHilbert_eq_of_diagonal_eq _ _ h0m h0 P t tm hdiag_eq
    have hNt := hN tm htm
    dsimp only at hNt ⊢
    rw [hhilb, ← hNt]
    unfold pm
    rw [eval_aeval_form]
    refine congrArg (fun v => MvPolynomial.eval v p) ?_
    ext j; fin_cases j <;> simp [tm, grade5_apply]
  unfold mixedDegree6
  rw [mixedDegree_eq _ P {2, 3, 4} hpm (fun t _ n => diagonal_hilbert _ h0m P t n),
    mixedDegree_eq _ P {2, 3, 4} hp (fun t _ n => diagonal_hilbert _ h0 P t n)]
  -- Compute `pm.coeff (squarefree {2, 3, 4}) = m * p.coeff (squarefree {2, 3, 4})`!
  have hcoeff : pm.coeff (squarefree ({2, 3, 4} : Finset (Fin 5))) =
      (m : ℚ) * p.coeff (squarefree ({2, 3, 4} : Finset (Fin 5))) := by
    set sq := squarefree ({2, 3, 4} : Finset (Fin 5))
    have hsq3 : sq 3 = 1 := by simp [sq, K1_13_6_2_4_1.squarefree_apply]
    unfold pm
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm (u : Fin 5 →₀ ℕ) :
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
          MvPolynomial.C (m : ℚ) * MvPolynomial.X 3, MvPolynomial.X 4]
          (MvPolynomial.monomial u (p.coeff u))).coeff sq =
        if u = sq then (m : ℚ) * p.coeff sq else 0 := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hX3 : (MvPolynomial.C (m : ℚ) * MvPolynomial.X (3 : Fin 5) : Form) ^ u 3 =
          MvPolynomial.C ((m : ℚ) ^ u 3) * MvPolynomial.X 3 ^ u 3 := by
        rw [mul_pow, map_pow]
      rw [hX3]
      have hprod : MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 *
          (MvPolynomial.C ((m : ℚ) ^ u 3) * MvPolynomial.X 3 ^ u 3) * MvPolynomial.X 4 ^ u 4 =
          MvPolynomial.C ((m : ℚ) ^ u 3) * MvPolynomial.monomial u 1 := by
        have hm1 : MvPolynomial.monomial u (1 : ℚ) =
            MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 *
              MvPolynomial.X 3 ^ u 3 * MvPolynomial.X 4 ^ u 4 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
        rw [hm1]; ring
      rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      split_ifs with hu
      · subst hu; rw [hsq3, pow_one, mul_comm]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
  rw [hcoeff]; ring

/-- **Slot-3 Additive + Scaling (`mixedDegree6_add_scale_slot3`):**
    For `DimLE P 3`, `0 < c2.1 ∧ 0 < c2.2.1 ∧ 0 < c2.2.2`, `1 ≤ v`, and `c3a, c3b` in `Chamber3`:
    `mixedDegree6 (caps[3 := c3a + v • c3b]) P {2, 3, 4} = mixedDegree6 (caps[3 := c3a]) P {2, 3, 4} + v * mixedDegree6 (caps[3 := c3b]) P {2, 3, 4}`! -/
theorem mixedDegree6_add_scale_slot3 (caps : Fin 5 → BJHCap) (hch : ∀ i, Chamber3 (caps i))
    (hc2 : 0 < (caps 2).1 ∧ 0 < (caps 2).2.1 ∧ 0 < (caps 2).2.2)
    (c3a c3b : BJHCap) (ha : Chamber3 c3a) (hb : Chamber3 c3b)
    (v : ℕ) (hv1 : 1 ≤ v) (P : Ideal GeoJets5Alg) (hdim : DimLE P 3) :
    let caps_abv : Fin 5 → BJHCap := ![caps 0, caps 1, caps 2, bjhAdd c3a (bjhScale v c3b), caps 4]
    let caps_a : Fin 5 → BJHCap := ![caps 0, caps 1, caps 2, c3a, caps 4]
    let caps_b : Fin 5 → BJHCap := ![caps 0, caps 1, caps 2, c3b, caps 4]
    mixedDegree6 (capFamily6 caps_abv) P {2, 3, 4} =
      mixedDegree6 (capFamily6 caps_a) P {2, 3, 4} +
      (v : ℚ) * mixedDegree6 (capFamily6 caps_b) P {2, 3, 4} := by
  intro caps_abv caps_a caps_b
  let caps_abv0 : Fin 5 → BJHCap := ![(0, 0, 0), (0, 0, 0), caps 2, bjhAdd c3a (bjhScale v c3b), caps 4]
  let caps_split : Fin 5 → BJHCap := ![c3a, (0, 0, 0), caps 2, c3b, caps 4]
  let caps_swap : Fin 5 → BJHCap := ![c3b, (0, 0, 0), caps 2, c3a, caps 4]
  have hch_abv : ∀ i, Chamber3 (caps_abv i) := fun i => by
    fin_cases i
    · exact hch 0
    · exact hch 1
    · exact hch 2
    · exact chamber3_add ha (chamber3_scale hb v)
    · exact hch 4
  have hch_abv0 : ∀ i, Chamber3 (caps_abv0 i) := fun i => by
    fin_cases i
    · exact chamber3_zero
    · exact chamber3_zero
    · exact hch 2
    · exact chamber3_add ha (chamber3_scale hb v)
    · exact hch 4
  have hch_a : ∀ i, Chamber3 (caps_a i) := fun i => by
    fin_cases i; exact hch 0; exact hch 1; exact hch 2; exact ha; exact hch 4
  have hch_b : ∀ i, Chamber3 (caps_b i) := fun i => by
    fin_cases i; exact hch 0; exact hch 1; exact hch 2; exact hb; exact hch 4
  have hch_split : ∀ i, Chamber3 (caps_split i) := fun i => by
    fin_cases i; exact ha; exact chamber3_zero; exact hch 2; exact hb; exact hch 4
  have hch_swap : ∀ i, Chamber3 (caps_swap i) := fun i => by
    fin_cases i; exact hb; exact chamber3_zero; exact hch 2; exact ha; exact hch 4
  have h0_abv0 (i : Fin 5) : 0 ∈ capFamily6 caps_abv0 i := zero_mem6 _
  have h0_split (i : Fin 5) : 0 ∈ capFamily6 caps_split i := zero_mem6 _
  have h0_swap (i : Fin 5) : 0 ∈ capFamily6 caps_swap i := zero_mem6 _
  -- Step 1: Reduce `caps_abv` → `caps_abv0`, `caps_a` → `caps_swap`, `caps_b` → `caps_split` via `mixedDegree6_indep_01`!
  have hind_abv : mixedDegree6 (capFamily6 caps_abv) P {2, 3, 4} =
      mixedDegree6 (capFamily6 caps_abv0) P {2, 3, 4} :=
    mixedDegree6_indep_01 caps_abv hch_abv hc2 P hdim
  have hind_a : mixedDegree6 (capFamily6 caps_a) P {2, 3, 4} =
      mixedDegree6 (capFamily6 caps_swap) P {2, 3, 4} :=
    (mixedDegree6_indep_01 caps_a hch_a hc2 P hdim).trans
      (mixedDegree6_indep_01 caps_swap hch_swap hc2 P hdim).symm
  have hind_b : mixedDegree6 (capFamily6 caps_b) P {2, 3, 4} =
      mixedDegree6 (capFamily6 caps_split) P {2, 3, 4} :=
    (mixedDegree6_indep_01 caps_b hch_b hc2 P hdim).trans
      (mixedDegree6_indep_01 caps_split hch_split hc2 P hdim).symm
  rw [hind_abv, hind_a, hind_b]
  -- Step 2: Obtain representing form `p` for `caps_split` (`p.totalDegree ≤ 3`), and derive forms for `caps_abv0` and `caps_swap`!
  obtain ⟨p, hp⟩ := exists_form_of_family (capFamily6 caps_split) P
  have hdp : p.totalDegree ≤ 3 :=
    gradedIdeal_degree_le _ P hdim hp (fun t _ n => diagonal_hilbert _ h0_split P t n)
  let q_abv : Form := MvPolynomial.aeval
    ![MvPolynomial.X 3, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C (v : ℚ) * MvPolynomial.X 3, MvPolynomial.X 4] p
  let q_sw : Form := MvPolynomial.aeval
    ![MvPolynomial.X 3, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 0, MvPolynomial.X 4] p
  have hq_abv : Represents q_abv
      (fun t => gradedHilbert (slot (capFamily6 caps_abv0)) (gradedIdeal (capFamily6 caps_abv0) P) t) := by
    obtain ⟨N, hN⟩ := hp
    refine ⟨N, fun t ht => ?_⟩
    let ts : Grade := Finsupp.equivFunOnFinite.symm ![t 3, t 1, t 2, v * t 3, t 4]
    have hts : ∀ j, N ≤ ts j := fun j => by
      fin_cases j
      · exact ht 3
      · exact ht 1
      · exact ht 2
      · change N ≤ v * t 3; nlinarith [ht 3]
      · exact ht 4
    have hdiag : diagonalExponents (capFamily6 caps_abv0) t = diagonalExponents (capFamily6 caps_split) ts := by
      rw [diagonal_cap6 caps_abv0 hch_abv0 t, diagonal_cap6 caps_split hch_split ts]
      congr 1
      simp only [capSum6, bjhSum, bjhScale, bjhAdd, Fin.sum_univ_five, caps_abv0, caps_split, ts, grade5_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.mul_zero, zero_add]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hNt := hN ts hts
    dsimp only at hNt ⊢
    rw [gradedHilbert_eq_of_diagonal_eq _ _ h0_abv0 h0_split P t ts hdiag, ← hNt]
    unfold q_abv
    rw [eval_aeval_form]
    refine congrArg (fun v => MvPolynomial.eval v p) ?_
    ext j; fin_cases j <;> simp [ts, grade5_apply]
  have hq_sw : Represents q_sw
      (fun t => gradedHilbert (slot (capFamily6 caps_swap)) (gradedIdeal (capFamily6 caps_swap) P) t) := by
    obtain ⟨N, hN⟩ := hp
    refine ⟨N, fun t ht => ?_⟩
    let ts : Grade := Finsupp.equivFunOnFinite.symm ![t 3, t 1, t 2, t 0, t 4]
    have hts : ∀ j, N ≤ ts j := fun j => by
      fin_cases j; exact ht 3; exact ht 1; exact ht 2; exact ht 0; exact ht 4
    have hdiag : diagonalExponents (capFamily6 caps_swap) t = diagonalExponents (capFamily6 caps_split) ts := by
      rw [diagonal_cap6 caps_swap hch_swap t, diagonal_cap6 caps_split hch_split ts]
      congr 1
      simp only [capSum6, bjhSum, bjhScale, Fin.sum_univ_five, caps_swap, caps_split, ts, grade5_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.mul_zero]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hNt := hN ts hts
    dsimp only at hNt ⊢
    rw [gradedHilbert_eq_of_diagonal_eq _ _ h0_swap h0_split P t ts hdiag, ← hNt]
    unfold q_sw
    rw [eval_aeval_form]
    refine congrArg (fun v => MvPolynomial.eval v p) ?_
    ext j; fin_cases j <;> simp [ts, grade5_apply]
  unfold mixedDegree6
  rw [mixedDegree_eq _ P {2, 3, 4} hq_abv (fun t _ n => diagonal_hilbert _ h0_abv0 P t n),
    mixedDegree_eq _ P {2, 3, 4} hq_sw (fun t _ n => diagonal_hilbert _ h0_swap P t n),
    mixedDegree_eq _ P {2, 3, 4} hp (fun t _ n => diagonal_hilbert _ h0_split P t n)]
  set sq234 : Fin 5 →₀ ℕ := squarefree ({2, 3, 4} : Finset (Fin 5))
  set sq024 : Fin 5 →₀ ℕ := squarefree ({0, 2, 4} : Finset (Fin 5))
  have hsq234 : sq234 0 = 0 ∧ sq234 1 = 0 ∧ sq234 2 = 1 ∧ sq234 3 = 1 ∧ sq234 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sq234, K1_13_6_2_4_1.squarefree_apply]
  have hsq024 : sq024 0 = 1 ∧ sq024 1 = 0 ∧ sq024 2 = 1 ∧ sq024 3 = 0 ∧ sq024 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sq024, K1_13_6_2_4_1.squarefree_apply]
  -- Compute `q_sw.coeff sq234 = p.coeff sq024`
  have hc_sw : q_sw.coeff sq234 = p.coeff sq024 := by
    unfold q_sw
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm (u : Fin 5 →₀ ℕ) :
        (MvPolynomial.aeval ![MvPolynomial.X 3, MvPolynomial.X 1, MvPolynomial.X 2,
          MvPolynomial.X 0, MvPolynomial.X 4] (MvPolynomial.monomial u (p.coeff u))).coeff sq234 =
        if u = sq024 then p.coeff sq024 else 0 := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      let u' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![u 3, u 1, u 2, u 0, u 4]
      have hm1 : MvPolynomial.X 3 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 *
          MvPolynomial.X 0 ^ u 3 * MvPolynomial.X 4 ^ u 4 = (MvPolynomial.monomial u' 1 : Form) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
        simp only [u', grade5_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hm1, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hiff : u' = sq234 ↔ u = sq024 := by
        constructor <;> intro heq <;> ext i <;> fin_cases i
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 3) heq; simp [u', hsq234.2.2.2.1, hsq024.1] at this ⊢; exact this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq; simp [u', hsq234.2.1, hsq024.2.1] at this ⊢; exact this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) heq; simp [u', hsq234.2.2.1, hsq024.2.2.1] at this ⊢; exact this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) heq; simp [u', hsq234.1, hsq024.2.2.2.1] at this ⊢; exact this
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f 4) heq; simp [u', hsq234.2.2.2.2, hsq024.2.2.2.2] at this ⊢; exact this
        · subst heq; simp [u', hsq024.2.2.2.1, hsq234.1]
        · subst heq; simp [u', hsq024.2.1, hsq234.2.1]
        · subst heq; simp [u', hsq024.2.2.1, hsq234.2.2.1]
        · subst heq; simp [u', hsq024.1, hsq234.2.2.2.1]
        · subst heq; simp [u', hsq024.2.2.2.2, hsq234.2.2.2.2]
      by_cases hu : u = sq024
      · rw [if_pos (hiff.mpr hu), if_pos hu, hu]
      · rw [if_neg (mt hiff.mp hu), if_neg hu]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  -- Compute `q_abv.coeff sq234 = p.coeff sq024 + v * p.coeff sq234`!
  have hc_abv : q_abv.coeff sq234 = p.coeff sq024 + (v : ℚ) * p.coeff sq234 := by
    unfold q_abv
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm (u : Fin 5 →₀ ℕ) :
        (MvPolynomial.aeval ![MvPolynomial.X 3, MvPolynomial.X 1, MvPolynomial.X 2,
          MvPolynomial.C (v : ℚ) * MvPolynomial.X 3, MvPolynomial.X 4] (MvPolynomial.monomial u (p.coeff u))).coeff sq234 =
        (if u = sq024 then p.coeff sq024 else 0) + (if u = sq234 then (v : ℚ) * p.coeff sq234 else 0) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hX3 : (MvPolynomial.C (v : ℚ) * MvPolynomial.X (3 : Fin 5) : Form) ^ u 3 =
          MvPolynomial.C ((v : ℚ) ^ u 3) * MvPolynomial.X 3 ^ u 3 := by
        rw [mul_pow, map_pow]
      rw [hX3]
      let u' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, u 1, u 2, u 0 + u 3, u 4]
      have hm1 : MvPolynomial.X 3 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 *
          (MvPolynomial.C ((v : ℚ) ^ u 3) * MvPolynomial.X 3 ^ u 3) * MvPolynomial.X 4 ^ u 4 =
          MvPolynomial.C ((v : ℚ) ^ u 3) * (MvPolynomial.monomial u' 1 : Form) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five]
        simp only [u', grade5_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          pow_zero, one_mul, pow_add]
        ring
      rw [hm1, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne01 : sq024 ≠ sq234 := fun h => by
        have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h
        rw [hsq024.1, hsq234.1] at this; exact one_ne_zero this
      have hiff : u' = sq234 ↔ u = sq024 ∨ u = sq234 := by
        constructor
        · intro heq
          have h1 : u 1 = 0 := by have := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq; simpa [u', hsq234.2.1] using this
          have h2 : u 2 = 1 := by have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) heq; simpa [u', hsq234.2.2.1] using this
          have h3 : u 0 + u 3 = 1 := by have := congrArg (fun f : Fin 5 →₀ ℕ => f 3) heq; simpa [u', hsq234.2.2.2.1] using this
          have h4 : u 4 = 1 := by have := congrArg (fun f : Fin 5 →₀ ℕ => f 4) heq; simpa [u', hsq234.2.2.2.2] using this
          rcases (by omega : (u 0 = 1 ∧ u 3 = 0) ∨ (u 0 = 0 ∧ u 3 = 1)) with ⟨h0, h3'⟩ | ⟨h0, h3'⟩
          · left; ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, hsq024]
          · right; ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, hsq234]
        · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [u', hsq024, hsq234]
      by_cases hu0 : u = sq024
      · subst hu0
        rw [if_pos (hiff.mpr (Or.inl rfl)), if_pos rfl, if_neg hne01, add_zero, hsq024.2.2.2.1, pow_zero, mul_one]
      · by_cases hu1 : u = sq234
        · subst hu1
          rw [if_pos (hiff.mpr (Or.inr rfl)), if_neg hu0, if_pos rfl, zero_add, hsq234.2.2.2.1, pow_one, mul_comm]
        · rw [if_neg (fun h => (hiff.mp h).elim hu0 hu1), if_neg hu0, if_neg hu1, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    congr 1
    · split_ifs with hmem
      · rfl
      · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · split_ifs with hmem
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
  rw [hc_abv, hc_sw]; ring

end MixedDegree6Slot3

/-! ## Section 1B: `h ≤ 2370` Single-Bank Setup (`U_PR`, `U_8000`, `U_24000`) & `orderAt_of_mul_not_vanish` -/

section Banks2370

open Koala6978.Jet4.Descent (pr714LayerNeed77)
open ExpandedColumns6970 (jetColumns jetExponents jetExponents_finite)
open Koala6978.Jet4.Subcase2bRow4 (pr714_basis_layers_77)
open Koala6978.Jet4.Row4Bank8000 (maxOrder8000 symCount8000 layerNeed8000
  primaryBox8000 jetColumns8000 jetExponents8000 jetExponents8000_finite
  row4_8000_generic_layers_77)
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 symCount24000 layerNeed24000
  primaryBox24000 jetColumns24000 jetExponents24000 jetExponents24000_finite
  row4_24000_generic_layers_77)

private theorem jetExp_weight_grade (m : JetExp) :
    m.weight gradeWeight = m.sum (fun _ a => a) := by
  rw [Finsupp.weight_apply]
  refine Finset.sum_congr rfl fun i _ => mul_one _

private theorem jetExp_weight_old (m : JetExp) :
    m.weight oldWeight = m.sum (fun i a => i.val * a) := by
  rw [Finsupp.weight_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `OrderAt` is closed under addition. -/
theorem orderAt_add_row {n : ℕ} {A B : Row n} {S : Polynomial Geom} {d : ℕ}
    (hA : OrderAt A S d) (hB : OrderAt B S d) : OrderAt (A + B) S d := by
  intro m hm
  have hsh : K1_13.shiftJet (A + B) S = K1_13.shiftJet A S + K1_13.shiftJet B S :=
    MvPolynomial.eval₂_add _ _
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hA m h1
  · exact hB m h2

/-- `OrderAt` is closed under scalar multiplication by `Polynomial Geom`. -/
theorem orderAt_C_mul_row {n : ℕ} (c : Polynomial Geom) {A : Row n} {S : Polynomial Geom} {d : ℕ}
    (hA : OrderAt A S d) : OrderAt (MvPolynomial.C c * A) S d := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * A) S = MvPolynomial.C c * K1_13.shiftJet A S := by
    change MvPolynomial.eval₂ MvPolynomial.C _ (MvPolynomial.C c * A) = _
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet A S).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0; apply hm
    rw [MvPolynomial.coeff_C_mul, h0, mul_zero]
  exact hA m hm'

/-- `OrderAt` is closed under finite sums. -/
theorem orderAt_finset_sum_row {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n)
    {S : Polynomial Geom} {d : ℕ} (hf : ∀ i ∈ s, OrderAt (f i) S d) :
    OrderAt (∑ i ∈ s, f i) S d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    have hsh : K1_13.shiftJet (0 : Row n) S = 0 := MvPolynomial.eval₂_zero _ _
    simp [hsh] at hm
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add_row (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `OrderAt` is additive under multiplication (`shiftJet` is a ring hom). -/
theorem orderAt_mul_row {n : ℕ} {A B : Row n} {S : Polynomial Geom} {d₁ d₂ : ℕ}
    (hA : OrderAt A S d₁) (hB : OrderAt B S d₂) : OrderAt (A * B) S (d₁ + d₂) := by
  intro m hm
  have hsh : K1_13.shiftJet (A * B) S = K1_13.shiftJet A S * K1_13.shiftJet B S :=
    MvPolynomial.eval₂_mul _ _
  rw [hsh] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.add_le_add (hA a ha) (hB b hb)

/-- `OrderAt` cancels a non-vanishing factor: if `OrderAt (A * B) S r` and `atJet A S ≠ 0`, then `OrderAt B S r`. -/
theorem orderAt_of_mul_not_vanish {n : ℕ} {A B : Row n} {S : Polynomial Geom} {r : ℕ}
    (hAB : OrderAt (A * B) S r) (hA : atJet A S ≠ 0) : OrderAt B S r := by
  classical
  have hA0 : (K1_13.shiftJet A S).coeff 0 ≠ 0 := by
    have hev : atJet A S = (K1_13.shiftJet A S).coeff 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      clear hAB hA
      induction A using MvPolynomial.induction_on with
      | C c => simp [K1_13.shiftJet, K1_13.atJet]
      | add p q ihp ihq =>
        simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
        rw [ihp, ihq]
      | mul_X p i ih =>
        simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          map_mul, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Pi.zero_apply, zero_add] at ih ⊢
        rw [ih]
    rwa [← hev]
  intro m₀ hm₀
  by_contra hlt
  push_neg at hlt
  -- Take a monomial `m ∈ (shiftJet B S).support` of minimal total degree `k < r`!
  let degSet : Finset ℕ := (K1_13.shiftJet B S).support.image (fun m => m.sum fun _ c => c)
  have hne : degSet.Nonempty := ⟨m₀.sum fun _ c => c, Finset.mem_image.mpr ⟨m₀, hm₀, rfl⟩⟩
  let k : ℕ := degSet.min' hne
  have hk_lt : k < r := (Finset.min'_le degSet _ (Finset.mem_image.mpr ⟨m₀, hm₀, rfl⟩)).trans_lt hlt
  obtain ⟨m, hm_supp, hm_deg⟩ := Finset.mem_image.mp (Finset.min'_mem degSet hne)
  have hmin : ∀ b ∈ (K1_13.shiftJet B S).support, k ≤ b.sum fun _ c => c := fun b hb =>
    Finset.min'_le degSet _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  -- Compute `((shiftJet A S) * (shiftJet B S)).coeff m = (shiftJet A S).coeff 0 * (shiftJet B S).coeff m ≠ 0`!
  have hcoeff_eq : (K1_13.shiftJet (A * B) S).coeff m =
      (K1_13.shiftJet A S).coeff 0 * (K1_13.shiftJet B S).coeff m := by
    have hsh : K1_13.shiftJet (A * B) S = K1_13.shiftJet A S * K1_13.shiftJet B S :=
      MvPolynomial.eval₂_mul _ _
    rw [hsh, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, m)]
    · intro ab hab hne_ab
      obtain ⟨a, b⟩ := ab
      have hsum_ab : a + b = m := (Finset.mem_antidiagonal.mp hab)
      by_cases hb0 : (K1_13.shiftJet B S).coeff b = 0
      · rw [hb0, mul_zero]
      · exfalso
        have hb_ge : k ≤ b.sum fun _ c => c := hmin b (MvPolynomial.mem_support_iff.mpr hb0)
        have htot : (a.sum fun _ c => c) + (b.sum fun _ c => c) = k := by
          rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hsum_ab, hm_deg]
        have ha0 : a = 0 := by
          ext i
          have hai : a i ≤ a.sum fun _ c => c := by
            by_cases hi : i ∈ a.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          have : a.sum (fun _ c => c) = 0 := by omega
          change a i = 0; omega
        subst ha0
        rw [zero_add] at hsum_ab
        exact hne_ab (Prod.ext rfl hsum_ab)
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr (zero_add m))).elim
  have hnz : (K1_13.shiftJet (A * B) S).coeff m ≠ 0 := by
    rw [hcoeff_eq]
    exact mul_ne_zero hA0 (MvPolynomial.mem_support_iff.mp hm_supp)
  have hge := hAB m (MvPolynomial.mem_support_iff.mpr hnz)
  omega

private theorem indexDegree_mul_le {n : ℕ} (P Q : Row n) :
    indexDegree (P * Q) ≤ indexDegree P + indexDegree Q := by
  unfold indexDegree
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun i c => i.val * c) ha)
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun i c => i.val * c) hb)

/-- PR #714 `Bank4Data` at `h ≤ 2370` (`42.18` layers, `box = ⟨4024, 1679, 500⟩`, arbitrary shift `sh < 11662`). -/
noncomputable def bankPR_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (sh : ℕ) (hsh : sh < 11662) : Bank4Data Γ s := by
  classical
  have hex := pr714_basis_layers_77 hm
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let rg := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let U : ℕ → Submodule GenericField GenJets := fun r =>
    if r ∈ Finset.Icc 1 11662 then
      Submodule.span GenericField (Set.range (fun i : Fin (d r) => toGen (rg r i)))
    else ⊥
  exact {
    box := ExpandedPrimary6970.primaryBox
    box_ch := by decide
    maxOrder := 11662
    symCount := 427286700047
    layerNeed := pr714LayerNeed77
    cols := jetColumns
    hcols_box := fun m hm => by
      have hm' : m ∈ jetExponents := by
        simpa only [jetColumns, Set.Finite.mem_toFinset] using hm
      exact ⟨by rw [← jetExp_weight_grade]; exact hm'.1,
        by rw [← jetExp_weight_old]; exact hm'.2.1, hm'.2.2.1⟩
    d := d
    U := U
    hsum := h2.1
    hd_le := h2.2.1
    hfin := fun r hr => by
      have hli := (h2.2.2 r hr).1
      have hU : U r = Submodule.span GenericField (Set.range fun i => toGen (rg r i)) := by
        dsimp only [U]; exact ite_eq_left hr
      change Module.finrank GenericField ↥(U r) = d r
      rw [hU]
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)
    hsupp := fun r hr P hP => by
      simp only [U, hr, ↓reduceIte] at hP
      have hgen_supp : ∀ i : Fin (d r), (toGen (rg r i)).support ⊆ jetColumns := fun i =>
        (MvPolynomial.support_map_subset _ _).trans ((h2.2.2 r hr).2.1 i).2.2.1
      induction hP using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx; exact hgen_supp i
      | zero => simp
      | add x y _ _ ihx ihy => exact (MvPolynomial.support_add).trans (Finset.union_subset ihx ihy)
      | smul a x _ ihx =>
        intro m hm
        have hm' : m ∈ x.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          intro h0; apply hm
          rw [MvPolynomial.coeff_smul, h0, smul_zero]
        exact ihx hm'
    hclear := fun r hr P hP hP0 => by
      simp only [U, hr, ↓reduceIte] at hP
      rw [Submodule.mem_span_range_iff_exists_fun] at hP
      obtain ⟨coeff, hPeq⟩ := hP
      have hfrac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
          coeff i = IsLocalization.mk' GenericField num den := by
        obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (coeff i)
        exact ⟨num, den, h.symm⟩
      choose num den hcoeff_eq using hfrac
      let c : Polynomial Geom := ∏ i : Fin (d r), (den i).1
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
        mem_nonZeroDivisors_iff_ne_zero.mp (den i).2
      let b (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
      have hcb (i : Fin (d r)) :
          algebraMap (Polynomial Geom) GenericField c * coeff i =
            algebraMap (Polynomial Geom) GenericField (b i) := by
        rw [hcoeff_eq i]
        have hc_eq : c = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
          (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
        rw [hc_eq, map_mul, mul_comm (algebraMap _ _ (den i).1), mul_assoc,
          IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        simp [b, mul_comm]
      let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (b i) * rg r i
      have htoGen : toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P := by
        rw [← hPeq, Finset.mul_sum]
        unfold Q toGen
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, hcb i]
      have hcnz : algebraMap (Polynomial Geom) GenericField c ≠ 0 := fun hz =>
        hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm))
      have hQ0 : Q ≠ 0 := fun h0 => by
        rw [h0, map_zero] at htoGen
        have hzero : P = 0 := by
          ext m; have hm := congrArg (fun R : GenJets => R.coeff m) htoGen.symm
          rw [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero] at hm
          exact (mul_eq_zero.mp hm).resolve_left hcnz
        exact hP0 hzero
      have hQsupp : Q.support = P.support := by
        ext m; simp only [MvPolynomial.mem_support_iff]
        have hcm : (toGen Q).coeff m = algebraMap (Polynomial Geom) GenericField c * P.coeff m := by
          rw [htoGen, MvPolynomial.coeff_C_mul]
        have hto : (toGen Q).coeff m = algebraMap (Polynomial Geom) GenericField (Q.coeff m) := by
          unfold toGen; exact MvPolynomial.coeff_map _ _ m
        rw [hto] at hcm
        constructor <;> intro h h0
        · apply h; rw [h0, mul_zero] at hcm
          exact (IsFractionRing.injective (Polynomial Geom) GenericField) (hcm.trans (map_zero _).symm)
        · apply h; rw [h0, map_zero] at hcm
          exact (mul_eq_zero.mp hcm.symm).resolve_left hcnz
      have hQord : ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r := fun γ hγ =>
        orderAt_finset_sum_row Finset.univ _ fun i _ =>
          orderAt_C_mul_row _ ((h2.2.2 r hr).2.2 i γ hγ)
      exact ⟨Q, hQ0, hQsupp, ⟨c, hc0, htoGen⟩, hQord⟩
    shift := sh
    hshift_lt := hsh
  }

/-- `m_p = 8000` `Bank4Data` at `h ≤ 2370` (`D = 133,441`, `120.17` layers). -/
noncomputable def bank8000_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (sh : ℕ) (hsh : sh < maxOrder8000) : Bank4Data Γ s := by
  classical
  have hex := row4_8000_generic_layers_77 hm
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  exact {
    box := primaryBox8000
    box_ch := by decide
    maxOrder := maxOrder8000
    symCount := symCount8000
    layerNeed := layerNeed8000
    cols := jetColumns8000
    hcols_box := fun m hm => by
      have hm' : m ∈ jetExponents8000 := by
        simpa only [jetColumns8000, Set.Finite.mem_toFinset] using hm
      exact ⟨by rw [← jetExp_weight_grade]; exact hm'.1,
        by rw [← jetExp_weight_old]; exact hm'.2.1, hm'.2.2.1⟩
    d := d
    U := U
    hsum := h2.1
    hd_le := h2.2.1
    hfin := fun r hr => (h2.2.2 r hr).1
    hsupp := fun r hr => (h2.2.2 r hr).2.1
    hclear := fun r hr => (h2.2.2 r hr).2.2
    shift := sh
    hshift_lt := hsh
  }

/-- `m_p = 24000` `Bank4Data` at `h ≤ 2370` (`D = 133,441`, `365.95` layers). -/
noncomputable def bank24000_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (sh : ℕ) (hsh : sh < maxOrder24000) : Bank4Data Γ s := by
  classical
  have hex := row4_24000_generic_layers_77 hm
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  exact {
    box := primaryBox24000
    box_ch := by decide
    maxOrder := maxOrder24000
    symCount := symCount24000
    layerNeed := layerNeed24000
    cols := jetColumns24000
    hcols_box := fun m hm => by
      have hm' : m ∈ jetExponents24000 := by
        simpa only [jetColumns24000, Set.Finite.mem_toFinset] using hm
      exact ⟨by rw [← jetExp_weight_grade]; exact hm'.1,
        by rw [← jetExp_weight_old]; exact hm'.2.1, hm'.2.2.1⟩
    d := d
    U := U
    hsum := h2.1
    hd_le := h2.2.1
    hfin := fun r hr => (h2.2.2 r hr).1
    hsupp := fun r hr => (h2.2.2 r hr).2.1
    hclear := fun r hr => (h2.2.2 r hr).2.2
    shift := sh
    hshift_lt := hsh
  }

/-- `U_24000` box `⟨32160, 13920, 4320⟩ = 3 * ⟨10720, 4640, 1440⟩`! -/
abbrev dualBox3 : Shape := ⟨32160, 13920, 4320⟩

/-- Base `1/3`-scaled `U_24000` slot-3 cap `(10720, 4640, 0)`. -/
abbrev dualBaseCap : BJHCap := (10720, 4640, 0)

/-! ### Exact O(1) Rectangular-Subbox `W = (1, 5, 0)` `r7` Min-Weight Extraction (`U_PR` & `U_8000`) -/

private def pickBestSub (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if a.2.2.2 ≤ b.2.2.2 then b else a

private def candPR15 (L num : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if L = 0 then (0, 0, 0, 0)
  else
    let B0 := min 4024 ((L - 1) * num / 100)
    let J0 := min (min 1679 B0) ((L - 1 - B0) / 5)
    let T0 := min 500 (J0 / 3)
    if B0 + 5 * J0 < L then (B0, J0, T0, exact4dO1_8000 B0 J0 T0) else (0, 0, 0, 0)

private def bestSubPR15 (L : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pickBestSub (pickBestSub (candPR15 L 30) (candPR15 L 35))
    (pickBestSub (candPR15 L 40) (candPR15 L 45))

private def cand8K15 (L num : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if L = 0 then (0, 0, 0, 0)
  else
    let B0 := min 9199 ((L - 1) * num / 100)
    let J0 := min (min 4667 B0) ((L - 1 - B0) / 5)
    let T0 := min 1390 (J0 / 3)
    if B0 + 5 * J0 < L then (B0, J0, T0, exact4dO1_8000 B0 J0 T0) else (0, 0, 0, 0)

private def bestSub8K15 (L : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pickBestSub (pickBestSub (cand8K15 L 30) (cand8K15 L 35))
    (pickBestSub (cand8K15 L 40) (cand8K15 L 45))

def wCapPR15 (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  if 12419 < L then 0
  else min 427286700047 (430132548870 - (bestSubPR15 L).2.2.2)

def wCap8K15 (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  if 34002 < L then 0
  else S4_8000 - (bestSub8K15 L).2.2.2

def checkPR15Loop (W_lo : ℕ) : ℕ → ℕ → ℕ → (ℕ × Bool)
  | 0, _, acc => (acc, false)
  | fuel + 1, r, acc =>
    let c := wCapPR15 r W_lo
    if c == 0 then (acc, true)
    else checkPR15Loop W_lo fuel (r + 1) (acc + c)

def checkPR15Kill (sh W_lo : ℕ) : Bool :=
  let res := checkPR15Loop W_lo 120 1 0
  res.2 && res.1 < pr714LayerNeed77 - sh * 427286700047

def check8K15Loop (W_lo : ℕ) : ℕ → ℕ → ℕ → (ℕ × Bool)
  | 0, _, acc => (acc, false)
  | fuel + 1, r, acc =>
    let c := wCap8K15 r W_lo
    if c == 0 then (acc, true)
    else check8K15Loop W_lo fuel (r + 1) (acc + c)

def check8K15Kill (sh W_lo : ℕ) : Bool :=
  let res := check8K15Loop W_lo 260 1 0
  res.2 && res.1 < layerNeed8000 - sh * symCount8000

theorem checkPR15Kill_22 : checkPR15Kill 22 968 = true := by decide +kernel
theorem check8K15Kill_6 : check8K15Kill 6 480 = true := by decide +kernel

private theorem candPR15_spec (L num : ℕ) :
    let e := candPR15 L num
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  unfold candPR15
  by_cases hL0 : L = 0
  · simp only [hL0, ↓reduceIte]
    exact ⟨by decide, by decide, by decide, fun h => by omega, Nat.zero_le _⟩
  · simp only [hL0, ↓reduceIte]
    set B0 := min 4024 ((L - 1) * num / 100)
    set J0 := min (min 1679 B0) ((L - 1 - B0) / 5)
    set T0 := min 500 (J0 / 3)
    by_cases hlt : B0 + 5 * J0 < L
    · simp only [hlt, ↓reduceIte]
      have hB : B0 ≤ 4024 := min_le_left _ _
      have hJ : J0 ≤ 1679 := (min_le_left _ _).trans (min_le_left _ _)
      have hJB : J0 ≤ B0 := (min_le_left _ _).trans (min_le_right _ _)
      have hT : T0 ≤ 500 := min_le_left _ _
      have hlb : exact4dO1_8000 B0 J0 T0 = ambCount8000_lb32 B0 J0 T0 := by
        unfold ambCount8000_lb32; dsimp only
        have h1 : min B0 10667 = B0 := min_eq_left (by omega)
        have h2 : min (min J0 4667) B0 = J0 := by rw [min_eq_left (by omega : J0 ≤ 4667), min_eq_left hJB]
        have h3 : min T0 1390 = T0 := min_eq_left (by omega)
        rw [h1, h2, h3]; simp only [show B0 < 9200 by omega, ↓reduceIte]
      exact ⟨hB, hJ, hT, fun _ => trivial, hlb ▸ ambCount8000_lb32_le B0 J0 T0⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, fun h => by omega, Nat.zero_le _⟩

private theorem bestSubPR15_spec (L : ℕ) :
    let e := bestSubPR15 L
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ → Prop := fun e =>
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1
  have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ}, P a → P b → P (pickBestSub a b) := fun ha hb => by
    unfold pickBestSub; split_ifs <;> assumption
  exact hpick (hpick (candPR15_spec L 30) (candPR15_spec L 35))
    (hpick (candPR15_spec L 40) (candPR15_spec L 45))

private theorem cand8K15_spec (L num : ℕ) :
    let e := cand8K15 L num
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  unfold cand8K15
  by_cases hL0 : L = 0
  · simp only [hL0, ↓reduceIte]; exact ⟨fun h => by omega, Nat.zero_le _⟩
  · simp only [hL0, ↓reduceIte]
    set B0 := min 9199 ((L - 1) * num / 100)
    set J0 := min (min 4667 B0) ((L - 1 - B0) / 5)
    set T0 := min 1390 (J0 / 3)
    by_cases hlt : B0 + 5 * J0 < L
    · simp only [hlt, ↓reduceIte]
      have hB : B0 ≤ 9199 := min_le_left _ _
      have hJ : J0 ≤ 4667 := (min_le_left _ _).trans (min_le_left _ _)
      have hJB : J0 ≤ B0 := (min_le_left _ _).trans (min_le_right _ _)
      have hT : T0 ≤ 1390 := min_le_left _ _
      have hlb : exact4dO1_8000 B0 J0 T0 = ambCount8000_lb32 B0 J0 T0 := by
        unfold ambCount8000_lb32; dsimp only
        have h1 : min B0 10667 = B0 := min_eq_left (by omega)
        have h2 : min (min J0 4667) B0 = J0 := by rw [min_eq_left hJ, min_eq_left hJB]
        have h3 : min T0 1390 = T0 := min_eq_left hT
        rw [h1, h2, h3]; simp only [show B0 < 9200 by omega, ↓reduceIte]
      exact ⟨fun _ => trivial, hlb ▸ ambCount8000_lb32_le B0 J0 T0⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨fun h => by omega, Nat.zero_le _⟩

private theorem bestSub8K15_spec (L : ℕ) :
    let e := bestSub8K15 L
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ → Prop := fun e =>
    (0 < e.2.2.2 → e.1 + 5 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1
  have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ}, P a → P b → P (pickBestSub a b) := fun ha hb => by
    unfold pickBestSub; split_ifs <;> assumption
  exact hpick (hpick (cand8K15_spec L 30) (cand8K15_spec L 35))
    (hpick (cand8K15_spec L 40) (cand8K15_spec L 45))

private theorem ambCount8000_prBox : ambCount8000 4024 1679 500 = 430132548870 := by
  have h1 : exact4dO1_8000 4024 1679 500 = ambCount8000 4024 1679 500 := by
    refine exact4dO1Raw_eq_ambCount8000 4024 1679 500 (by decide) (by decide) (by decide) (by decide) ?_
    intro q hq
    have hanti := Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq
    have hc : 1679 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4024 := by decide
    exact hc.trans hanti
  rw [← h1]; decide

private theorem jetBoxSubmodule_mono_c {k : Type*} [Field k] {b1 j1 t1 b2 j2 t2 : ℕ}
    (hb : b1 ≤ b2) (hj : j1 ≤ j2) (ht : t1 ≤ t2) :
    jetBoxSubmodule k b1 j1 t1 ≤ jetBoxSubmodule k b2 j2 t2 := fun f hf => by
  rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  intro m hm
  obtain ⟨h8, hb1, hj1, ht1⟩ := hf hm
  exact ⟨h8, hb1.trans hb, hj1.trans hj, ht1.trans ht⟩

/-- **`U_PR` `W = (1, 5, 0)` Min-Weight Extraction (`bankPR_minW15_exists`):**
    If every `ZP ∈ T` passes `bankPR_77 hm sh hsh` and `checkPR15Kill sh W_kill = true`,
    then `∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧ linWeight 1 5 0 (shape4 g) < W_kill`. -/
theorem bankPR_minW15_exists {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) {sh W_kill : ℕ} (hsh : sh < 11662)
    (hchk : checkPR15Kill sh W_kill = true)
    (T : Finset (Ideal GeoJets))
    (hTp : ∀ ZP ∈ T, ZP.IsPrime) (hTht : ∀ ZP ∈ T, ZP.height ≤ 2)
    (hTkept : ∀ ZP ∈ T, IsKeptSurface (bankPR_77 hm sh hsh) ZP) :
    ∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧
      linWeight 1 5 0 (shape4 g) < W_kill := by
  classical
  set B := bankPR_77 hm sh hsh
  by_contra hnone; push Not at hnone
  let P_map : Ideal GeoJets → Ideal GenJets := fun ZP => ZP.comap genToGeo
  have hP_prime : ∀ ZP ∈ T, (P_map ZP).IsPrime := fun ZP hZ => (hTp ZP hZ).comap genToGeo
  have hP_ht : ∀ ZP ∈ T, (P_map ZP).height ≤ 2 := fun ZP hZ => by
    rw [height_comap_genToGeo_eq (hTp ZP hZ)]; exact hTht ZP hZ
  have hno_small (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662)
      (f : GenJets) (hf0 : f ≠ 0) (hfU : f ∈ B.U (r' + sh)) :
      (if r' == 1 then W_kill else (r' * W_kill + 1) / 2) ≤ linWeight 1 5 0 (shape4 f) := by
    have hf_sym : f ∈ symPowSubmodule T P_map hP_prime r' := fun ZP hZ => by
      have : (P_map ZP).IsPrime := hP_prime ZP hZ
      have hkept := hTkept ZP hZ (r' + sh) (Finset.mem_Icc.mpr ⟨by change sh + 1 ≤ r' + sh; omega, hr_le⟩) f hfU (hP_prime ZP hZ)
      change MemSymbolicPower (P_map ZP) (r' + sh - sh) f at hkept
      rwa [show r' + sh - sh = r' by omega] at hkept
    by_cases hr1 : r' = 1
    · subst hr1; simp only [beq_self_eq_true, ↓reduceIte]
      have hmem : ∀ ZP ∈ T, f ∈ P_map ZP := fun ZP hZ => by
        have : (P_map ZP).IsPrime := hP_prime ZP hZ
        have h1 := hf_sym ZP hZ; unfold MemSymbolicPower at h1; rw [pow_one] at h1
        by_contra hnot
        exact ((IsLocalRing.mem_maximalIdeal _).mp h1)
          (IsLocalization.map_units _ (⟨f, hnot⟩ : (P_map ZP).primeCompl))
      exact hnone f hf0 hmem
    · simp only [hr1, beq_iff_eq, ↓reduceIte]
      have hr7 := r7_symbolic_power_weight_bound_K1p T P_map hP_prime hP_ht (W_b := 1) (W_j := 5) (W_t := 0)
        (C_W := W_kill) (r := r')
        (fun g hg hg0 => hnone g hg0 (fun ZP hZ => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg ZP) hZ))
        hf0 hf_sym
      omega
  haveI : Module.Finite GenericField (jetSubmodule8000 GenericField) := jetSubmodule8000_finite
  have : Module.Finite GenericField (jetBoxSubmodule GenericField 4024 1679 500) :=
    Module.Finite.of_injective (Submodule.inclusion (jetBoxSubmodule_le_jetSubmodule8000 4024 1679 500))
      (Submodule.inclusion_injective _)
  have hU_le_box (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662) :
      B.U (r' + sh) ≤ jetBoxSubmodule GenericField 4024 1679 500 := fun f hf => by
    have hr_mem : r' + sh ∈ Finset.Icc 1 11662 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hcol := B.hsupp (r' + sh) hr_mem f hf hm
    have hbox : (m.sum fun _ c => c) ≤ 4024 ∧ (m.sum fun i c => i.val * c) ≤ 1679 ∧ m 3 ≤ 500 :=
      B.hcols_box m hcol
    have hg : m.weight gradeWeight = m.sum fun _ c => c := jetExp_weight_grade m
    have ho : m.weight oldWeight = m.sum fun i c => i.val * c := jetExp_weight_old m
    have h123 : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
      rw [ho, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    have hcap8 : m 1 + m 2 + m 3 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 (m.weight gradeWeight) := by
      have hq : m.weight gradeWeight ≤ 4024 := by rw [hg]; exact hbox.1
      have hanti := Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq
      have hc : 1679 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4024 := by decide
      exact h123.trans ((by rw [ho]; exact hbox.2.1 : m.weight oldWeight ≤ 1679).trans (hc.trans hanti))
    exact ⟨⟨by rw [hg]; exact hbox.1.trans (by decide), by rw [ho]; exact hbox.2.1.trans (by decide),
      hbox.2.2.trans (by decide), hcap8⟩, hbox.1, hbox.2.1, hbox.2.2⟩
  have hcap_r (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662) :
      B.d (r' + sh) ≤ wCapPR15 r' W_kill := by
    have hr_mem : r' + sh ∈ Finset.Icc 1 11662 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    set L := if r' == 1 then W_kill else (r' * W_kill + 1) / 2
    unfold wCapPR15; dsimp only
    change B.d (r' + sh) ≤ if 12419 < L then 0 else min 427286700047 (430132548870 - (bestSubPR15 L).2.2.2)
    split_ifs with hLbig
    · rw [← B.hfin (r' + sh) hr_mem]
      have hbot : B.U (r' + sh) = ⊥ := by
        rw [eq_bot_iff]; intro f hf; by_contra hf0
        have hLf := hno_small r' hr' hr_le f hf0 hf
        have hfb := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ (hU_le_box r' hr' hr_le hf))
        unfold linWeight at hLf; omega
      rw [hbot]; simp
    · refine le_min (B.hd_le (r' + sh)) ?_
      let e := bestSubPR15 L
      have heSpec := bestSubPR15_spec L
      obtain ⟨heB, heJ, heT, heLt, heCard⟩ := heSpec
      by_cases he0 : e.2.2.2 = 0
      · change B.d (r' + sh) ≤ 430132548870 - e.2.2.2
        rw [he0, Nat.sub_zero]
        exact (B.hd_le (r' + sh)).trans (show (427286700047 : ℕ) ≤ 430132548870 by decide)
      · have hdisj : B.U (r' + sh) ⊓ jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfU, hfb⟩; by_contra hf0
          have hLf := hno_small r' hr' hr_le f hf0 hfU
          have hbox := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ hfb)
          have hlt := heLt (Nat.pos_of_ne_zero he0)
          unfold linWeight at hLf; dsimp only [e] at hbox hlt; omega
        have hgr := grassmann_inf_finrank (B₀ := jetBoxSubmodule GenericField 4024 1679 500)
          (W := B.U (r' + sh)) (B₂ := jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1)
          (hU_le_box r' hr' hr_le) (jetBoxSubmodule_mono_c heB heJ heT)
        rw [hdisj, finrank_bot, add_zero, B.hfin (r' + sh) hr_mem,
          jetBoxSubmodule_finrank, jetBoxSubmodule_finrank, ambCount8000_prBox] at hgr
        change B.d (r' + sh) ≤ 430132548870 - e.2.2.2
        dsimp only [e] at hgr heCard ⊢; omega
  have hloop : ∀ fuel r0 acc, 1 ≤ r0 → (checkPR15Loop W_kill fuel r0 acc).2 = true →
      acc + ∑ r' ∈ Finset.Icc r0 (11662 - sh), B.d (r' + sh) ≤
        (checkPR15Loop W_kill fuel r0 acc).1 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [checkPR15Loop] at h
    | succ m ih =>
      intro r0 acc hr0 hstop
      unfold checkPR15Loop at hstop ⊢; dsimp only at hstop ⊢
      split_ifs at hstop ⊢ with hc0
      · have hw0 : wCapPR15 r0 W_kill = 0 := beq_iff_eq.mp hc0
        have hbig : 12419 < (if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2) := by
          set L0 := if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2
          by_contra hle; unfold wCapPR15 at hw0
          change (if 12419 < L0 then 0 else min 427286700047 (430132548870 - (bestSubPR15 L0).2.2.2)) = 0 at hw0
          rw [ite_eq_right hle] at hw0
          have hspec := (bestSubPR15_spec L0).2.2.2.2
          have hlt430 : (bestSubPR15 L0).2.2.2 < 430132548870 := by
            have hle' : (bestSubPR15 L0).2.2.2 ≤ ambCount8000 (bestSubPR15 L0).1 (bestSubPR15 L0).2.1 (bestSubPR15 L0).2.2.1 := hspec
            by_cases h0 : (bestSubPR15 L0).2.2.2 = 0
            · omega
            · have hltL := (bestSubPR15_spec L0).2.2.2.1 (Nat.pos_of_ne_zero h0)
              have hne : (bestSubPR15 L0).1 < 4024 ∨ (bestSubPR15 L0).2.1 < 1679 := by omega
              have hmono : ambCount8000 (bestSubPR15 L0).1 (bestSubPR15 L0).2.1 (bestSubPR15 L0).2.2.1 < 430132548870 := by
                rw [← ambCount8000_prBox]
                rcases hne with hb | hj
                · have h2 : exact4dO1_8000 4023 1679 500 < 430132548870 := by decide
                  have h3 : exact4dO1_8000 4023 1679 500 = ambCount8000 4023 1679 500 :=
                    exact4dO1Raw_eq_ambCount8000 4023 1679 500 (by decide) (by decide) (by decide) (by decide)
                      (fun q hq => (by decide : 1679 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4023).trans
                        (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
                  have h4 : ambCount8000 (bestSubPR15 L0).1 (bestSubPR15 L0).2.1 (bestSubPR15 L0).2.2.1 ≤ ambCount8000 4023 1679 500 :=
                    ambCount8000_mono (by omega) (bestSubPR15_spec L0).2.1 (bestSubPR15_spec L0).2.2.1
                  omega
                · have h2 : exact4dO1_8000 4024 1678 500 < 430132548870 := by decide
                  have h3 : exact4dO1_8000 4024 1678 500 = ambCount8000 4024 1678 500 :=
                    exact4dO1Raw_eq_ambCount8000 4024 1678 500 (by decide) (by decide) (by decide) (by decide)
                      (fun q hq => (by decide : 1678 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4024).trans
                        (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
                  have h4 : ambCount8000 (bestSubPR15 L0).1 (bestSubPR15 L0).2.1 (bestSubPR15 L0).2.2.1 ≤ ambCount8000 4024 1678 500 :=
                    ambCount8000_mono (bestSubPR15_spec L0).1 (by omega) (bestSubPR15_spec L0).2.2.1
                  omega
              omega
          omega
        have hz : ∑ r' ∈ Finset.Icc r0 (11662 - sh), B.d (r' + sh) = 0 := by
          refine Finset.sum_eq_zero fun r' hr' => ?_
          have hr'1 := (Finset.mem_Icc.mp hr').1
          have hr'2 := (Finset.mem_Icc.mp hr').2
          have hcap := hcap_r r' (by omega) (by omega)
          have hL_ge : (if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2) ≤
              (if r' == 1 then W_kill else (r' * W_kill + 1) / 2) := by
            by_cases h1 : r0 = 1 <;> by_cases h2 : r' = 1
            · simp [h1, h2]
            · simp only [h1, h2, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
              have hr'2' : 2 ≤ r' := by omega
              have : 2 * W_kill ≤ r' * W_kill := Nat.mul_le_mul_right W_kill hr'2'; omega
            · omega
            · simp only [h1, h2, beq_iff_eq, ↓reduceIte]
              exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hr'1) 1)
          unfold wCapPR15 at hcap; simp only [lt_of_lt_of_le hbig hL_ge, ↓reduceIte] at hcap
          exact Nat.eq_zero_of_le_zero hcap
        rw [hz, add_zero]
      · have hrec := ih (r0 + 1) (acc + wCapPR15 r0 W_kill) (by omega) hstop
        by_cases hle : r0 ≤ 11662 - sh
        · have hsp : Finset.Icc r0 (11662 - sh) = insert r0 (Finset.Icc (r0 + 1) (11662 - sh)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hc := hcap_r r0 hr0 (by omega); omega
        · have he1 : Finset.Icc r0 (11662 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc (r0 + 1) (11662 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he1, Finset.sum_empty]; rw [he2, Finset.sum_empty, add_zero] at hrec; omega
  unfold checkPR15Kill at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := hloop 120 1 0 le_rfl hchk.1
  rw [zero_add] at hsum
  have hlt : ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) < pr714LayerNeed77 - sh * 427286700047 :=
    hsum.trans_lt hchk.2
  have hge : pr714LayerNeed77 - sh * 427286700047 ≤ ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) := by
    have hsp : Finset.Icc 1 11662 = Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) 11662 := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 sh) (Finset.Icc (sh + 1) 11662) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have htot := B.hsum
    change pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11662, B.d r at htot
    rw [hsp, Finset.sum_union hdisj] at htot
    have hhead : ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ sh * 427286700047 := by
      calc ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ ∑ _ ∈ Finset.Icc 1 sh, 427286700047 :=
            Finset.sum_le_sum fun r _ => B.hd_le r
        _ = sh * 427286700047 := by simp [Nat.card_Icc]
    have hshift : ∑ r ∈ Finset.Icc (sh + 1) 11662, B.d r =
        ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) := by
      refine Finset.sum_nbij (fun r => r - sh)
        (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
          dsimp only at h; omega)
        (fun r' hr' => by
          have hr'1 := Finset.mem_Icc.mp hr'
          exact ⟨r' + sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; congr 1; omega)
    omega
  omega

/-- **`U_8000` `W = (1, 5, 0)` Min-Weight Extraction (`bank8000_minW15_exists`):**
    If every `ZP ∈ T` passes `bank8000_77 hm sh hsh` and `check8K15Kill sh W_kill = true`,
    then `∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧ linWeight 1 5 0 (shape4 g) < W_kill`. -/
theorem bank8000_minW15_exists {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) {sh W_kill : ℕ} (hsh : sh < maxOrder8000)
    (hchk : check8K15Kill sh W_kill = true)
    (T : Finset (Ideal GeoJets))
    (hTp : ∀ ZP ∈ T, ZP.IsPrime) (hTht : ∀ ZP ∈ T, ZP.height ≤ 2)
    (hTkept : ∀ ZP ∈ T, IsKeptSurface (bank8000_77 hm sh hsh) ZP) :
    ∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧
      linWeight 1 5 0 (shape4 g) < W_kill := by
  classical
  set B := bank8000_77 hm sh hsh
  by_contra hnone; push Not at hnone
  let P_map : Ideal GeoJets → Ideal GenJets := fun ZP => ZP.comap genToGeo
  have hP_prime : ∀ ZP ∈ T, (P_map ZP).IsPrime := fun ZP hZ => (hTp ZP hZ).comap genToGeo
  have hP_ht : ∀ ZP ∈ T, (P_map ZP).height ≤ 2 := fun ZP hZ => by
    rw [height_comap_genToGeo_eq (hTp ZP hZ)]; exact hTht ZP hZ
  have hno_small (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000)
      (f : GenJets) (hf0 : f ≠ 0) (hfU : f ∈ B.U (r' + sh)) :
      (if r' == 1 then W_kill else (r' * W_kill + 1) / 2) ≤ linWeight 1 5 0 (shape4 f) := by
    have hf_sym : f ∈ symPowSubmodule T P_map hP_prime r' := fun ZP hZ => by
      have : (P_map ZP).IsPrime := hP_prime ZP hZ
      have hkept := hTkept ZP hZ (r' + sh) (Finset.mem_Icc.mpr ⟨by change sh + 1 ≤ r' + sh; omega, hr_le⟩) f hfU (hP_prime ZP hZ)
      change MemSymbolicPower (P_map ZP) (r' + sh - sh) f at hkept
      rwa [show r' + sh - sh = r' by omega] at hkept
    by_cases hr1 : r' = 1
    · subst hr1; simp only [beq_self_eq_true, ↓reduceIte]
      have hmem : ∀ ZP ∈ T, f ∈ P_map ZP := fun ZP hZ => by
        have : (P_map ZP).IsPrime := hP_prime ZP hZ
        have h1 := hf_sym ZP hZ; unfold MemSymbolicPower at h1; rw [pow_one] at h1
        by_contra hnot
        exact ((IsLocalRing.mem_maximalIdeal _).mp h1)
          (IsLocalization.map_units _ (⟨f, hnot⟩ : (P_map ZP).primeCompl))
      exact hnone f hf0 hmem
    · simp only [hr1, beq_iff_eq, ↓reduceIte]
      have hr7 := r7_symbolic_power_weight_bound_K1p T P_map hP_prime hP_ht (W_b := 1) (W_j := 5) (W_t := 0)
        (C_W := W_kill) (r := r')
        (fun g hg hg0 => hnone g hg0 (fun ZP hZ => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg ZP) hZ))
        hf0 hf_sym
      omega
  have : Module.Finite GenericField (jetSubmodule8000 GenericField) := jetSubmodule8000_finite
  have hU_le_8k (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000) :
      B.U (r' + sh) ≤ jetSubmodule8000 GenericField := fun f hf => by
    have hr_mem : r' + sh ∈ Finset.Icc 1 maxOrder8000 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    rw [jetSubmodule8000, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hcol := B.hsupp (r' + sh) hr_mem f hf hm
    simpa only [B, bank8000_77, jetColumns8000, Set.Finite.mem_toFinset] using hcol
  have hcap_r (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000) :
      B.d (r' + sh) ≤ wCap8K15 r' W_kill := by
    have hr_mem : r' + sh ∈ Finset.Icc 1 maxOrder8000 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    set L := if r' == 1 then W_kill else (r' * W_kill + 1) / 2
    unfold wCap8K15; dsimp only
    change B.d (r' + sh) ≤ if 34002 < L then 0 else S4_8000 - (bestSub8K15 L).2.2.2
    split_ifs with hLbig
    · rw [← B.hfin (r' + sh) hr_mem]
      have hbot : B.U (r' + sh) = ⊥ := by
        rw [eq_bot_iff]; intro f hf; by_contra hf0
        have hLf := hno_small r' hr' hr_le f hf0 hf
        have hfb : (shape4 f).b ≤ 10667 := by
          simp only [shape4, MvPolynomial.totalDegree]
          exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp (r' + sh) hr_mem f hf hm)).1
        have hfj : (shape4 f).j ≤ 4667 := by
          simp only [shape4, MvPolynomial.weightedTotalDegree]
          refine Finset.sup_le fun m hm => ?_
          have h1 : (m.sum fun i c => i.val * c) ≤ 4667 := (B.hcols_box m (B.hsupp (r' + sh) hr_mem f hf hm)).2.1
          have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.sum fun i c => i.val * c := by
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, mul_comm]
          rw [ho]; exact h1
        unfold linWeight at hLf; omega
      rw [hbot]; simp
    · let e := bestSub8K15 L
      have heSpec := bestSub8K15_spec L
      obtain ⟨heLt, heCard⟩ := heSpec
      by_cases he0 : e.2.2.2 = 0
      · change B.d (r' + sh) ≤ S4_8000 - e.2.2.2
        rw [he0, Nat.sub_zero]; exact B.hd_le (r' + sh)
      · have hdisj : B.U (r' + sh) ⊓ jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfU, hfb⟩; by_contra hf0
          have hLf := hno_small r' hr' hr_le f hf0 hfU
          have hbox := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ hfb)
          have hlt := heLt (Nat.pos_of_ne_zero he0)
          unfold linWeight at hLf; dsimp only [e] at hbox hlt; omega
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule8000 GenericField)
          (W := B.U (r' + sh)) (B₂ := jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1)
          (hU_le_8k r' hr' hr_le) (jetBoxSubmodule_le_jetSubmodule8000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, B.hfin (r' + sh) hr_mem,
          jetSubmodule8000_finrank, jetBoxSubmodule_finrank] at hgr
        change B.d (r' + sh) ≤ S4_8000 - e.2.2.2
        dsimp only [e] at hgr heCard ⊢; omega
  have hloop : ∀ fuel r0 acc, 1 ≤ r0 → (check8K15Loop W_kill fuel r0 acc).2 = true →
      acc + ∑ r' ∈ Finset.Icc r0 (maxOrder8000 - sh), B.d (r' + sh) ≤
        (check8K15Loop W_kill fuel r0 acc).1 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [check8K15Loop] at h
    | succ m ih =>
      intro r0 acc hr0 hstop
      unfold check8K15Loop at hstop ⊢; dsimp only at hstop ⊢
      split_ifs at hstop ⊢ with hc0
      · have hw0 : wCap8K15 r0 W_kill = 0 := beq_iff_eq.mp hc0
        have hbig : 34002 < (if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2) := by
          set L0 := if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2
          by_contra hle; unfold wCap8K15 at hw0
          change (if 34002 < L0 then 0 else S4_8000 - (bestSub8K15 L0).2.2.2) = 0 at hw0
          rw [ite_eq_right hle] at hw0
          have hle9199 : (bestSub8K15 L0).2.2.2 ≤ exact4dO1_8000 9199 4667 1390 := by
            have hcand (L num : ℕ) : (cand8K15 L num).2.2.2 ≤ exact4dO1_8000 9199 4667 1390 := by
              have h1' := (cand8K15_spec L num).2
              have hle : (cand8K15 L num).1 ≤ 9199 ∧ (cand8K15 L num).2.1 ≤ 4667 ∧ (cand8K15 L num).2.2.1 ≤ 1390 := by
                unfold cand8K15; by_cases h1 : L = 0
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  split_ifs
                  · exact ⟨min_le_left _ _, (min_le_left _ _).trans (min_le_left _ _), min_le_left _ _⟩
                  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
              have h2' := ambCount8000_mono hle.1 hle.2.1 hle.2.2
              have h3 : exact4dO1_8000 9199 4667 1390 = ambCount8000 9199 4667 1390 :=
                exact4dO1Raw_eq_ambCount8000 9199 4667 1390 (by decide) (by decide) (by decide) (by decide)
                  (fun q hq => (by decide : 4667 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 9199).trans
                    (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
              omega
            have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ} {M : ℕ}, a.2.2.2 ≤ M → b.2.2.2 ≤ M → (pickBestSub a b).2.2.2 ≤ M :=
              fun ha hb => by unfold pickBestSub; split_ifs <;> assumption
            exact hpick (hpick (hcand L0 30) (hcand L0 35)) (hpick (hcand L0 40) (hcand L0 45))
          have hltS : exact4dO1_8000 9199 4667 1390 < S4_8000 := by decide
          omega
        have hz : ∑ r' ∈ Finset.Icc r0 (maxOrder8000 - sh), B.d (r' + sh) = 0 := by
          refine Finset.sum_eq_zero fun r' hr' => ?_
          have hr'1 := (Finset.mem_Icc.mp hr').1
          have hr'2 := (Finset.mem_Icc.mp hr').2
          have hcap := hcap_r r' (by omega) (by omega)
          have hL_ge : (if r0 == 1 then W_kill else (r0 * W_kill + 1) / 2) ≤
              (if r' == 1 then W_kill else (r' * W_kill + 1) / 2) := by
            by_cases h1 : r0 = 1 <;> by_cases h2 : r' = 1
            · simp [h1, h2]
            · simp only [h1, h2, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
              have hr'2' : 2 ≤ r' := by omega
              have : 2 * W_kill ≤ r' * W_kill := Nat.mul_le_mul_right W_kill hr'2'; omega
            · omega
            · simp only [h1, h2, beq_iff_eq, ↓reduceIte]
              exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hr'1) 1)
          unfold wCap8K15 at hcap; simp only [lt_of_lt_of_le hbig hL_ge, ↓reduceIte] at hcap
          exact Nat.eq_zero_of_le_zero hcap
        rw [hz, add_zero]
      · have hrec := ih (r0 + 1) (acc + wCap8K15 r0 W_kill) (by omega) hstop
        by_cases hle : r0 ≤ maxOrder8000 - sh
        · have hsp : Finset.Icc r0 (maxOrder8000 - sh) = insert r0 (Finset.Icc (r0 + 1) (maxOrder8000 - sh)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hc := hcap_r r0 hr0 (by omega); omega
        · have he1 : Finset.Icc r0 (maxOrder8000 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc (r0 + 1) (maxOrder8000 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he1, Finset.sum_empty]; rw [he2, Finset.sum_empty, add_zero] at hrec; omega
  unfold check8K15Kill at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := hloop 260 1 0 le_rfl hchk.1
  rw [zero_add] at hsum
  have hlt : ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) < layerNeed8000 - sh * symCount8000 :=
    hsum.trans_lt hchk.2
  have hge : layerNeed8000 - sh * symCount8000 ≤ ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) := by
    have hsp : Finset.Icc 1 maxOrder8000 = Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) maxOrder8000 := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 sh) (Finset.Icc (sh + 1) maxOrder8000) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have htot := B.hsum
    change layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000, B.d r at htot
    rw [hsp, Finset.sum_union hdisj] at htot
    have hhead : ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ sh * symCount8000 := by
      calc ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ ∑ _ ∈ Finset.Icc 1 sh, symCount8000 :=
            Finset.sum_le_sum fun r _ => B.hd_le r
        _ = sh * symCount8000 := by simp [Nat.card_Icc]
    have hshift : ∑ r ∈ Finset.Icc (sh + 1) maxOrder8000, B.d r =
        ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) := by
      refine Finset.sum_nbij (fun r => r - sh)
        (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
          dsimp only at h; omega)
        (fun r' hr' => by
          have hr'1 := Finset.mem_Icc.mp hr'
          exact ⟨r' + sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; congr 1; omega)
    omega
  omega

/-! ### `W = (1, 7, 0)` `2 * W_S` Shrunken-Box `r7` Min-Weight Extraction (`U_PR` & `U_8000`) -/

private def candPR17 (L num : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if L = 0 then (0, 0, 0, 0)
  else
    let B0 := min 4024 ((L - 1) * num / 100)
    let J0 := min (min 1679 B0) ((L - 1 - B0) / 7)
    let T0 := min 500 (J0 / 3)
    if B0 + 7 * J0 < L then (B0, J0, T0, exact4dO1_8000 B0 J0 T0) else (0, 0, 0, 0)

private def bestSubPR17 (L : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pickBestSub (pickBestSub (candPR17 L 25) (candPR17 L 30))
    (pickBestSub (candPR17 L 35) (candPR17 L 40))

private def cand8K17 (L num : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if L = 0 then (0, 0, 0, 0)
  else
    let B0 := min 9199 ((L - 1) * num / 100)
    let J0 := min (min 4667 B0) ((L - 1 - B0) / 7)
    let T0 := min 1390 (J0 / 3)
    if B0 + 7 * J0 < L then (B0, J0, T0, exact4dO1_8000 B0 J0 T0) else (0, 0, 0, 0)

private def bestSub8K17 (L : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pickBestSub (pickBestSub (cand8K17 L 25) (cand8K17 L 30))
    (pickBestSub (cand8K17 L 35) (cand8K17 L 40))

def wCapPR17 (r W_lo : ℕ) : ℕ :=
  let L := (r * W_lo + 1) / 2
  if 15777 < L then 0
  else min 427286700047 (430132548870 - (bestSubPR17 L).2.2.2)

def wCap8K17 (r W_lo : ℕ) : ℕ :=
  let L := (r * W_lo + 1) / 2
  if 43336 < L then 0
  else S4_8000 - (bestSub8K17 L).2.2.2

def checkPR17Loop (W_lo : ℕ) : ℕ → ℕ → ℕ → (ℕ × Bool)
  | 0, _, acc => (acc, false)
  | fuel + 1, r, acc =>
    let c := wCapPR17 r W_lo
    if c == 0 then (acc, true)
    else checkPR17Loop W_lo fuel (r + 1) (acc + c)

def checkPR17Kill (sh W_lo : ℕ) : Bool :=
  let res := checkPR17Loop W_lo 120 1 0
  res.2 && res.1 < pr714LayerNeed77 - sh * 427286700047

def check8K17Loop (W_lo : ℕ) : ℕ → ℕ → ℕ → (ℕ × Bool)
  | 0, _, acc => (acc, false)
  | fuel + 1, r, acc =>
    let c := wCap8K17 r W_lo
    if c == 0 then (acc, true)
    else check8K17Loop W_lo fuel (r + 1) (acc + c)

def check8K17Kill (sh W_lo : ℕ) : Bool :=
  let res := check8K17Loop W_lo 260 1 0
  res.2 && res.1 < layerNeed8000 - sh * symCount8000

theorem checkPR17Kill_22 : checkPR17Kill 22 1224 = true := by decide +kernel
theorem check8K17Kill_15 : check8K17Kill 15 662 = true := by decide +kernel
theorem check8K17Kill_6 : check8K17Kill 6 610 = true := by decide +kernel

private theorem candPR17_spec (L num : ℕ) :
    let e := candPR17 L num
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  unfold candPR17
  by_cases hL0 : L = 0
  · simp only [hL0, ↓reduceIte]
    exact ⟨by decide, by decide, by decide, fun h => by omega, Nat.zero_le _⟩
  · simp only [hL0, ↓reduceIte]
    set B0 := min 4024 ((L - 1) * num / 100)
    set J0 := min (min 1679 B0) ((L - 1 - B0) / 7)
    set T0 := min 500 (J0 / 3)
    by_cases hlt : B0 + 7 * J0 < L
    · simp only [hlt, ↓reduceIte]
      have hB : B0 ≤ 4024 := min_le_left _ _
      have hJ : J0 ≤ 1679 := (min_le_left _ _).trans (min_le_left _ _)
      have hJB : J0 ≤ B0 := (min_le_left _ _).trans (min_le_right _ _)
      have hT : T0 ≤ 500 := min_le_left _ _
      have hlb : exact4dO1_8000 B0 J0 T0 = ambCount8000_lb32 B0 J0 T0 := by
        unfold ambCount8000_lb32; dsimp only
        have h1 : min B0 10667 = B0 := min_eq_left (by omega)
        have h2 : min (min J0 4667) B0 = J0 := by rw [min_eq_left (by omega : J0 ≤ 4667), min_eq_left hJB]
        have h3 : min T0 1390 = T0 := min_eq_left (by omega)
        rw [h1, h2, h3]; simp only [show B0 < 9200 by omega, ↓reduceIte]
      exact ⟨hB, hJ, hT, fun _ => trivial, hlb ▸ ambCount8000_lb32_le B0 J0 T0⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, fun h => by omega, Nat.zero_le _⟩

private theorem bestSubPR17_spec (L : ℕ) :
    let e := bestSubPR17 L
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ → Prop := fun e =>
    e.1 ≤ 4024 ∧ e.2.1 ≤ 1679 ∧ e.2.2.1 ≤ 500 ∧
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1
  have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ}, P a → P b → P (pickBestSub a b) := fun ha hb => by
    unfold pickBestSub; split_ifs <;> assumption
  exact hpick (hpick (candPR17_spec L 25) (candPR17_spec L 30))
    (hpick (candPR17_spec L 35) (candPR17_spec L 40))

private theorem cand8K17_spec (L num : ℕ) :
    let e := cand8K17 L num
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  unfold cand8K17
  by_cases hL0 : L = 0
  · simp only [hL0, ↓reduceIte]; exact ⟨fun h => by omega, Nat.zero_le _⟩
  · simp only [hL0, ↓reduceIte]
    set B0 := min 9199 ((L - 1) * num / 100)
    set J0 := min (min 4667 B0) ((L - 1 - B0) / 7)
    set T0 := min 1390 (J0 / 3)
    by_cases hlt : B0 + 7 * J0 < L
    · simp only [hlt, ↓reduceIte]
      have hB : B0 ≤ 9199 := min_le_left _ _
      have hJ : J0 ≤ 4667 := (min_le_left _ _).trans (min_le_left _ _)
      have hJB : J0 ≤ B0 := (min_le_left _ _).trans (min_le_right _ _)
      have hT : T0 ≤ 1390 := min_le_left _ _
      have hlb : exact4dO1_8000 B0 J0 T0 = ambCount8000_lb32 B0 J0 T0 := by
        unfold ambCount8000_lb32; dsimp only
        have h1 : min B0 10667 = B0 := min_eq_left (by omega)
        have h2 : min (min J0 4667) B0 = J0 := by rw [min_eq_left hJ, min_eq_left hJB]
        have h3 : min T0 1390 = T0 := min_eq_left hT
        rw [h1, h2, h3]; simp only [show B0 < 9200 by omega, ↓reduceIte]
      exact ⟨fun _ => trivial, hlb ▸ ambCount8000_lb32_le B0 J0 T0⟩
    · simp only [hlt, ↓reduceIte]; exact ⟨fun h => by omega, Nat.zero_le _⟩

private theorem bestSub8K17_spec (L : ℕ) :
    let e := bestSub8K17 L
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ → Prop := fun e =>
    (0 < e.2.2.2 → e.1 + 7 * e.2.1 < L) ∧
    e.2.2.2 ≤ ambCount8000 e.1 e.2.1 e.2.2.1
  have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ}, P a → P b → P (pickBestSub a b) := fun ha hb => by
    unfold pickBestSub; split_ifs <;> assumption
  exact hpick (hpick (cand8K17_spec L 25) (cand8K17_spec L 30))
    (hpick (cand8K17_spec L 35) (cand8K17_spec L 40))

private theorem shrunk_symPow_weight_lb {T : Finset (Ideal GeoJets)}
    (hTp : ∀ ZP ∈ T, ZP.IsPrime) (hTht : ∀ ZP ∈ T, ZP.height ≤ 2)
    {W_kill r' : ℕ} (hr' : 1 ≤ r')
    {S_gen : GenJets} (hS0 : S_gen ≠ 0)
    (hSnot : ∀ ZP ∈ T, S_gen ∉ ZP.comap genToGeo)
    (hnone : ∀ g : GenJets, g ≠ 0 → (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) →
      W_kill ≤ linWeight 1 7 0 (shape4 g) + 2 * linWeight 1 7 0 (shape4 S_gen))
    {f : GenJets} (hf0 : f ≠ 0) (hSdvd : S_gen ^ r' ∣ f)
    (hf_sym : f ∈ symPowSubmodule T (fun ZP => ZP.comap genToGeo)
      (fun ZP hZ => (hTp ZP hZ).comap genToGeo) r') :
    (r' * W_kill + 1) / 2 ≤ linWeight 1 7 0 (shape4 f) := by
  classical
  let P_map : Ideal GeoJets → Ideal GenJets := fun ZP => ZP.comap genToGeo
  have hP_prime : ∀ ZP ∈ T, (P_map ZP).IsPrime := fun ZP hZ => (hTp ZP hZ).comap genToGeo
  have hP_ht : ∀ ZP ∈ T, (P_map ZP).height ≤ 2 := fun ZP hZ => by
    rw [height_comap_genToGeo_eq (hTp ZP hZ)]; exact hTht ZP hZ
  set W_S := linWeight 1 7 0 (shape4 S_gen)
  obtain ⟨f', hf_eq⟩ := hSdvd
  have hf'0 : f' ≠ 0 := fun h0 => hf0 (by rw [hf_eq, h0, mul_zero])
  have hf'_sym : f' ∈ symPowSubmodule T P_map hP_prime r' := fun ZP hZ => by
    have := hP_prime ZP hZ
    have h1 := hf_sym ZP hZ
    rw [hf_eq] at h1
    have hnot_pow : S_gen ^ r' ∉ P_map ZP := fun hm =>
      hSnot ZP hZ ((hP_prime ZP hZ).mem_of_pow_mem r' hm)
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime (P_map ZP))
      (⟨S_gen ^ r', hnot_pow⟩ : (P_map ZP).primeCompl)
    have hmem' : algebraMap GenJets (Localization.AtPrime (P_map ZP)) (S_gen ^ r') *
        algebraMap GenJets (Localization.AtPrime (P_map ZP)) f' ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P_map ZP)) ^ r' := by
      rw [← map_mul]; exact h1
    have hmul := (IsLocalRing.maximalIdeal (Localization.AtPrime (P_map ZP)) ^ r').mul_mem_left (↑u⁻¹) hmem'
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at hmul
    exact hmul
  have hlin_pow : ∀ k : ℕ, linWeight 1 7 0 (shape4 (S_gen ^ k)) = k * W_S := fun k => by
    induction k with
    | zero =>
      unfold linWeight shape4; dsimp only
      rw [pow_zero, MvPolynomial.totalDegree_one, MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]
      simp
    | succ n ih =>
      have hm := shape4_mul_eq (pow_ne_zero n hS0) hS0
      rw [pow_succ]; unfold linWeight at ih ⊢
      rw [hm.1, hm.2.1]
      have hWS : W_S = 1 * (shape4 S_gen).b + 7 * (shape4 S_gen).j + 0 * (shape4 S_gen).t := rfl
      linarith
  have hlin_f : linWeight 1 7 0 (shape4 f) = r' * W_S + linWeight 1 7 0 (shape4 f') := by
    have hm := shape4_mul_eq (pow_ne_zero r' hS0) hf'0
    rw [hf_eq]; unfold linWeight; rw [hm.1, hm.2.1]
    have h1 := hlin_pow r'
    unfold linWeight at h1; omega
  by_cases hW0 : W_kill ≤ 2 * W_S
  · have : r' * W_kill ≤ 2 * (r' * W_S) := by nlinarith
    omega
  · push Not at hW0
    set W_lo := W_kill - 2 * W_S
    have hmin' : ∀ g : GenJets, g ≠ 0 → (∀ ZP ∈ T, g ∈ P_map ZP) → W_lo ≤ linWeight 1 7 0 (shape4 g) :=
      fun g hg0 hgmem => by have := hnone g hg0 hgmem; omega
    have hr7 : (r' * W_lo + 1) / 2 ≤ linWeight 1 7 0 (shape4 f') := by
      by_cases hr1 : r' = 1
      · subst hr1
        have hmem : ∀ ZP ∈ T, f' ∈ P_map ZP := fun ZP hZ => by
          haveI : (P_map ZP).IsPrime := hP_prime ZP hZ
          have h1 := hf'_sym ZP hZ; unfold MemSymbolicPower at h1; rw [pow_one] at h1
          by_contra hnot
          exact ((IsLocalRing.mem_maximalIdeal _).mp h1)
            (IsLocalization.map_units _ (⟨f', hnot⟩ : (P_map ZP).primeCompl))
        have := hmin' f' hf'0 hmem; omega
      · have := r7_symbolic_power_weight_bound_K1p T P_map hP_prime hP_ht (W_b := 1) (W_j := 7) (W_t := 0)
          (C_W := W_lo) (r := r')
          (fun g hg hg0 => hmin' g hg0 (fun ZP hZ => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg ZP) hZ))
          hf'0 hf'_sym
        omega
    have hmul_eq : r' * W_kill = r' * W_lo + 2 * (r' * W_S) := by
      have : W_kill = W_lo + 2 * W_S := by omega
      rw [this]; ring
    omega

/-- **`2 * W_S` Shrunken `U_PR` `W = (1, 7, 0)` Min-Weight Extraction (`shrunk_bankPR_minW17_exists`).** -/
theorem shrunk_bankPR_minW17_exists {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) {sh W_kill : ℕ} (hsh : sh < 11662)
    (hchk : checkPR17Kill sh W_kill = true)
    (T : Finset (Ideal GeoJets))
    (hTp : ∀ ZP ∈ T, ZP.IsPrime) (hTht : ∀ ZP ∈ T, ZP.height ≤ 2)
    (hTkept : ∀ ZP ∈ T, IsKeptSurface (bankPR_77 hm sh hsh) ZP)
    (S_gen : GenJets) (hS0 : S_gen ≠ 0)
    (hSdvd : IsKeptFactor (bankPR_77 hm sh hsh) S_gen)
    (hSnot : ∀ ZP ∈ T, S_gen ∉ ZP.comap genToGeo) :
    ∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + 2 * linWeight 1 7 0 (shape4 S_gen) < W_kill := by
  classical
  set B := bankPR_77 hm sh hsh
  by_contra hnone; push Not at hnone
  have hno_small (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662)
      (f : GenJets) (hf0 : f ≠ 0) (hfU : f ∈ B.U (r' + sh)) :
      (r' * W_kill + 1) / 2 ≤ linWeight 1 7 0 (shape4 f) := by
    have hr_mem : r' + sh ∈ Finset.Icc (sh + 1) 11662 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    have hf_sym : f ∈ symPowSubmodule T (fun ZP => ZP.comap genToGeo)
        (fun ZP hZ => (hTp ZP hZ).comap genToGeo) r' := fun ZP hZ => by
      haveI : (ZP.comap genToGeo).IsPrime := (hTp ZP hZ).comap genToGeo
      have hkept := hTkept ZP hZ (r' + sh) hr_mem f hfU ((hTp ZP hZ).comap genToGeo)
      change MemSymbolicPower (ZP.comap genToGeo) (r' + sh - sh) f at hkept
      rwa [show r' + sh - sh = r' by omega] at hkept
    have hdvd : S_gen ^ r' ∣ f := by
      have h1 := hSdvd (r' + sh) hr_mem f hfU
      change S_gen ^ (r' + sh - sh) ∣ f at h1
      rwa [show r' + sh - sh = r' by omega] at h1
    exact shrunk_symPow_weight_lb hTp hTht hr' hS0 hSnot hnone hf0 hdvd hf_sym
  haveI : Module.Finite GenericField (jetSubmodule8000 GenericField) := jetSubmodule8000_finite
  have : Module.Finite GenericField (jetBoxSubmodule GenericField 4024 1679 500) :=
    Module.Finite.of_injective (Submodule.inclusion (jetBoxSubmodule_le_jetSubmodule8000 4024 1679 500))
      (Submodule.inclusion_injective _)
  have hU_le_box (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662) :
      B.U (r' + sh) ≤ jetBoxSubmodule GenericField 4024 1679 500 := fun f hf => by
    have hr_mem : r' + sh ∈ Finset.Icc 1 11662 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    rw [jetBoxSubmodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hcol := B.hsupp (r' + sh) hr_mem f hf hm
    have hbox : (m.sum fun _ c => c) ≤ 4024 ∧ (m.sum fun i c => i.val * c) ≤ 1679 ∧ m 3 ≤ 500 :=
      B.hcols_box m hcol
    have hg : m.weight gradeWeight = m.sum fun _ c => c := jetExp_weight_grade m
    have ho : m.weight oldWeight = m.sum fun i c => i.val * c := jetExp_weight_old m
    have h123 : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
      rw [ho, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    have hcap8 : m 1 + m 2 + m 3 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 (m.weight gradeWeight) := by
      have hq : m.weight gradeWeight ≤ 4024 := by rw [hg]; exact hbox.1
      have hanti := Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq
      have hc : 1679 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4024 := by decide
      exact h123.trans ((by rw [ho]; exact hbox.2.1 : m.weight oldWeight ≤ 1679).trans (hc.trans hanti))
    exact ⟨⟨by rw [hg]; exact hbox.1.trans (by decide), by rw [ho]; exact hbox.2.1.trans (by decide),
      hbox.2.2.trans (by decide), hcap8⟩, hbox.1, hbox.2.1, hbox.2.2⟩
  have hcap_r (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ 11662) :
      B.d (r' + sh) ≤ wCapPR17 r' W_kill := by
    have hr_mem : r' + sh ∈ Finset.Icc 1 11662 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    set L := (r' * W_kill + 1) / 2
    unfold wCapPR17; dsimp only
    change B.d (r' + sh) ≤ if 15777 < L then 0 else min 427286700047 (430132548870 - (bestSubPR17 L).2.2.2)
    split_ifs with hLbig
    · rw [← B.hfin (r' + sh) hr_mem]
      have hbot : B.U (r' + sh) = ⊥ := by
        rw [eq_bot_iff]; intro f hf; by_contra hf0
        have hLf := hno_small r' hr' hr_le f hf0 hf
        have hfb := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ (hU_le_box r' hr' hr_le hf))
        unfold linWeight at hLf; omega
      rw [hbot]; simp
    · refine le_min (B.hd_le (r' + sh)) ?_
      let e := bestSubPR17 L
      have heSpec := bestSubPR17_spec L
      obtain ⟨heB, heJ, heT, heLt, heCard⟩ := heSpec
      by_cases he0 : e.2.2.2 = 0
      · change B.d (r' + sh) ≤ 430132548870 - e.2.2.2
        rw [he0, Nat.sub_zero]
        exact (B.hd_le (r' + sh)).trans (show (427286700047 : ℕ) ≤ 430132548870 by decide)
      · have hdisj : B.U (r' + sh) ⊓ jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfU, hfb⟩; by_contra hf0
          have hLf := hno_small r' hr' hr_le f hf0 hfU
          have hbox := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ hfb)
          have hlt := heLt (Nat.pos_of_ne_zero he0)
          unfold linWeight at hLf; dsimp only [e] at hbox hlt; omega
        have hgr := grassmann_inf_finrank (B₀ := jetBoxSubmodule GenericField 4024 1679 500)
          (W := B.U (r' + sh)) (B₂ := jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1)
          (hU_le_box r' hr' hr_le) (jetBoxSubmodule_mono_c heB heJ heT)
        rw [hdisj, finrank_bot, add_zero, B.hfin (r' + sh) hr_mem,
          jetBoxSubmodule_finrank, jetBoxSubmodule_finrank, ambCount8000_prBox] at hgr
        change B.d (r' + sh) ≤ 430132548870 - e.2.2.2
        dsimp only [e] at hgr heCard ⊢; omega
  have hloop : ∀ fuel r0 acc, 1 ≤ r0 → (checkPR17Loop W_kill fuel r0 acc).2 = true →
      acc + ∑ r' ∈ Finset.Icc r0 (11662 - sh), B.d (r' + sh) ≤
        (checkPR17Loop W_kill fuel r0 acc).1 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [checkPR17Loop] at h
    | succ m ih =>
      intro r0 acc hr0 hstop
      unfold checkPR17Loop at hstop ⊢; dsimp only at hstop ⊢
      split_ifs at hstop ⊢ with hc0
      · have hw0 : wCapPR17 r0 W_kill = 0 := beq_iff_eq.mp hc0
        have hbig : 15777 < (r0 * W_kill + 1) / 2 := by
          set L0 := (r0 * W_kill + 1) / 2
          by_contra hle; unfold wCapPR17 at hw0; change (if 15777 < L0 then 0 else min 427286700047 (430132548870 - (bestSubPR17 L0).2.2.2)) = 0 at hw0
          rw [if_neg hle] at hw0
          have hspec := (bestSubPR17_spec L0).2.2.2.2
          by_cases h0 : (bestSubPR17 L0).2.2.2 = 0
          · omega
          · have hltL := (bestSubPR17_spec L0).2.2.2.1 (Nat.pos_of_ne_zero h0)
            have hne : (bestSubPR17 L0).1 < 4024 ∨ (bestSubPR17 L0).2.1 < 1679 := by omega
            have hlt430 : ambCount8000 (bestSubPR17 L0).1 (bestSubPR17 L0).2.1 (bestSubPR17 L0).2.2.1 < 430132548870 := by
              rcases hne with hb | hj
              · have h2 : exact4dO1_8000 4023 1679 500 < 430132548870 := by decide
                have h3 : exact4dO1_8000 4023 1679 500 = ambCount8000 4023 1679 500 :=
                  exact4dO1Raw_eq_ambCount8000 4023 1679 500 (by decide) (by decide) (by decide) (by decide)
                    (fun q hq => (by decide : 1679 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4023).trans
                      (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
                have h4 := ambCount8000_mono (by omega : (bestSubPR17 L0).1 ≤ 4023) (bestSubPR17_spec L0).2.1 (bestSubPR17_spec L0).2.2.1
                omega
              · have h2 : exact4dO1_8000 4024 1678 500 < 430132548870 := by decide
                have h3 : exact4dO1_8000 4024 1678 500 = ambCount8000 4024 1678 500 :=
                  exact4dO1Raw_eq_ambCount8000 4024 1678 500 (by decide) (by decide) (by decide) (by decide)
                    (fun q hq => (by decide : 1678 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 4024).trans
                      (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
                have h4 := ambCount8000_mono (bestSubPR17_spec L0).1 (by omega : (bestSubPR17 L0).2.1 ≤ 1678) (bestSubPR17_spec L0).2.2.1
                omega
            omega
        have hz : ∑ r' ∈ Finset.Icc r0 (11662 - sh), B.d (r' + sh) = 0 := by
          refine Finset.sum_eq_zero fun r' hr' => ?_
          have hr'1 := (Finset.mem_Icc.mp hr').1; have hr'2 := (Finset.mem_Icc.mp hr').2
          have hcap := hcap_r r' (by omega) (by omega)
          have hL_ge : (r0 * W_kill + 1) / 2 ≤ (r' * W_kill + 1) / 2 :=
            Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hr'1) 1)
          unfold wCapPR17 at hcap; simp only [lt_of_lt_of_le hbig hL_ge, ↓reduceIte] at hcap
          exact Nat.eq_zero_of_le_zero hcap
        rw [hz, add_zero]
      · have hrec := ih (r0 + 1) (acc + wCapPR17 r0 W_kill) (by omega) hstop
        by_cases hle : r0 ≤ 11662 - sh
        · have hsp : Finset.Icc r0 (11662 - sh) = insert r0 (Finset.Icc (r0 + 1) (11662 - sh)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hc := hcap_r r0 hr0 (by omega); omega
        · have he1 : Finset.Icc r0 (11662 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc (r0 + 1) (11662 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he1, Finset.sum_empty]; rw [he2, Finset.sum_empty, add_zero] at hrec; omega
  unfold checkPR17Kill at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := hloop 120 1 0 le_rfl hchk.1
  rw [zero_add] at hsum
  have hlt : ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) < pr714LayerNeed77 - sh * 427286700047 :=
    hsum.trans_lt hchk.2
  have hge : pr714LayerNeed77 - sh * 427286700047 ≤ ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) := by
    have hsp : Finset.Icc 1 11662 = Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) 11662 := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 sh) (Finset.Icc (sh + 1) 11662) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have htot := B.hsum
    change pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11662, B.d r at htot
    rw [hsp, Finset.sum_union hdisj] at htot
    have hhead : ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ sh * 427286700047 := by
      calc ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ ∑ _ ∈ Finset.Icc 1 sh, 427286700047 :=
            Finset.sum_le_sum fun r _ => B.hd_le r
        _ = sh * 427286700047 := by simp [Nat.card_Icc]
    have hshift : ∑ r ∈ Finset.Icc (sh + 1) 11662, B.d r =
        ∑ r' ∈ Finset.Icc 1 (11662 - sh), B.d (r' + sh) := by
      refine Finset.sum_nbij (fun r => r - sh)
        (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
          dsimp only at h; omega)
        (fun r' hr' => by
          have hr'1 := Finset.mem_Icc.mp hr'
          exact ⟨r' + sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; congr 1; omega)
    omega
  omega

/-- **`2 * W_S` Shrunken `U_8000` `W = (1, 7, 0)` Min-Weight Extraction (`shrunk_bank8000_minW17_exists`).** -/
theorem shrunk_bank8000_minW17_exists {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) {sh W_kill : ℕ} (hsh : sh < maxOrder8000)
    (hchk : check8K17Kill sh W_kill = true)
    (T : Finset (Ideal GeoJets))
    (hTp : ∀ ZP ∈ T, ZP.IsPrime) (hTht : ∀ ZP ∈ T, ZP.height ≤ 2)
    (hTkept : ∀ ZP ∈ T, IsKeptSurface (bank8000_77 hm sh hsh) ZP)
    (S_gen : GenJets) (hS0 : S_gen ≠ 0)
    (hSdvd : IsKeptFactor (bank8000_77 hm sh hsh) S_gen)
    (hSnot : ∀ ZP ∈ T, S_gen ∉ ZP.comap genToGeo) :
    ∃ g : GenJets, g ≠ 0 ∧ (∀ ZP ∈ T, g ∈ ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + 2 * linWeight 1 7 0 (shape4 S_gen) < W_kill := by
  classical
  set B := bank8000_77 hm sh hsh
  by_contra hnone; push Not at hnone
  have hno_small (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000)
      (f : GenJets) (hf0 : f ≠ 0) (hfU : f ∈ B.U (r' + sh)) :
      (r' * W_kill + 1) / 2 ≤ linWeight 1 7 0 (shape4 f) := by
    have hr_mem : r' + sh ∈ Finset.Icc (sh + 1) maxOrder8000 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    have hf_sym : f ∈ symPowSubmodule T (fun ZP => ZP.comap genToGeo)
        (fun ZP hZ => (hTp ZP hZ).comap genToGeo) r' := fun ZP hZ => by
      haveI : (ZP.comap genToGeo).IsPrime := (hTp ZP hZ).comap genToGeo
      have hkept := hTkept ZP hZ (r' + sh) hr_mem f hfU ((hTp ZP hZ).comap genToGeo)
      change MemSymbolicPower (ZP.comap genToGeo) (r' + sh - sh) f at hkept
      rwa [show r' + sh - sh = r' by omega] at hkept
    have hdvd : S_gen ^ r' ∣ f := by
      have h1 := hSdvd (r' + sh) hr_mem f hfU
      change S_gen ^ (r' + sh - sh) ∣ f at h1
      rwa [show r' + sh - sh = r' by omega] at h1
    exact shrunk_symPow_weight_lb hTp hTht hr' hS0 hSnot hnone hf0 hdvd hf_sym
  have : Module.Finite GenericField (jetSubmodule8000 GenericField) := jetSubmodule8000_finite
  have hU_le_8k (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000) :
      B.U (r' + sh) ≤ jetSubmodule8000 GenericField := fun f hf => by
    have hr_mem : r' + sh ∈ Finset.Icc 1 maxOrder8000 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    rw [jetSubmodule8000, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hcol := B.hsupp (r' + sh) hr_mem f hf hm
    simpa only [B, bank8000_77, jetColumns8000, Set.Finite.mem_toFinset] using hcol
  have hcap_r (r' : ℕ) (hr' : 1 ≤ r') (hr_le : r' + sh ≤ maxOrder8000) :
      B.d (r' + sh) ≤ wCap8K17 r' W_kill := by
    have hr_mem : r' + sh ∈ Finset.Icc 1 maxOrder8000 := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
    set L := (r' * W_kill + 1) / 2
    unfold wCap8K17; dsimp only
    change B.d (r' + sh) ≤ if 43336 < L then 0 else S4_8000 - (bestSub8K17 L).2.2.2
    split_ifs with hLbig
    · rw [← B.hfin (r' + sh) hr_mem]
      have hbot : B.U (r' + sh) = ⊥ := by
        rw [eq_bot_iff]; intro f hf; by_contra hf0
        have hLf := hno_small r' hr' hr_le f hf0 hf
        have hfb : (shape4 f).b ≤ 10667 := by
          simp only [shape4, MvPolynomial.totalDegree]
          exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp (r' + sh) hr_mem f hf hm)).1
        have hfj : (shape4 f).j ≤ 4667 := by
          simp only [shape4, MvPolynomial.weightedTotalDegree]
          refine Finset.sup_le fun m hm => ?_
          have h1 : (m.sum fun i c => i.val * c) ≤ 4667 := (B.hcols_box m (B.hsupp (r' + sh) hr_mem f hf hm)).2.1
          have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.sum fun i c => i.val * c := by
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, mul_comm]
          rw [ho]; exact h1
        unfold linWeight at hLf; omega
      rw [hbot]; simp
    · let e := bestSub8K17 L
      have heSpec := bestSub8K17_spec L
      obtain ⟨heLt, heCard⟩ := heSpec
      by_cases he0 : e.2.2.2 = 0
      · change B.d (r' + sh) ≤ S4_8000 - e.2.2.2
        rw [he0, Nat.sub_zero]; exact B.hd_le (r' + sh)
      · have hdisj : B.U (r' + sh) ⊓ jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfU, hfb⟩; by_contra hf0
          have hLf := hno_small r' hr' hr_le f hf0 hfU
          have hbox := mem_box4Submodule_iff.mp (jetBoxSubmodule_le_box4 _ _ _ hfb)
          have hlt := heLt (Nat.pos_of_ne_zero he0)
          unfold linWeight at hLf; dsimp only [e] at hbox hlt; omega
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule8000 GenericField)
          (W := B.U (r' + sh)) (B₂ := jetBoxSubmodule GenericField e.1 e.2.1 e.2.2.1)
          (hU_le_8k r' hr' hr_le) (jetBoxSubmodule_le_jetSubmodule8000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, B.hfin (r' + sh) hr_mem,
          jetSubmodule8000_finrank, jetBoxSubmodule_finrank] at hgr
        change B.d (r' + sh) ≤ S4_8000 - e.2.2.2
        dsimp only [e] at hgr heCard ⊢; omega
  have hloop : ∀ fuel r0 acc, 1 ≤ r0 → (check8K17Loop W_kill fuel r0 acc).2 = true →
      acc + ∑ r' ∈ Finset.Icc r0 (maxOrder8000 - sh), B.d (r' + sh) ≤
        (check8K17Loop W_kill fuel r0 acc).1 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [check8K17Loop] at h
    | succ m ih =>
      intro r0 acc hr0 hstop
      unfold check8K17Loop at hstop ⊢; dsimp only at hstop ⊢
      split_ifs at hstop ⊢ with hc0
      · have hw0 : wCap8K17 r0 W_kill = 0 := beq_iff_eq.mp hc0
        have hbig : 43336 < (r0 * W_kill + 1) / 2 := by
          set L0 := (r0 * W_kill + 1) / 2
          by_contra hle; unfold wCap8K17 at hw0; change (if 43336 < L0 then 0 else S4_8000 - (bestSub8K17 L0).2.2.2) = 0 at hw0
          rw [if_neg hle] at hw0
          have hle9199 : (bestSub8K17 L0).2.2.2 ≤ exact4dO1_8000 9199 4667 1390 := by
            have hcand (L num : ℕ) : (cand8K17 L num).2.2.2 ≤ exact4dO1_8000 9199 4667 1390 := by
              have h1' := (cand8K17_spec L num).2
              have hle : (cand8K17 L num).1 ≤ 9199 ∧ (cand8K17 L num).2.1 ≤ 4667 ∧ (cand8K17 L num).2.2.1 ≤ 1390 := by
                unfold cand8K17; by_cases h1 : L = 0
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  split_ifs
                  · exact ⟨min_le_left _ _, (min_le_left _ _).trans (min_le_left _ _), min_le_left _ _⟩
                  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
              have h2' := ambCount8000_mono hle.1 hle.2.1 hle.2.2
              have h3 : exact4dO1_8000 9199 4667 1390 = ambCount8000 9199 4667 1390 :=
                exact4dO1Raw_eq_ambCount8000 9199 4667 1390 (by decide) (by decide) (by decide) (by decide)
                  (fun q hq => (by decide : 4667 ≤ Koala6978.Jet4.Row4Bank8000.cap8000 9199).trans
                    (Koala6978.Jet4.Row4Bank8000.cap8000_antitone hq))
              omega
            have hpick : ∀ {a b : ℕ × ℕ × ℕ × ℕ} {M : ℕ}, a.2.2.2 ≤ M → b.2.2.2 ≤ M → (pickBestSub a b).2.2.2 ≤ M :=
              fun ha hb => by unfold pickBestSub; split_ifs <;> assumption
            exact hpick (hpick (hcand L0 25) (hcand L0 30)) (hpick (hcand L0 35) (hcand L0 40))
          have hltS : exact4dO1_8000 9199 4667 1390 < S4_8000 := by decide
          omega
        have hz : ∑ r' ∈ Finset.Icc r0 (maxOrder8000 - sh), B.d (r' + sh) = 0 := by
          refine Finset.sum_eq_zero fun r' hr' => ?_
          have hr'1 := (Finset.mem_Icc.mp hr').1; have hr'2 := (Finset.mem_Icc.mp hr').2
          have hcap := hcap_r r' (by omega) (by omega)
          have hL_ge : (r0 * W_kill + 1) / 2 ≤ (r' * W_kill + 1) / 2 :=
            Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hr'1) 1)
          unfold wCap8K17 at hcap; simp only [lt_of_lt_of_le hbig hL_ge, ↓reduceIte] at hcap
          exact Nat.eq_zero_of_le_zero hcap
        rw [hz, add_zero]
      · have hrec := ih (r0 + 1) (acc + wCap8K17 r0 W_kill) (by omega) hstop
        by_cases hle : r0 ≤ maxOrder8000 - sh
        · have hsp : Finset.Icc r0 (maxOrder8000 - sh) = insert r0 (Finset.Icc (r0 + 1) (maxOrder8000 - sh)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hc := hcap_r r0 hr0 (by omega); omega
        · have he1 : Finset.Icc r0 (maxOrder8000 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc (r0 + 1) (maxOrder8000 - sh) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he1, Finset.sum_empty]; rw [he2, Finset.sum_empty, add_zero] at hrec; omega
  unfold check8K17Kill at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := hloop 260 1 0 le_rfl hchk.1
  rw [zero_add] at hsum
  have hlt : ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) < layerNeed8000 - sh * symCount8000 :=
    hsum.trans_lt hchk.2
  have hge : layerNeed8000 - sh * symCount8000 ≤ ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) := by
    have hsp : Finset.Icc 1 maxOrder8000 = Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) maxOrder8000 := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 sh) (Finset.Icc (sh + 1) maxOrder8000) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have htot := B.hsum
    change layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000, B.d r at htot
    rw [hsp, Finset.sum_union hdisj] at htot
    have hhead : ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ sh * symCount8000 := by
      calc ∑ r ∈ Finset.Icc 1 sh, B.d r ≤ ∑ _ ∈ Finset.Icc 1 sh, symCount8000 :=
            Finset.sum_le_sum fun r _ => B.hd_le r
        _ = sh * symCount8000 := by simp [Nat.card_Icc]
    have hshift : ∑ r ∈ Finset.Icc (sh + 1) maxOrder8000, B.d r =
        ∑ r' ∈ Finset.Icc 1 (maxOrder8000 - sh), B.d (r' + sh) := by
      refine Finset.sum_nbij (fun r => r - sh)
        (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
          dsimp only at h; omega)
        (fun r' hr' => by
          have hr'1 := Finset.mem_Icc.mp hr'
          exact ⟨r' + sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; congr 1; omega)
    omega
  omega

end Banks2370


end
end Koala6978.Jet4.Subcase2bCase2a

end

-- merged module: Jet4_Subcase2b5D
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-!
# 5D `enext` 4-Cut, `HasTwPair` Integration (`ZERO` `TrueWeightLE g`), & Exact `flowNumerator` Growth (`Jet4_Subcase2b5D`)

Provides:
1. `trueWeight_of_dvd`, `trueWeight_separant`, exact `flowNumerator_shape_le` & `tangentCut_shape_le` (`1 * v * (bf - 1, jf - 2)`).
2. `invariant_iff_of_mul_not_mem`, `membershipTest_mem_iff_of_mul_not_mem`, `simpleCut_of_mul_not_mem` for singular `g_Z = G * H`.
3. `HasTwPair`, `integrate_no_g_tw_77`, and `continued_marks_bound_no_g_tw_77` (ZERO `TrueWeightLE F` needed!).
4. Generalized 5D `enext` 4-cut `bkk_4cut_gen_5D_enext` (per-`ZP` `g_of ZP`, arbitrary `(c3_nk, lZ)`, `includeInv : Bool`),
   `bkk_4cut_sing_curve_5D_bvp` (`k(γ) > k(ZP)`, `c3 = c0`), and `bkk_4cut_sub1b_5D_enext` (`Q_230 ∉ ZP` cut).
-/

namespace Koala6978.Jet4.Subcase2b5D

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_6 (GeoJets GeoField GenericField toGeneric separant intersectionIdeal cycleLength
  divisorIdeal markIdeal Invariant)
open K1_13_6_2_4 (pointIdeal cylinder sectionIdeal oldEmbedding OfDim DimLE LengthAt)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder VanishesTo exists_minimal_proper_hasse_cut
  hasseDeriv_map orderAt_hasseDeriv mem_maximalIdeal_pow_of_vanishesTo
  principalCut_cycleLength_ge)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 bjhAdd bjhScale bjhMix Allowed3
  bjhLiftedCap capFamily6 zero_mem6 mixedDegree6 mixedDegree6_nonneg
  properCut6 divisorBound6 cycleComparison6 ambient_budget6)
open Koala6978.Jet4.Subcase2bRoute (enextPoly enextPoly_allowed3 evalAlg5_enextPoly_eq_zero
  enextPoly_mem_iff_membershipTest_mem bvpPoly bvpPoly_allowed3 evalAlg5_bvpPoly_iff)
open Koala6978.Jet4.Descent (Messages6977 evalAlg5 jetPoint5Alg toAlg5 liftRow4To5 flowRow4To5
  cutCycle_bounds_77 allowed3_mono allowed3_hasseDeriv allowed3Row5_mono
  allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5 atJet_flowRow4To5
  cycleLength_intersection_ge_of_vanishesTo hasseDeriv_comp_vanishesTo
  nodeCapacity_count_77 errors6977 incidenceGap6977)
open Koala6978.Jet4.Subcase2bCase2a (mixedDegree6_scale_slot3 mixedDegree6_add_scale_slot3)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat bvpTerm enxTerm mainSharedCostBvp mainSharedCostEnx)
open MvPolynomial (affineDegree affineDegree_nonneg)
open scoped BigOperators

/-! ## Section 1: Exact `TrueWeightLE`, `flowNumerator` / `tangentCut` Shape, & Factor Equivalence -/

/-- Exact divisibility preservation of `K1_13.TrueWeightLE` via weighted degree in `Option (Fin 4)`. -/
theorem trueWeight_of_dvd {A B Q : Row 4} {D : ℕ}
    (hQ : Q ≠ 0) (hmul : Q = A * B) (hTW : K1_13.TrueWeightLE Q D) :
    K1_13.TrueWeightLE A D := by
  classical
  have hA0 : A ≠ 0 := fun h => hQ (by rw [hmul, h, zero_mul])
  have hB0 : B ≠ 0 := fun h => hQ (by rw [hmul, h, mul_zero])
  let eA := (MvPolynomial.optionEquivRight Geom (Fin 4)).symm A
  let eB := (MvPolynomial.optionEquivRight Geom (Fin 4)).symm B
  let eQ := (MvPolynomial.optionEquivRight Geom (Fin 4)).symm Q
  have heQ : eQ = eA * eB := by simp only [eQ, eA, eB, hmul, map_mul]
  have heA0 : eA ≠ 0 := fun h => hA0 ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm.injective (h.trans (map_zero _).symm))
  have heB0 : eB ≠ 0 := fun h => hB0 ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm.injective (h.trans (map_zero _).symm))
  let w : Option (Fin 4) → ℕ := fun v => v.elim 1 (fun i => 133671 - i.val)
  have hw_eval (m : Fin 4 →₀ ℕ) (n : ℕ) :
      (m.optionElim n).weight w = n + m.sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp), Fintype.sum_option]
    simp only [w, Option.elim_none, Option.elim_some, smul_eq_mul, mul_one,
      Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]
    congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm (m i) (133671 - i.val)
  have hTW_eQ : ∀ u ∈ eQ.support, u.weight w ≤ D := fun u hu => by
    let m : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![u (some 0), u (some 1), u (some 2), u (some 3)]
    have hu_eq : m.optionElim (u none) = u := by
      ext v; cases v with
      | none => simp
      | some j => fin_cases j <;> simp [m]
    have hcoeff : (Q.coeff m).coeff (u none) ≠ 0 := by
      rw [← hu_eq] at hu
      have h1 := MvPolynomial.mem_support_iff.mp hu
      rwa [show eQ.coeff (m.optionElim (u none)) = (Q.coeff m).coeff (u none) from by
        change ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm Q).coeff _ = _
        rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]] at h1
    have hm : m ∈ Q.support := MvPolynomial.mem_support_iff.mpr fun h0 => by rw [h0, Polynomial.coeff_zero] at hcoeff; exact hcoeff rfl
    have hdeg : u none ≤ (Q.coeff m).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
    have hq := hTW m hm
    rw [← hu_eq, hw_eval]; omega
  let keyF (u : Option (Fin 4) →₀ ℕ) (i : Fin 6) : ℕ :=
    match i.val with
    | 0 => u.weight w
    | 1 => u none
    | 2 => u (some 0)
    | 3 => u (some 1)
    | 4 => u (some 2)
    | _ => u (some 3)
  let key (u : Option (Fin 4) →₀ ℕ) : Lex (Fin 6 → ℕ) := toLex (keyF u)
  have hmaxB : ∃ b ∈ eB.support, ∀ b' ∈ eB.support, key b' ≤ key b :=
    eB.support.exists_max_image key (MvPolynomial.support_nonempty.mpr heB0)
  obtain ⟨b, hb, hb_max⟩ := hmaxB
  have hmaxA : ∃ a ∈ eA.support, ∀ a' ∈ eA.support, key a' ≤ key a :=
    eA.support.exists_max_image key (MvPolynomial.support_nonempty.mpr heA0)
  obtain ⟨a, ha, ha_max⟩ := hmaxA
  have hlex_le_add {f₁ g₁ f₂ g₂ : Fin 6 → ℕ}
      (hx : toLex f₁ ≤ toLex f₂) (hy : toLex g₁ ≤ toLex g₂)
      (hsum : ∀ i : Fin 6, f₁ i + g₁ i = f₂ i + g₂ i) :
      f₁ = f₂ := by
    by_contra hne
    have h1 : toLex f₁ < toLex f₂ := lt_of_le_of_ne hx (fun h => hne (congrArg ofLex h))
    rcases h1 with ⟨i, hi_eq, hi_lt⟩
    change ∀ j < i, f₁ j = f₂ j at hi_eq
    change f₁ i < f₂ i at hi_lt
    rcases eq_or_lt_of_le hy with heq | ⟨j, hj_eq, hj_lt⟩
    · have hg : g₁ i = g₂ i := congrFun (congrArg ofLex heq) i
      have := hsum i; omega
    · change ∀ k < j, g₁ k = g₂ k at hj_eq
      change g₁ j < g₂ j at hj_lt
      rcases lt_trichotomy j i with hji | rfl | hij
      · have := hi_eq j hji; have := hsum j; omega
      · have := hsum j; omega
      · have := hj_eq i hij; have := hsum i; omega
  have hab_mem : a + b ∈ eQ.support := by
    rw [heQ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.mem_support_iff.mp hb)
    · rintro ⟨a', b'⟩ hmem hne
      by_cases ha' : a' ∈ eA.support
      · by_cases hb' : b' ∈ eB.support
        · exfalso
          have hsum : a' + b' = a + b := Finset.mem_antidiagonal.mp hmem
          have hsumF : ∀ i : Fin 6, keyF a' i + keyF b' i = keyF a i + keyF b i := fun i => by
            fin_cases i
            · change a'.weight w + b'.weight w = a.weight w + b.weight w
              rw [← map_add, ← map_add, hsum]
            · change a' none + b' none = a none + b none
              rw [← Finsupp.add_apply, ← Finsupp.add_apply, hsum]
            · change a' (some 0) + b' (some 0) = a (some 0) + b (some 0)
              rw [← Finsupp.add_apply, ← Finsupp.add_apply, hsum]
            · change a' (some 1) + b' (some 1) = a (some 1) + b (some 1)
              rw [← Finsupp.add_apply, ← Finsupp.add_apply, hsum]
            · change a' (some 2) + b' (some 2) = a (some 2) + b (some 2)
              rw [← Finsupp.add_apply, ← Finsupp.add_apply, hsum]
            · change a' (some 3) + b' (some 3) = a (some 3) + b (some 3)
              rw [← Finsupp.add_apply, ← Finsupp.add_apply, hsum]
          have hkeq : keyF a' = keyF a := hlex_le_add (ha_max a' ha') (hb_max b' hb') hsumF
          have ha_eq : a' = a := by
            ext v
            cases v with
            | none => exact congrFun hkeq 1
            | some j =>
              fin_cases j
              · exact congrFun hkeq 2
              · exact congrFun hkeq 3
              · exact congrFun hkeq 4
              · exact congrFun hkeq 5
          subst ha_eq
          have hb_eq : b' = b := add_left_cancel hsum
          exact hne (Prod.ext rfl hb_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hb', mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha', zero_mul]
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have ha_le_D : a.weight w ≤ D := by
    have h := hTW_eQ (a + b) hab_mem
    rw [map_add] at h; omega
  intro m hm
  let n := (A.coeff m).natDegree
  have hc : (A.coeff m).coeff n ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]; exact MvPolynomial.mem_support_iff.mp hm
  have hu : m.optionElim n ∈ eA.support := by
    rw [MvPolynomial.mem_support_iff]
    change ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm A).coeff (m.optionElim n) ≠ 0
    rwa [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]
  have hle : (m.optionElim n).weight w ≤ a.weight w := by
    have hk := ha_max (m.optionElim n) hu
    rcases eq_or_lt_of_le hk with heq | ⟨i, hi_eq, hi_lt⟩
    · exact (congrFun (congrArg ofLex heq) 0).le
    · change ∀ j < i, keyF (m.optionElim n) j = keyF a j at hi_eq
      change keyF (m.optionElim n) i < keyF a i at hi_lt
      by_cases hi0 : i = 0
      · subst hi0; exact hi_lt.le
      · exact (hi_eq 0 (Fin.pos_of_ne_zero hi0)).le
  rw [← hw_eval m n]
  exact hle.trans ha_le_D

theorem trueWeight_separant {P : Row 4} {D : ℕ} (hP : K1_13.TrueWeightLE P D) :
    K1_13.TrueWeightLE (separant P) D := by
  have h := Koala6978.Jet4.Subcase2bRow4.trueWeight_hasseDeriv hP (Finsupp.single (3 : Fin 4) 1)
  have heq : separant P = hasseDeriv (Finsupp.single (3 : Fin 4) 1) P := by
    ext m
    rw [separant, MvPolynomial.coeff_pderiv, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    rw [Fin.prod_univ_four]
    simp [Finsupp.single_apply, mul_comm]
  rwa [heq]

theorem trueWeight_iter_separant {P : Row 4} {D : ℕ} (hP : K1_13.TrueWeightLE P D) (k : ℕ) :
    K1_13.TrueWeightLE ((separant^[k]) P) D := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [Function.iterate_succ_apply']; exact trueWeight_separant ih

/-- Exact `1 * p` (`b_f - 1, j_f - 2`) shape growth of `K1_13_6.flowNumerator f P`! -/
theorem flowNumerator_bj_le {f P : Row 4} {bf jf bp jp : ℕ}
    (hf_b : f.totalDegree ≤ bf) (hf_j : indexDegree f ≤ jf)
    (hP_b : P.totalDegree ≤ bp) (hP_j : indexDegree P ≤ jp)
    (hbf : 1 ≤ bf) (hjf : 3 ≤ jf) :
    (K1_13_6.flowNumerator f P).totalDegree ≤ bp + (bf - 1) ∧
    indexDegree (K1_13_6.flowNumerator f P) ≤ jp + (jf - 2) := by
  have hdeg_pderiv (Q : Row 4) (i : Fin 4) {b j : ℕ} (hb : Q.totalDegree ≤ b) (hj : indexDegree Q ≤ j) :
      (MvPolynomial.pderiv i Q).totalDegree ≤ b - 1 ∧ indexDegree (MvPolynomial.pderiv i Q) ≤ j - i.val := by
    have hsupp : ∀ m ∈ (MvPolynomial.pderiv i Q).support, m + Finsupp.single i 1 ∈ Q.support := fun m hm => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      rw [MvPolynomial.mem_support_iff]; intro hc; exact hm (by rw [hc, zero_mul])
    have hsi (i : Fin 4) : (Finsupp.single i 1).sum (fun k a => k.val * a) = i.val := by
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    constructor
    · refine Finset.sup_le fun m hm => ?_
      have h1 : (m + Finsupp.single i 1).sum (fun _ a => a) ≤ b :=
        (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) (hsupp m hm)).trans hb
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
      omega
    · refine Finset.sup_le fun m hm => ?_
      change m.sum (fun k a => k.val * a) ≤ j - i.val
      have h1 : (m + Finsupp.single i 1).sum (fun k a => k.val * a) ≤ j :=
        (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) (hsupp m hm)).trans hj
      rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _), hsi] at h1
      exact Nat.le_sub_of_add_le h1
  have hdeg_pf (Q : Row 4) {b j : ℕ} (hb : Q.totalDegree ≤ b) (hj : indexDegree Q ≤ j) :
      (K1_13_6.partialFlow Q).totalDegree ≤ b ∧ indexDegree (K1_13_6.partialFlow Q) ≤ j + 1 := by
    unfold K1_13_6.partialFlow
    have hcd_supp : (K1_13_6.coefficientDerivative Q).support ⊆ Q.support := fun m hm => by
      unfold K1_13_6.coefficientDerivative at hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      by_contra hnot
      apply hm; refine Finset.sum_eq_zero fun u hu => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (fun (h : u = m) => hnot (h ▸ hu))]
    have hcd_b : (K1_13_6.coefficientDerivative Q).totalDegree ≤ b :=
      (Finset.sup_mono hcd_supp).trans hb
    have hcd_j : indexDegree (K1_13_6.coefficientDerivative Q) ≤ j + 1 :=
      ((Finset.sup_mono hcd_supp).trans hj).trans (Nat.le_succ _)
    have hterm (i : Fin 3) :
        (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
          MvPolynomial.pderiv i.castSucc Q).totalDegree ≤ b ∧
        indexDegree (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
          MvPolynomial.pderiv i.castSucc Q) ≤ j + 1 := by
      have hp := hdeg_pderiv Q i.castSucc hb hj
      have hsupp : ∀ m ∈ (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
          MvPolynomial.pderiv i.castSucc Q).support,
          ∃ u ∈ (MvPolynomial.pderiv i.castSucc Q).support, m = Finsupp.single i.succ 1 + u := fun m hm => by
        rw [mul_assoc] at hm
        have hm1 : m ∈ (MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc Q).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢; intro h0; apply hm
          rw [MvPolynomial.coeff_C_mul, h0, mul_zero]
        obtain ⟨v, hv, u, hu, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1)
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hv; exact ⟨u, hu, by rw [hv]⟩
      constructor
      · refine Finset.sup_le fun m hm => ?_
        obtain ⟨u, hu, rfl⟩ := hsupp m hm
        have hu' : u.sum (fun _ a => a) ≤ b - 1 :=
          (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hu).trans hp.1
        have hu_pos : 1 ≤ b := by
          have hne : MvPolynomial.pderiv i.castSucc Q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨u, hu⟩
          have huQ : u + Finsupp.single i.castSucc 1 ∈ Q.support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
            rw [MvPolynomial.mem_support_iff]; intro hc; exact hu (by rw [hc, zero_mul])
          have hQb : (u + Finsupp.single i.castSucc 1).sum (fun _ a => a) ≤ b :=
            (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) huQ).trans hb
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hQb; omega
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]; omega
      · refine Finset.sup_le fun m hm => ?_
        obtain ⟨u, hu, rfl⟩ := hsupp m hm
        have hu' : u.sum (fun k a => k.val * a) ≤ j - i.val :=
          (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hu).trans hp.2
        have hsi4 (k : Fin 4) : (Finsupp.single k 1).sum (fun t a => t.val * a) = k.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Finset.sum_eq_single k]
          · simp
          · intro t _ htk; simp [Finsupp.single_eq_of_ne htk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hji : i.val ≤ j := by
          have huQ : u + Finsupp.single i.castSucc 1 ∈ Q.support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
            rw [MvPolynomial.mem_support_iff]; intro hc; exact hu (by rw [hc, zero_mul])
          have hQj : (u + Finsupp.single i.castSucc 1).sum (fun k a => k.val * a) ≤ j :=
            (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) huQ).trans hj
          rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _), hsi4] at hQj
          have : i.castSucc.val = i.val := rfl; omega
        change (Finsupp.single i.succ 1 + u).sum (fun k a => k.val * a) ≤ j + 1
        rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _), hsi4]
        have : i.succ.val = i.val + 1 := rfl
        exact (Nat.add_le_add_left hu' i.succ.val).trans (by omega)
    constructor
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hcd_b ?_)
      refine Finset.sup_le fun m hm => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hi).trans (hterm i).1
    · refine Finset.sup_le fun m hm => ?_
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) h1).trans hcd_j
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hi).trans (hterm i).2
  have hmul_bj (A B : Row 4) {ba ja bb jb : ℕ}
      (ha : A.totalDegree ≤ ba ∧ indexDegree A ≤ ja) (hb : B.totalDegree ≤ bb ∧ indexDegree B ≤ jb) :
      (A * B).totalDegree ≤ ba + bb ∧ indexDegree (A * B) ≤ ja + jb := by
    constructor
    · exact (MvPolynomial.totalDegree_mul A B).trans (Nat.add_le_add ha.1 hb.1)
    · refine Finset.sup_le fun m hm => ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
      exact Nat.add_le_add
        ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hu).trans ha.2)
        ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hv).trans hb.2)
  have hsep_f := hdeg_pderiv f 3 hf_b hf_j
  have hpf_P := hdeg_pf P hP_b hP_j
  have hpf_f := hdeg_pf f hf_b hf_j
  have hsep_P := hdeg_pderiv P 3 hP_b hP_j
  have ht1 := hmul_bj (separant f) (K1_13_6.partialFlow P) hsep_f hpf_P
  have ht2 := hmul_bj (K1_13_6.partialFlow f) (separant P) hpf_f hsep_P
  have ht2_b : (K1_13_6.partialFlow f * separant P).totalDegree ≤ bp + (bf - 1) := by
    by_cases h0 : separant P = 0
    · simp [h0]
    · obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr h0
      have huP : u + Finsupp.single (3 : Fin 4) 1 ∈ P.support := by
        unfold separant at hu
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
        rw [MvPolynomial.mem_support_iff]; intro hc; exact hu (by rw [hc, zero_mul])
      have hbp1 : 1 ≤ bp := by
        have h1 : (u + Finsupp.single (3 : Fin 4) 1).sum (fun _ a => a) ≤ bp :=
          (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) huP).trans hP_b
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1; omega
      exact ht2.1.trans (by omega)
  have ht2_j : indexDegree (K1_13_6.partialFlow f * separant P) ≤ jp + (jf - 2) := by
    by_cases h0 : separant P = 0
    · simp [h0, indexDegree]
    · obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr h0
      have huP : u + Finsupp.single (3 : Fin 4) 1 ∈ P.support := by
        unfold separant at hu
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
        rw [MvPolynomial.mem_support_iff]; intro hc; exact hu (by rw [hc, zero_mul])
      have hjp3 : 3 ≤ jp := by
        have h1 : (u + Finsupp.single (3 : Fin 4) 1).sum (fun k a => k.val * a) ≤ jp :=
          (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) huP).trans hP_j
        have hsi3 : (Finsupp.single (3 : Fin 4) 1).sum (fun k a => k.val * a) = 3 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Finset.sum_eq_single (3 : Fin 4)]
          · simp
          · intro t _ ht3; simp [Finsupp.single_eq_of_ne ht3]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _), hsi3] at h1
        omega
      exact ht2.2.trans (by have : (3 : Fin 4).val = 3 := rfl; omega)
  unfold K1_13_6.flowNumerator
  constructor
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (ht1.1.trans (by omega)) ht2_b)
  · refine Finset.sup_le fun m hm => ?_
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) h1).trans ht1.2).trans
        (by have : (3 : Fin 4).val = 3 := rfl; omega)
    · rw [MvPolynomial.support_neg] at h2
      exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) h2).trans ht2_j

theorem tangentCut_bj_le {f Q : Row 4} {bf jf bq jq : ℕ}
    (hf_b : f.totalDegree ≤ bf) (hf_j : indexDegree f ≤ jf)
    (hQ_b : Q.totalDegree ≤ bq) (hQ_j : indexDegree Q ≤ jq)
    (hbf : 1 ≤ bf) (hjf : 3 ≤ jf) (v : ℕ) :
    (K1_13_6_1.tangentCut f Q v).totalDegree ≤ bq + v * (bf - 1) ∧
    indexDegree (K1_13_6_1.tangentCut f Q v) ≤ jq + v * (jf - 2) := by
  induction v with
  | zero => simpa [K1_13_6_1.tangentCut] using ⟨hQ_b, hQ_j⟩
  | succ k ih =>
    unfold K1_13_6_1.tangentCut at ih ⊢
    rw [Function.iterate_succ_apply']
    have h := flowNumerator_bj_le hf_b hf_j ih.1 ih.2 hbf hjf
    exact ⟨h.1.trans (by rw [Nat.succ_mul]; omega), h.2.trans (by rw [Nat.succ_mul]; omega)⟩

/-- Product-rule equivalence: if `g = G * H` with `G ∈ ZP`, `H ∉ ZP`, then `Invariant g ZP ↔ Invariant G ZP`. -/
theorem invariant_iff_of_mul_not_mem {g G H : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (heq : g = G * H) (hG : toGeneric G ∈ ZP) (hH : toGeneric H ∉ ZP) :
    Invariant g ZP ↔ Invariant G ZP := by
  haveI : ZP.IsPrime := hZ
  have hrel (P : Row 4) :
      toGeneric (K1_13_6.flowNumerator g P) - toGeneric H * toGeneric (K1_13_6.flowNumerator G P) ∈ ZP := by
    have hpf_mul : K1_13_6.partialFlow (G * H) = K1_13_6.partialFlow G * H + G * K1_13_6.partialFlow H := by
      unfold K1_13_6.partialFlow
      have hcd (A : Row 4) : K1_13_6.coefficientDerivative A = Koala6978.Jet4.AlgGeo.coeffDerivRow A := by
        apply MvPolynomial.ext; intro m
        rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow]; unfold K1_13_6.coefficientDerivative
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ A.support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; rw [MvPolynomial.coeff_monomial, if_neg hbm]
          · intro h; exact (h hm).elim
        · rw [Finset.sum_eq_zero fun b hb => by
              rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = m) => hm (h ▸ hb))],
            MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]
      rw [hcd, hcd, hcd, Koala6978.Jet4.AlgGeo.coeffDerivRow_mul]
      have hsum : (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc (G * H)) =
          (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc G) * H +
          G * (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc H) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.pderiv_mul]; ring
      rw [hsum]; ring
    have hsep_mul : separant (G * H) = separant G * H + G * separant H := MvPolynomial.pderiv_mul
    have hdiff : K1_13_6.flowNumerator g P - H * K1_13_6.flowNumerator G P =
        G * (separant H * K1_13_6.partialFlow P - K1_13_6.partialFlow H * separant P) := by
      rw [heq]; unfold K1_13_6.flowNumerator; rw [hpf_mul, hsep_mul]; ring
    have hmap : toGeneric (K1_13_6.flowNumerator g P) - toGeneric H * toGeneric (K1_13_6.flowNumerator G P) =
        toGeneric (K1_13_6.flowNumerator g P - H * K1_13_6.flowNumerator G P) := by
      unfold toGeneric; rw [map_sub, map_mul]
    rw [hmap, hdiff]; unfold toGeneric; rw [map_mul]
    exact ZP.mul_mem_right _ hG
  constructor
  · intro hg P hP
    have h1 := hg P hP
    have h2 : toGeneric H * toGeneric (K1_13_6.flowNumerator G P) ∈ ZP := by
      have hsub := ZP.sub_mem h1 (hrel P)
      simpa using hsub
    exact (hZ.mem_or_mem h2).resolve_left hH
  · intro hGinv P hP
    have h1 := ZP.mul_mem_left (toGeneric H) (hGinv P hP)
    have h2 := ZP.add_mem (hrel P) h1
    simpa using h2

/-- Product-rule equivalence for `membershipTest`: if `g = G * H` with `G ∈ ZP`, `H ∉ ZP`,
    `separant g ∉ ZP`, and `Invariant G ZP`, then `membershipTest g ∈ ZP ↔ membershipTest G ∈ ZP`. -/
theorem membershipTest_mem_iff_of_mul_not_mem {g G H : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (heq : g = G * H) (hG : toGeneric G ∈ ZP) (hH : toGeneric H ∉ ZP)
    (hsep_g : toGeneric (separant g) ∉ ZP) (hinvG : Invariant G ZP) :
    toGeneric (K1_13_6.membershipTest g) ∈ ZP ↔ toGeneric (K1_13_6.membershipTest G) ∈ ZP := by
  haveI : ZP.IsPrime := hZ
  have hsep_G : toGeneric (separant G) ∉ ZP := fun h => by
    apply hsep_g
    have hm : separant g = separant G * H + G * separant H := by rw [heq]; exact MvPolynomial.pderiv_mul
    rw [hm]; unfold toGeneric; rw [map_add, map_mul, map_mul]
    exact ZP.add_mem (ZP.mul_mem_right _ h) (ZP.mul_mem_right _ hG)
  have hinv_g : Invariant g ZP := (invariant_iff_of_mul_not_mem hZ heq hG hH).mpr hinvG
  let e := K1_13_6_3_2.rowAt ZP
  let y := K1_13_6_3_2.jetCoordinate e 0
  obtain ⟨D_G, hxG, hshG, hactG⟩ := K1_13_6_3_2_1.proof G ZP hZ hG hsep_G hinvG
  have hsG : e (separant G) ≠ 0 := fun hz => hsep_G ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp hz)
  have hsg : e (separant g) ≠ 0 := fun hz => hsep_g ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp hz)
  have hHne : e H ≠ 0 := fun hz => hH ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp hz)
  have hact_g : ∀ P : Row 4, e (separant g) * D_G (e P) = e (K1_13_6.flowNumerator g P) := fun P => by
    have h1 : e (K1_13_6.flowNumerator g P) = e H * e (K1_13_6.flowNumerator G P) := by
      have hpf : K1_13_6.flowNumerator g P - H * K1_13_6.flowNumerator G P =
          G * (separant H * K1_13_6.partialFlow P - K1_13_6.partialFlow H * separant P) := by
        rw [heq]; unfold K1_13_6.flowNumerator
        have hsep_mul : separant (G * H) = separant G * H + G * separant H := MvPolynomial.pderiv_mul
        have hpf_mul : K1_13_6.partialFlow (G * H) = K1_13_6.partialFlow G * H + G * K1_13_6.partialFlow H := by
          unfold K1_13_6.partialFlow
          have hcd (A : Row 4) : K1_13_6.coefficientDerivative A = Koala6978.Jet4.AlgGeo.coeffDerivRow A := by
            apply MvPolynomial.ext; intro m
            rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow]; unfold K1_13_6.coefficientDerivative
            rw [MvPolynomial.coeff_sum]
            by_cases hm : m ∈ A.support
            · rw [Finset.sum_eq_single m]
              · simp
              · intro b _ hbm; rw [MvPolynomial.coeff_monomial, if_neg hbm]
              · intro h; exact (h hm).elim
            · rw [Finset.sum_eq_zero fun b hb => by
                  rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = m) => hm (h ▸ hb))],
                MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]
          rw [hcd, hcd, hcd, Koala6978.Jet4.AlgGeo.coeffDerivRow_mul]
          have hsum : (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
                MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc (G * H)) =
              (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
                MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc G) * H +
              G * (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
                MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc H) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [MvPolynomial.pderiv_mul]; ring
          rw [hsum]; ring
        rw [hsep_mul, hpf_mul]; ring
      have hz : e (K1_13_6.flowNumerator g P - H * K1_13_6.flowNumerator G P) = 0 :=
        (K1_13_6_3_2.rowAt_eq_zero ZP _).mpr (by rw [hpf]; unfold toGeneric; rw [map_mul]; exact ZP.mul_mem_right _ hG)
      rw [map_sub, map_mul, sub_eq_zero] at hz; exact hz
    have h2 : e (separant g) = e H * e (separant G) := by
      have hm : separant g - H * separant G = G * separant H := by
        rw [heq]; unfold separant; rw [MvPolynomial.pderiv_mul]; ring
      have hz : e (separant g - H * separant G) = 0 :=
        (K1_13_6_3_2.rowAt_eq_zero ZP _).mpr (by rw [hm]; unfold toGeneric; rw [map_mul]; exact ZP.mul_mem_right _ hG)
      rw [map_sub, map_mul, sub_eq_zero] at hz; exact hz
    rw [h1, ← hactG P, h2, mul_assoc]
  rw [← K1_13_6_3_2.rowAt_eq_zero ZP, ← K1_13_6_3_2.rowAt_eq_zero ZP]
  change e (K1_13_6.jetNumerator g K1_13.taylorLength) = 0 ↔ e (K1_13_6.jetNumerator G K1_13.taylorLength) = 0
  rw [K1_13_6_3_2.jetNumerator_eq_iterate e g D_G hact_g,
    K1_13_6_3_2.jetNumerator_eq_iterate e G D_G hactG]
  simp only [mul_eq_zero, pow_ne_zero _ hsg, pow_ne_zero _ hsG, false_or]

/-! ## Section 2: `HasTwPair`, `integrate_no_g_tw_77`, & `continued_marks_bound_no_g_tw_77` -/

private def universalPolynomial5d : Polynomial K1_13_6_3.CoeffRing :=
  ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)

private def universalTrajectory5d (R : Row 4) : Polynomial K1_13_6_3.CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.hasseDeriv i.val universalPolynomial5d) R

private def coeffEval5d {F : Type*} [Field F] (k : Geom →+* F) (U : Polynomial F) :
    K1_13_6_3.CoeffRing →+* F :=
  MvPolynomial.eval₂Hom k (fun j => U.coeff j.val)

private theorem map_universalPolynomial5d {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) :
    universalPolynomial5d.map (coeffEval5d k U) = U := by
  rw [← Polynomial.coe_mapRingHom]
  simp only [universalPolynomial5d, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
    coeffEval5d, MvPolynomial.eval₂Hom_X']
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
  exact (U.as_sum_range' _ hd).symm

private theorem map_universalTrajectory5d {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4) :
    (universalTrajectory5d R).map (coeffEval5d k U) = K1_13_6_3.trajectory k R U := by
  rw [← Polynomial.coe_mapRingHom, universalTrajectory5d, MvPolynomial.hom_eval₂, K1_13_6_3.trajectory]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]; congr 1; ext a; simp [coeffEval5d]
  · funext i
    rw [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, map_universalPolynomial5d k hd]

private def evaluateFresh5d : Polynomial K1_13_6_3.CoeffRing →+* K1_13_6_3.FreshCoeffRing :=
  Polynomial.eval₂RingHom (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)

private theorem evaluateFresh5d_hasse (i : ℕ) :
    evaluateFresh5d (Polynomial.hasseDeriv i universalPolynomial5d) =
      K1_13_6_3.jetLinear K1_13_6_3.genericArgument i := by
  classical
  simp only [universalPolynomial5d, map_sum, K1_13_6_3.jetLinear]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.hasseDeriv_monomial]
  simp only [evaluateFresh5d, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_natCast, MvPolynomial.map_X, map_pow]
  ac_rfl

private theorem evaluateFresh5d_trajectory (R : Row 4) :
    evaluateFresh5d (universalTrajectory5d R) = K1_13_6_3.freshJetMap (toGeneric R) := by
  change (evaluateFresh5d.comp
      (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPolynomial5d))) R =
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
      K1_13_6_3.freshJetMap] using evaluateFresh5d_hasse i.val

private theorem fresh_mem_of_trajectory_zero_5d {F : Type*} [Field F] (k : Geom →+* F)
    {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4)
    (hR : K1_13_6_3.trajectory k R U = 0) :
    toGeneric R ∈ K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel k U) := by
  change K1_13_6_3.freshJetMap (toGeneric R) ∈ K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel k U)
  rw [← evaluateFresh5d_trajectory]
  let T := universalTrajectory5d R
  have hz : T.map (coeffEval5d k U) = 0 := (map_universalTrajectory5d k hd R).trans hR
  have hc (n : ℕ) : T.coeff n ∈ K1_13_6_3.coefficientKernel k U := by
    change coeffEval5d k U (T.coeff n) = 0
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun V : Polynomial F => V.coeff n) hz
  change evaluateFresh5d T ∈ _
  rw [congrArg evaluateFresh5d T.as_sum_range, map_sum]
  apply Ideal.sum_mem; intro n _
  rw [evaluateFresh5d, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

private theorem fresh_le_source_5d {P : K1_13_6_3.JetIdeal} [P.IsPrime]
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
      coeffEval5d (K1_13_6_3.componentConstants P) U := by
    ext a <;> simp [oldEval, oldCoeffs, coeffEval5d, K1_13_6_3.componentConstants]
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

/-- A height-2 prime `ZP` admits a `TrueWeightLE ≤ 2,000,000,000` minimal-prime pair `(q_a, q_b)`
    plus a `TrueWeightLE ≤ 2,000,000,000` regular element `H ∈ ZP` (`separant H ∉ ZP`).
    Allows `integrate_no_g_tw_77` and `continued_marks_bound_no_g_tw_77` with **ZERO `TrueWeightLE F`**! -/
def HasTwPair (ZP : Ideal GeoJets) : Prop :=
  ∃ q_a q_b H : Row 4,
    K1_13.TrueWeightLE q_a 2000000000 ∧ K1_13.TrueWeightLE q_b 2000000000 ∧
    K1_13.TrueWeightLE H 2000000000 ∧
    (intersectionIdeal q_a q_b).IsMinimalPrime ZP ∧
    toGeneric H ∈ ZP ∧ toGeneric (separant H) ∉ ZP

set_option maxRecDepth 200000 in
/-- **Zero-`TrueWeightLE F` Integration Theorem (`integrate_no_g_tw_77`):**
    Integrates `(F, P)` using `U := chartTaylor (componentRow P) F` (needs ZERO `TrueWeightLE F`!)
    and `HasTwPair ZP` (`q_a, q_b, H` with `TrueWeightLE ≤ 2,000,000,000`) to obtain `A` with
    `intersectionIdeal q_a q_b ≤ freshImage A ≤ P`, `FreshBirational A`, and `H` witnessing injectivity! -/
theorem integrate_no_g_tw_77 {F : Row 4} {ZP P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    (hZP : ZP ≤ P)
    {q_a q_b H : Row 4}
    (hqa_tw : K1_13.TrueWeightLE q_a 2000000000)
    (hqb_tw : K1_13.TrueWeightLE q_b 2000000000)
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
  let _ : P.IsPrime := hp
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
  have htraj_qa := htraj_of q_a hqa_tw hqaP
  have htraj_qb := htraj_of q_b hqb_tw hqbP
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
  have hfresh_le : K1_13_6_3.freshImage A ≤ P := fresh_le_source_5d hdeg hjet
  have hqab_le : intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A := by
    rw [intersectionIdeal, Ideal.span_le]
    rintro _ (hs | hs)
    · exact hs ▸ fresh_mem_of_trajectory_zero_5d _ hdeg _ htraj_qa
    · rcases hs with rfl; exact fresh_mem_of_trajectory_zero_5d _ hdeg _ htraj_qb
  have hHA : toGeneric H ∈ K1_13_6_3.freshImage A :=
    fresh_mem_of_trajectory_zero_5d _ hdeg _ htraj_H
  have hsepHA : toGeneric (separant H) ∉ K1_13_6_3.freshImage A :=
    fun hs => hsepH_P (hfresh_le hs)
  have hAprime : A.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
  have hbir : K1_13_6_3.FreshBirational A :=
    P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA
  have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA).trans hAdim_ext
  exact ⟨A, hAprime, hAe, hbir, hdim_eq, hqab_le, hfresh_le, hHA, hsepHA, hspec⟩

private theorem simple_saturation_5d (g : Row 4) (surface P : K1_13_6_3.JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : K1_13_6_3.SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo,
      ∃ s ∉ P.comap K1_13_6_3_1.sepToGeo,
        s * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl); infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (K1_13_6.membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

theorem simpleCut_invariant_5d {f Q : Row 4} {surface P : K1_13_6_3.JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : K1_13_6_3.SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_5d f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD K1_13.taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (K1_13_6.nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]; exact hcut.next
  change K1_13_6_3_1.rowToSep (K1_13_6.jetNumerator f (K1_13.taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD K1_13.taylorLength] at hnext
  change s * D e - (↑(2 * K1_13.taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P; rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]; change K1_13_6_3_1.rowToSep (K1_13_6.flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

private theorem surface_boundary_degree_5d : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := K1_13_6_3.geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp K1_13.embed).injective K1.p
  have hdeg : D.polynomial.natDegree < K1_13.taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : K1_13_6_3.genericArgument ≠ 0 := by
    have hinj : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [K1_13_6_3.genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      K1_13.taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight; simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight; simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4)) (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]; apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le; omega
  let u := D.coefficients; let v := D.jets (n := 4)
  have hcone : K1_13_6_3.extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin K1_13.taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by rw [K1_13_6_3_5_3.ratioField, hu]; exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]; exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (K1_13_6_3.extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp; omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = K1_13_6_3.freshImage R := by
    rw [K1_13_6_3.freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap K1_13_6_3.freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 K1_13_6_3.freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by exact_mod_cast hcmp
  rw [hs, ht] at hcmp'; simpa only [mul_assoc] using hcmp'

theorem surface_degree_bound_5d (A : K1_13_6_3.CoeffIdeal) (hA : A.IsPrime)
    (hAe : (K1_13_6_3.extendIdeal A).IsPrime) (hdim : K1_13_6_3.dimension A = 2)
    (hbir : K1_13_6_3.FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (K1_13_6_3.freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof; have h3 := surface_boundary_degree_5d; have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := K1_13_6_3.extendIdeal A; let C := K1_13_6_3.freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal K1_13_6_3.FreshCoeffRing) : K1_13_6_3.JetIdeal := P.comap K1_13_6_3.freshJetMap
  let weight (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree K1_13_6_3.freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : K1_13_6_3.dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (K1_13_6_3.extendIdeal A); simp only [affineDegree, hpoly]
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hdimB hbir
  have hC : C.IsPrime := by let _ : B.IsPrime := hAe; exact Ideal.IsPrime.comap K1_13_6_3.freshJetMap
  have hheight (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) :
      K1_13_6_3.dimension (image P) = 2 ∧ 2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : K1_13_6_3.JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbir Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc 2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P hP => ?_; push_cast
      calc 2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
          133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 * (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc _ = ∑ P ∈ S.filter (fun P => image P = Q), 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
            Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) * affineDegree Q := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity)) (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring

/-- Global dim-2 continued marks over a fixed finite family `BadPairs` of coprime `Row 4` pairs
    (e.g. irreducible factors `G ∣ Q_PR113` paired with `Q_G'` and `separant G`). -/
def GlobalDim2Cont (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K)
    (BadPairs : Finset (Row 4 × Row 4)) : Finset K1.K := by
  classical
  exact Γ.filter fun γ =>
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension A = 2 ∧
      (∃ pq ∈ BadPairs, (intersectionIdeal pq.1 pq.2).IsMinimalPrime (K1_13_6_3.freshImage A)) ∧
      (∃ H : Row 4, toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A) ∧
      γ ∈ K1_13_6_3.marksOn Γ s A

/-- Global one-time bound on `GlobalDim2Cont Γ s BadPairs` (`≤ 2 * 133671 * ∑ b(pq.1) * b(pq.2)`). -/
theorem globalDim2Cont_card_le {w Γ s} (hm : Messages6977 w Γ s)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, Irreducible pq.1 ∧ 0 < (shape pq.1).t ∧ ¬ pq.1 ∣ pq.2) :
    (GlobalDim2Cont Γ s BadPairs).card ≤
      2 * (133671 * ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b) := by
  classical
  let Γ2 := GlobalDim2Cont Γ s BadPairs
  have hΓ2_sub : Γ2 ⊆ Γ := Finset.filter_subset _ _
  have hm2 : Messages6977 w Γ2 s := hm.mono hΓ2_sub
  have hm78 : Messages6978 w Γ2 s := hm2.to6978
  have hdegΓ : ∀ γ ∈ Γ2, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hm2.degree γ hγ).trans_lt (by decide : Koala6978.Jet4.Descent.bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γ2 : Set K1.K) :=
    P0_9_6_3.markPoint_inj hm2.distinct hdegΓ
  have hpick (γ : Γ2) :
      ∃ (A : K1_13_6_3.CoeffIdeal) (H : Row 4),
        A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        K1_13_6_3.dimension A = 2 ∧
        (∃ pq ∈ BadPairs, (intersectionIdeal pq.1 pq.2).IsMinimalPrime (K1_13_6_3.freshImage A)) ∧
        toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γ2 s A := by
    obtain ⟨A, hAp, hAe, hAbir, hd2, hpq, ⟨H, hHA, hsepHA⟩, hγA⟩ := (Finset.mem_filter.mp γ.property).2
    have hγA2 : γ.val ∈ K1_13_6_3.marksOn Γ2 s A :=
      K1_13_6_3.mem_marksOn.mpr ⟨γ.property, (K1_13_6_3.mem_marksOn.mp hγA).2⟩
    exact ⟨A, H, hAp, hAe, hAbir, hd2, hpq, hHA, hsepHA, hγA2⟩
  choose fA fH hAp hAe hAbir hd2 hpq hHA hsepHA hγA using hpick
  let U₂ := Γ2.attach.image fA
  have hUinfo (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U₂) :
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension A = 2 ∧ (K1_13_6_3.marksOn Γ2 s A).Nonempty ∧
      (∃ pq ∈ BadPairs, (intersectionIdeal pq.1 pq.2).IsMinimalPrime (K1_13_6_3.freshImage A)) ∧
      (∃ H : Row 4, toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hd2 γ, ⟨γ.val, hγA γ⟩, hpq γ, ⟨fH γ, hHA γ, hsepHA γ⟩⟩
  have hinjU : Set.InjOn K1_13_6_3.freshImage (U₂ : Set K1_13_6_3.CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA; have hBi := hUinfo B hB
    obtain ⟨H, hHA', hsepHA'⟩ := hAi.2.2.2.2.2.2
    exact P0_9_6_3.freshImage_injective H
      ⟨hAi.1, 0, hHA', hsepHA'⟩ ⟨hBi.1, 0, heq ▸ hHA', heq ▸ hsepHA'⟩ heq
  let C₂ := K1_13_6_3.piecesOf U₂ (K1_13_6_3.marksOn Γ2 s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hsurfs : C₂.surfaces s := fun i => by
    let A := U₂.equivFin.symm i
    have hAi := hUinfo A.val A.property
    exact K1_13_6_3.surfaceSections_of_prime hAi.1 hAi.2.2.2.1
      (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
      (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
      (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
  have hpos : ∀ i, 0 < C₂.degree i := fun i => by
    let A := U₂.equivFin.symm i
    have hAi := hUinfo A.val A.property
    exact K1_13_6_3.degreeAllowance_pos hAi.1 hAi.2.2.2.2.1
  let allSurfs := BadPairs.biUnion fun pq => (intersectionIdeal pq.1 pq.2).minimalPrimesFinset
  have himg_sub : U₂.image K1_13_6_3.freshImage ⊆ allSurfs := by
    intro T hT; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨pq, hpqM, hmin⟩ := (hUinfo A hA).2.2.2.2.2.1
    exact Finset.mem_biUnion.mpr ⟨pq, hpqM, Ideal.mem_minimalPrimesFinset.mpr hmin⟩
  have hbiUnion_le : ∀ S : Finset (Row 4 × Row 4),
      ∑ P ∈ S.biUnion (fun pq => (intersectionIdeal pq.1 pq.2).minimalPrimesFinset), affineDegree P ≤
      ∑ pq ∈ S, ∑ P ∈ (intersectionIdeal pq.1 pq.2).minimalPrimesFinset, affineDegree P := by
    intro S; refine Finset.induction_on S (by simp) fun pq s hpqS ih => ?_
    rw [Finset.biUnion_insert, Finset.sum_insert hpqS]
    have hsu := Finset.sum_union_inter (s₁ := (intersectionIdeal pq.1 pq.2).minimalPrimesFinset)
      (s₂ := s.biUnion fun pq' => (intersectionIdeal pq'.1 pq'.2).minimalPrimesFinset) (f := affineDegree)
    have hnn : 0 ≤ ∑ P ∈ (intersectionIdeal pq.1 pq.2).minimalPrimesFinset ∩
        s.biUnion (fun pq' => (intersectionIdeal pq'.1 pq'.2).minimalPrimesFinset), affineDegree P :=
      Finset.sum_nonneg fun _ _ => affineDegree_nonneg _
    linarith
  have hpair_le (pq : Row 4 × Row 4) (hpqM : pq ∈ BadPairs) :
      ∑ P ∈ (intersectionIdeal pq.1 pq.2).minimalPrimesFinset, affineDegree P ≤
        (((shape pq.1).b * (shape pq.2).b : ℕ) : ℚ) := by
    obtain ⟨h1, h2, h3⟩ := hBad pq hpqM
    obtain ⟨hloc, hwt_sum⟩ := cutCycle_bounds_77 h1 h2 h3
    refine (Finset.sum_le_sum fun P hP => ?_).trans hwt_sum
    have hz := Ideal.mem_minimalPrimesFinset.mp hP
    have hne : cycleLength (intersectionIdeal pq.1 pq.2) P hz.isPrime ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc P hz).2.2
    have h1w : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal pq.1 pq.2) P := by
      have hle := ENat.toNat_le_toNat (hloc P hz).2.1 hne
      simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime, ENat.toNat_one] using hle
    exact le_mul_of_one_le_left (affineDegree_nonneg _) (by exact_mod_cast h1w)
  have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 : ℚ) * ((∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b : ℕ) : ℚ) := by
    calc 2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left K1_13_6_3.piecesOf_le_degree (by positivity)
      _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
      _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (K1_13_6_3.freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A hA
          exact surface_degree_bound_5d A hAi.1 hAi.2.1 hAi.2.2.2.1 hAi.2.2.1
      _ = 133671 * ∑ A ∈ U₂, affineDegree (K1_13_6_3.freshImage A) := (Finset.mul_sum ..).symm
      _ = 133671 * ∑ P ∈ U₂.image K1_13_6_3.freshImage, affineDegree P := by rw [Finset.sum_image hinjU]
      _ ≤ 133671 * ∑ P ∈ allSurfs, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _) (by positivity)
      _ ≤ 133671 * ∑ pq ∈ BadPairs, ∑ P ∈ (intersectionIdeal pq.1 pq.2).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (hbiUnion_le BadPairs) (by positivity)
      _ ≤ 133671 * ∑ pq ∈ BadPairs, (((shape pq.1).b * (shape pq.2).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_le) (by positivity)
      _ = _ := by rw [Nat.cast_sum]
  have htotN : 2 * C₂.total ≤ 133671 * ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b := by exact_mod_cast htotQ
  have hcap := Koala6978.Jet4.Case2C.pieces_surface_capacity_78 C₂ hm78 hsurfs hpos
  have hcov : Γ2 ⊆ C₂.union := fun γ hγ => by
    let γ' : Γ2 := ⟨γ, hγ⟩
    have hAmem : fA γ' ∈ U₂ := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨U₂.equivFin ⟨fA γ', hAmem⟩, Finset.mem_univ _, by
      simpa [C₂, K1_13_6_3.piecesOf] using hγA γ'⟩
  calc Γ2.card ≤ C₂.union.card := Finset.card_le_card hcov
    _ ≤ 4 * C₂.total := hcap
    _ = 2 * (2 * C₂.total) := by ring
    _ ≤ 2 * (133671 * ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b) := Nat.mul_le_mul_left 2 htotN

/-- **Zero-`TrueWeightLE F` Continued-Marks Bound (`continued_marks_bound_no_g_tw_77`):**
    Bounds ALL continued marks `γ ∈ Γc \ GlobalDim2Cont Γ s BadPairs` on `(F, Q1)`
    WITHOUT needing `TrueWeightLE F` or `TrueWeightLE Q1`! -/
theorem continued_marks_bound_no_g_tw_77 {w Γ s} (hm : Messages6977 w Γ s)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, Irreducible pq.1 ∧ 0 < (shape pq.1).t ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t)
    {bF bQ1 l1 : ℕ} (hFb : (shape F).b ≤ bF)
    (hQ1 : ¬ F ∣ Q1) (hQ1b : (shape Q1).b ≤ bQ1)
    (hprod : bF * bQ1 < K1.p) (hl1 : 1 ≤ l1)
    (Γc : Finset K1.K) (hΓc_sub : Γc ⊆ Γ)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
        Invariant F ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant F) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, (intersectionIdeal pq.1 pq.2).IsMinimalPrime ZP) ∧
        (∃ H : Row 4, K1_13.TrueWeightLE H 2000000000 ∧ toGeneric H ∈ ZP ∧ atJet (separant H) (extend (s γ)) ≠ 0) ∧
        (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C ∧
            Invariant F C ∧ C ≤ markIdeal (extend (s γ)))) :
    l1 * Γc.card ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := by
  classical
  have hmc : Messages6977 w Γc s := hm.mono hΓc_sub
  have hmc78 : Messages6978 w Γc s := hmc.to6978
  obtain ⟨hloc, hwt_sum⟩ := cutCycle_bounds_77 hF hFt hQ1
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : Koala6978.Jet4.Descent.bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K1.K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hmemDeg : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤
      1 + 2 * K1_13.taylorLength * (bF - 1) :=
    (K1_13_6_3_6.totalDegree_toGeneric _).le.trans (P0_9_6_3.jetNumerator_degree hFb K1_13.taylorLength)
  have hclassify (γ : Γc) :
      ∃ (A : K1_13_6_3.CoeffIdeal) (H : Row 4), A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧
        K1_13_6_3.FreshBirational A ∧ K1_13_6_3.dimension A = 1 ∧
        toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γc s A ∧
        ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
          (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
          toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
          (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime (K1_13_6_3.freshImage A) := by
    obtain ⟨ZP, hz, hl_ge, hinvZ, hZS, hsepS, ⟨pq, hpqM, hqab_min⟩, ⟨H, hH_tw, hHZ, hsepHS⟩, hcase⟩ :=
      hΓc γ.val γ.property
    obtain ⟨hqa_irr, hqa_t, hqa_ndvd, hqa_tw, hqb_tw⟩ := hBad pq hpqM
    have hP_ex : ∃ (P : K1_13_6_3.JetIdeal) (hp : P.IsPrime),
        ZP ≤ P ∧ P ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric (K1_13_6.membershipTest F) ∈ P ∧ Invariant F P ∧
        (P = ZP ∨ (toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
          (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime P)) := by
      rcases hcase with hmemZ | ⟨C, hprop, hCmin, hinvC, hCS⟩
      · exact ⟨ZP, hz.isPrime, le_rfl, hZS, hmemZ, hinvZ, Or.inl rfl⟩
      · exact ⟨C, hCmin.isPrime, le_sup_left.trans hCmin.le, hCS,
          hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hinvC, Or.inr ⟨hprop, hCmin⟩⟩
    obtain ⟨P, hp, hZP, hPS, hmemP, hinvP, hPcase⟩ := hP_ex
    have hFP : toGeneric F ∈ P := hZP (hz.le (Ideal.subset_span (Or.inl rfl)))
    have hqaP : toGeneric pq.1 ∈ P := hZP (hqab_min.le (Ideal.subset_span (Or.inl rfl)))
    have hqbP : toGeneric pq.2 ∈ P := hZP (hqab_min.le (Ideal.subset_span (Or.inr rfl)))
    have hHP : toGeneric H ∈ P := hZP hHZ
    have hsepP : toGeneric (separant F) ∉ P := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hPS h))
    have hsepH_P : toGeneric (separant H) ∉ P := fun h => hsepHS (K1_13_6_1.mem_markIdeal.mp (hPS h))
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hqab_le, hfresh_le, hHA, hsepHA, hAspec⟩ :=
      integrate_no_g_tw_77 hp hZP hqa_tw hqb_tw hH_tw hqaP hqbP hHP hsepH_P hFP hsepP hmemP hinvP
    have hγA : γ.val ∈ K1_13_6_3.marksOn Γc s A :=
      K1_13_6_3.mem_marksOn.mpr ⟨γ.property, hAspec (extend (s γ.val))
        (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property) hPS hsepS⟩
    have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
    have : (K1_13_6_3.freshImage A).IsPrime := hfp
    obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_le
    have hTdim : K1_13_6_3.dimension T = 2 := ((cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
    have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
      rw [← hAdim_eq, ← hTdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
    have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
    have hPdim : K1_13_6_3.dimension P = if P = ZP then 2 else 1 := by
      rcases hPcase with rfl | ⟨hprop, hCmin⟩
      · simp [hZdim]
      · have hne : P ≠ ZP := fun heq => hprop (heq ▸ hmemP)
        rw [ite_eq_right hne]
        let _ : ZP.IsPrime := hz.isPrime
        have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hCmin
        change K1_13_6_3.dimension P + 1 = K1_13_6_3.dimension ZP at hd; omega
    have hAdim_ge : K1_13_6_3.dimension P ≤ K1_13_6_3.dimension A := by
      rw [← hAdim_eq]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
    by_cases hdim2 : K1_13_6_3.dimension A = 2
    · exfalso
      have hTeq : T = K1_13_6_3.freshImage A := by
        by_contra hne
        have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
        omega
      apply hnot_g2 γ.val γ.property
      refine Finset.mem_filter.mpr ⟨hΓc_sub γ.property, A, hAp, hAe, hAbir, hdim2,
        ⟨pq, hpqM, hTeq ▸ hT⟩, ⟨H, hHA, hsepHA⟩,
        K1_13_6_3.mem_marksOn.mpr ⟨hΓc_sub γ.property, (K1_13_6_3.mem_marksOn.mp hγA).2⟩⟩
    · rcases hPcase with rfl | ⟨hprop, hCmin⟩
      · simp at hPdim; omega
      · have hne : P ≠ ZP := fun heq => hprop (heq ▸ hmemP)
        rw [ite_eq_right hne] at hPdim
        have hdim1 : K1_13_6_3.dimension A = 1 := by omega
        have hPeq : K1_13_6_3.freshImage A = P := by
          by_contra hne'
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hp (lt_of_le_of_ne hfresh_le hne')
          omega
        exact ⟨A, H, hAp, hAe, hAbir, hdim1, hHA, hsepHA, hγA, ZP, hz, hl_ge, hprop, hPeq.symm ▸ hCmin⟩
  choose fA fH hAp hAe hAbir hd1 hHA hsepHA hγA surfOf hSurfMin hSurfL hPropOf hMinOf using hclassify
  let U₁ := Γc.attach.image fA
  have hUinfo (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U₁) :
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension A = 1 ∧ (K1_13_6_3.marksOn Γc s A).Nonempty ∧
      (∃ H : Row 4, toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A) ∧
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
        toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
        (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime (K1_13_6_3.freshImage A) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hd1 γ, ⟨γ.val, hγA γ⟩, ⟨fH γ, hHA γ, hsepHA γ⟩,
      surfOf γ, hSurfMin γ, hSurfL γ, hPropOf γ, hMinOf γ⟩
  have hinjU : Set.InjOn K1_13_6_3.freshImage (U₁ : Set K1_13_6_3.CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA; have hBi := hUinfo B hB
    obtain ⟨H, hHA', hsepHA'⟩ := hAi.2.2.2.2.2.1
    exact P0_9_6_3.freshImage_injective H
      ⟨hAi.1, 0, hHA', hsepHA'⟩ ⟨hBi.1, 0, heq ▸ hHA', heq ▸ hsepHA'⟩ heq
  have hcw_ge (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP)
      (hl_ge : (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime) :
      l1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) ZP := by
    have hne : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
    have hle := ENat.toNat_le_toNat hl_ge hne
    simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime, ENat.toNat_natCast] using hle
  let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hcurves : C₁.curves s := fun i => by
    let A := U₁.equivFin.symm i
    have hAi := hUinfo A.val A.property
    exact K1_13_6_3.curveSections_of_prime hAi.1 hAi.2.2.2.1
      (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
      (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
      (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
  have hpos : ∀ i, 0 < C₁.degree i := fun i => by
    let A := U₁.equivFin.symm i; have hAi := hUinfo A.val A.property
    exact K1_13_6_3.degreeAllowance_pos hAi.1 hAi.2.2.2.2.1
  have hsurf_of (A : U₁) := (hUinfo A.val A.property).2.2.2.2.2.2
  choose sOf sMin sL sProp sCMin using hsurf_of
  let surfs := U₁.attach.image sOf
  let allCurves := surfs.biUnion fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset
  have himg_sub : U₁.image K1_13_6_3.freshImage ⊆ allCurves := fun P hP => by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.mem_biUnion.mpr ⟨sOf ⟨A, hA⟩, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩,
      Ideal.mem_minimalPrimesFinset.mpr (sCMin ⟨A, hA⟩)⟩
  have hsurfs_sub : surfs ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := fun S hS => by
    obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS; exact Ideal.mem_minimalPrimesFinset.mpr (sMin A')
  have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
      ∑ P ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
      ∑ S ∈ T, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P := by
    intro T; refine Finset.induction_on T (by simp) fun S s hS ih => ?_
    rw [Finset.biUnion_insert, Finset.sum_insert hS]
    have hsu := Finset.sum_union_inter (s₁ := (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset)
      (s₂ := s.biUnion fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset) (f := affineDegree)
    have hnn : 0 ≤ ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∩
        s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P :=
      Finset.sum_nonneg fun _ _ => affineDegree_nonneg _
    linarith
  have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) :=
    Finset.sum_congr rfl fun A hA => by
      have hAi := hUinfo A hA; exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 hAi.2.2.2.1 hAi.2.2.1
  have htotQ : (l1 : ℚ) * (C₁.total : ℚ) ≤
      ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
    calc (l1 : ℚ) * (C₁.total : ℚ) ≤ (l1 : ℚ) * ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) :=
          mul_le_mul_of_nonneg_left (hdeg_eq ▸ K1_13_6_3.piecesOf_le_degree) (by positivity)
      _ = (l1 : ℚ) * ∑ P ∈ U₁.image K1_13_6_3.freshImage, affineDegree P := by rw [Finset.sum_image hinjU]
      _ ≤ (l1 : ℚ) * ∑ P ∈ allCurves, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _) (by positivity)
      _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (hbiUnion_le surfs) (by positivity)
      _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (sMin A').isPrime
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (sProp A') hmemDeg
      _ = ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ∑ S ∈ surfs, (l1 : ℚ) * affineDegree S := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
          ∑ S ∈ surfs, (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw_ge _ (sMin A') (sL A')) (affineDegree_nonneg _)
      _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
          ∑ S ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
            (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsurfs_sub fun _ _ _ =>
            mul_nonneg (by positivity) (affineDegree_nonneg _)) (by positivity)
      _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
      _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
  have htotN : l1 * C₁.total ≤ (1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1) := by exact_mod_cast htotQ
  have hcap := Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C₁ hmc78 hcurves hpos
  have hcov : Γc ⊆ C₁.union := fun γ hγ => by
    let γ' : Γc := ⟨γ, hγ⟩
    have hAmem : fA γ' ∈ U₁ := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨U₁.equivFin ⟨fA γ', hAmem⟩, Finset.mem_univ _, by
      simpa [C₁, K1_13_6_3.piecesOf] using hγA γ'⟩
  calc l1 * Γc.card ≤ l1 * C₁.union.card := Nat.mul_le_mul_left l1 (Finset.card_le_card hcov)
    _ ≤ l1 * (2 * C₁.total) := Nat.mul_le_mul_left l1 hcap
    _ = 2 * (l1 * C₁.total) := by ring
    _ ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := Nat.mul_le_mul_left 2 htotN

/-! ## Section 3: Generalized 5D `enext` 4-Cut, Singular Curve Cut (`bvpPoly`), & Subcase 1b -/

theorem pow_support_cap6_5d {cap : BJHCap} {D : GeoJets5Alg}
    (hD : ∀ m ∈ D.support, Allowed3 cap m) (k : ℕ) (hk : k ≤ 6) :
    ∀ m ∈ (D ^ k).support, Allowed3 (bjhScale 6 cap) m := by
  have hmul : ∀ (n : ℕ), ∀ m ∈ (D ^ n).support, Allowed3 (bjhScale n cap) m := by
    intro n; induction n with
    | zero =>
      intro m hm; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm; simp [Allowed3, bjhScale]
    | succ n ih =>
      intro m hm; rw [pow_succ] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu' := ih u hu; have hv' := hD v hv
      simp only [Allowed3, bjhScale, Finsupp.add_apply] at hu' hv' ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  intro m hm
  have h1 := hmul k m hm
  exact allowed3_mono (by simp [bjhScale]; nlinarith) (by simp [bjhScale]; nlinarith)
    (by simp [bjhScale]; nlinarith) h1

private theorem point_degree6_5d {caps : Fin 5 → BJHCap}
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

theorem point_bound6_cut_5d {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField)) (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (D : GeoJets5Alg) (hD : ∀ m ∈ D.support, Allowed3 (caps 4) m)
    (hprop : D ∉ P) (hvan : ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hb := divisorBound6 (capFamily6 caps) h0 hcoords P ∅ 4 hP (by simp)
    (by simpa using hdim) D (fun k _ hk => pow_support_cap6_5d hD k hk) hprop
    U pointIdeal (fun _ => 1) K1_13_6_2_4.pointIdeal_injective.injOn
    (fun z hz => K1_13_6_2_4.point_component hP hdim (hU z hz) hprop (hvan z hz))
  simpa [point_degree6_5d] using hb

theorem point_bound6_one_5d {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    (hc4 : ∀ v : Fin 5, Allowed3 (caps 4) (Finsupp.single v 1))
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (z₀ : Fin 5 → GeoField) (hz₀ : P ≤ pointIdeal z₀) :
    (1 : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  have hlt : P < pointIdeal z₀ := by
    refine lt_of_le_of_ne hz₀ fun h => ?_
    rw [h, OfDim, pointIdeal] at hdim
    have e := (MvPolynomial.eval z₀).quotientKerEquivOfSurjective (K1_13_6_2_4.eval_surjective z₀)
    rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hdim
    exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hdim
  obtain ⟨v, hv⟩ := K1_13_6_2_4.exists_coordinate_cut hlt
  have hD_all : ∀ m ∈ (MvPolynomial.X v - MvPolynomial.C (z₀ v) : GeoJets5Alg).support, Allowed3 (caps 4) m := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1; subst h1; exact hc4 v
    · rw [MvPolynomial.support_neg] at h2
      have h2' := MvPolynomial.support_C_subset h2; rw [Finset.mem_singleton] at h2'; subst h2'; simp [Allowed3]
  have hb := point_bound6_cut_5d hcoords hP hdim {z₀} (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hz₀)
    (MvPolynomial.X v - MvPolynomial.C (z₀ v)) hD_all hv (fun z hz => by rw [Finset.mem_singleton.mp hz]; simp)
  simpa using hb

theorem mapDomain_castSucc_apply_5d (u : Fin 4 →₀ ℕ) (i : Fin 4) :
    u.mapDomain Fin.castSucc i.castSucc = u i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h.symm))
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mapDomain_castSucc_last_5d (u : Fin 4 →₀ ℕ) :
    u.mapDomain Fin.castSucc (4 : Fin 5) = 0 :=
  Finsupp.mapDomain_of_notMem_range u (4 : Fin 5) (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)

theorem support_rename_castSucc_subset_gen_5d {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 4) R) :
    (MvPolynomial.rename Fin.castSucc P).support ⊆ P.support.image (Finsupp.mapDomain Fin.castSucc) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  by_contra hnot
  apply hm
  rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
  intro heq; exact hnot (Finset.mem_image.mpr ⟨u, hu, heq⟩)

theorem support_rename_castSucc_subset_5d (P : GeoJets) :
    (oldEmbedding P).support ⊆ P.support.image (Finsupp.mapDomain Fin.castSucc) :=
  support_rename_castSucc_subset_gen_5d P

theorem hasseDeriv_support_sub_5d {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) {m : Fin n →₀ ℕ} (hm : m ∈ (hasseDeriv α P).support) :
    m + α ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv] at hm
  rw [MvPolynomial.mem_support_iff]; intro hc; exact hm (by rw [hc, mul_zero])

theorem cylinder_injective_5d {Z₁ Z₂ : Ideal GeoJets} (h : cylinder Z₁ = cylinder Z₂) : Z₁ = Z₂ := by
  have hc := congrArg (Ideal.comap oldEmbedding) h
  dsimp only [cylinder, oldEmbedding] at hc
  rwa [Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc, Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc] at hc

theorem oldEmbedding_hasseDeriv_5d (α : Fin 4 →₀ ℕ) (P : GeoJets) :
    oldEmbedding (hasseDeriv α P) = hasseDeriv (α.mapDomain Fin.castSucc) (oldEmbedding P) := by
  apply MvPolynomial.ext; intro m
  rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
  by_cases hm4 : m (4 : Fin 5) = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    have hmu : u.mapDomain Fin.castSucc = m := by
      ext i; fin_cases i
      · exact mapDomain_castSucc_apply_5d u 0
      · exact mapDomain_castSucc_apply_5d u 1
      · exact mapDomain_castSucc_apply_5d u 2
      · exact mapDomain_castSucc_apply_5d u 3
      · exact (mapDomain_castSucc_last_5d u).trans hm4.symm
    rw [← hmu, ← Finsupp.mapDomain_add]
    change (MvPolynomial.rename Fin.castSucc (hasseDeriv α P)).coeff (u.mapDomain Fin.castSucc) = _
    rw [MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4),
      Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    change _ = _ * (MvPolynomial.rename Fin.castSucc P).coeff ((u + α).mapDomain Fin.castSucc)
    rw [MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4)]
    congr 1; congr 1
    rw [Fin.prod_univ_five, Fin.prod_univ_four]
    have hlast : (u.mapDomain Fin.castSucc (4 : Fin 5) + α.mapDomain Fin.castSucc (4 : Fin 5)).choose
        (α.mapDomain Fin.castSucc (4 : Fin 5)) = 1 := by
      rw [mapDomain_castSucc_last_5d, mapDomain_castSucc_last_5d]; decide
    have h0 : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
    have h1 : (1 : Fin 5) = (1 : Fin 4).castSucc := rfl
    have h2 : (2 : Fin 5) = (2 : Fin 4).castSucc := rfl
    have h3 : (3 : Fin 5) = (3 : Fin 4).castSucc := rfl
    rw [h0, h1, h2, h3, mapDomain_castSucc_apply_5d, mapDomain_castSucc_apply_5d,
      mapDomain_castSucc_apply_5d, mapDomain_castSucc_apply_5d,
      mapDomain_castSucc_apply_5d, mapDomain_castSucc_apply_5d,
      mapDomain_castSucc_apply_5d, mapDomain_castSucc_apply_5d, hlast, Nat.mul_one]
  · have h1 : (oldEmbedding (hasseDeriv α P)).coeff m = 0 := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_5d _ (MvPolynomial.mem_support_iff.mpr hne))
      have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
      rw [mapDomain_castSucc_last_5d] at h4; exact hm4 h4.symm
    have h2 : (oldEmbedding P).coeff (m + α.mapDomain Fin.castSucc) = 0 := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_5d _ (MvPolynomial.mem_support_iff.mpr hne))
      have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
      simp [Finsupp.add_apply, mapDomain_castSucc_last_5d] at h4; exact hm4 h4.symm
    rw [h1, h2, mul_zero]

theorem atJet_eq_zero_of_orderAt_5d {n : ℕ} {P : Row n} {S : Polynomial Geom} {r : ℕ}
    (hord : OrderAt P S r) (hr : 0 < r) : atJet P S = 0 := by
  have hshift (Q : Row n) :
      MvPolynomial.eval (fun _ : Fin n => (0 : Polynomial Geom)) (K1_13.shiftJet Q S) = atJet Q S := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [K1_13.shiftJet, atJet]
    | add a b iha ihb =>
      simp only [K1_13.shiftJet, atJet] at iha ihb ⊢
      rw [MvPolynomial.eval₂_add, map_add, map_add, iha, ihb]
    | mul_X a i ih =>
      simp only [K1_13.shiftJet, atJet] at ih ⊢
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_add, MvPolynomial.eval_X,
        MvPolynomial.eval_C, zero_add, map_mul, MvPolynomial.eval_X, ih]
  have h0 : (0 : Fin n →₀ ℕ) ∉ (K1_13.shiftJet P S).support := fun hm => by
    have := hord 0 hm; simp at this; omega
  have hc0 : (K1_13.shiftJet P S).coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
  rw [← hc0]
  have hev : MvPolynomial.eval (fun _ : Fin n => (0 : Polynomial Geom)) (K1_13.shiftJet P S) =
      (K1_13.shiftJet P S).coeff 0 := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
    · simp
    · intro b _ hb0
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by by_contra! h; exact hb0 (Finsupp.ext h)
      have hprod : ∏ j : Fin n, (0 : Polynomial Geom) ^ b j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hprod, mul_zero]
    · intro h0'; rw [MvPolynomial.notMem_support_iff.mp h0', zero_mul]
  rw [← hev, hshift]

theorem evalAlg5_oldEmbedding_5d (P : GeoJets) (S : Polynomial Geom) :
    evalAlg5 S (oldEmbedding P) = MvPolynomial.eval (K1_13_6_2.actualPoint S) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalAlg5, oldEmbedding]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a i ih =>
    rw [map_mul, map_mul, map_mul, ih]; congr 1
    change MvPolynomial.eval (jetPoint5Alg S) (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) =
      MvPolynomial.eval (K1_13_6_2.actualPoint S) (MvPolynomial.X i)
    rw [MvPolynomial.rename_X, MvPolynomial.eval_X, MvPolynomial.eval_X]; rfl

theorem point_bound6_cut_mult_5d {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField)) (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (D : GeoJets5Alg) (hD : ∀ m ∈ D.support, Allowed3 (caps 4) m)
    (hprop : D ∉ P) {m : ℕ} (hm1 : 1 ≤ m)
    (hvan : ∀ z ∈ U, VanishesTo (pointIdeal z) D m) :
    (m : ℚ) * (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hb := divisorBound6 (capFamily6 caps) h0 hcoords P ∅ 4 hP (by simp)
    (by simpa using hdim) D (fun k _ hk => pow_support_cap6_5d hD k hk) hprop
    U pointIdeal (fun _ => m) K1_13_6_2_4.pointIdeal_injective.injOn (fun z hz => by
      have h0z : MvPolynomial.eval z D = 0 := by
        have hv0 := hvan z hz 0 (by simp; omega)
        rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at hv0
        exact hv0
      obtain ⟨hmin, _⟩ := K1_13_6_2_4.point_component hP hdim (hU z hz) hprop h0z
      have _ : P.IsPrime := hP
      have _ : (pointIdeal z).IsPrime := RingHom.ker_isPrime _
      exact ⟨hmin, principalCut_cycleLength_ge hprop hmin (mem_maximalIdeal_pow_of_vanishesTo (hvan z hz))⟩)
  simpa [point_degree6_5d, mul_comm] using hb

theorem vanishesTo_pointIdeal_of_orderAt_5d {Q : Row 4} {S : Polynomial K1.K} {r : ℕ}
    (hord : OrderAt Q (extend S) r) :
    VanishesTo (pointIdeal (jetPoint5Alg (extend S))) (oldEmbedding (toGeneric Q)) r := by
  intro β hβ
  by_cases hβ4 : β (4 : Fin 5) = 0
  · let β4 : JetExp := Finsupp.equivFunOnFinite.symm fun i : Fin 4 => β i.castSucc
    have hβeq : β4.mapDomain Fin.castSucc = β := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · change (β4.mapDomain Fin.castSucc) (4 : Fin 5) = β (4 : Fin 5)
        rw [mapDomain_castSucc_last_5d]; exact hβ4.symm
      · rw [mapDomain_castSucc_apply_5d]; rfl
    have hβ4lt : multiOrder β4 < r := by
      have hs : multiOrder (β4.mapDomain Fin.castSucc) = multiOrder β4 := by
        unfold multiOrder; exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hs, hβeq]; exact hβ
    have hcomm : hasseDeriv β (oldEmbedding (toGeneric Q)) = oldEmbedding (toGeneric (hasseDeriv β4 Q)) := by
      rw [← hβeq, ← oldEmbedding_hasseDeriv_5d]; congr 1; exact (hasseDeriv_map K1_13_6.genericCoeffs β4 Q).symm
    change evalAlg5 (extend S) (hasseDeriv β (oldEmbedding (toGeneric Q))) = 0
    rw [hcomm, evalAlg5_oldEmbedding_5d]
    exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (orderAt_hasseDeriv hord β4) (Nat.sub_pos_of_lt hβ4lt))
  · have hzero : hasseDeriv β (oldEmbedding (toGeneric Q)) = 0 := by
      ext m; rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_zero]
      have hc0 : (oldEmbedding (toGeneric Q)).coeff (m + β) = 0 := by
        by_contra hne
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_5d _ (MvPolynomial.mem_support_iff.mpr hne))
        have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
        simp [Finsupp.add_apply, mapDomain_castSucc_last_5d] at h4; omega
      simp [hc0]
    rw [hzero]; exact Ideal.zero_mem _

theorem vanishesTo_oldEmbedding_of_le_comap_5d {ZP : Ideal GeoJets} {C : Ideal GeoJets5Alg}
    (hle : ZP ≤ C.comap oldEmbedding) {P : GeoJets} {r : ℕ} (hvan : VanishesTo ZP P r) :
    VanishesTo C (oldEmbedding P) r := by
  intro β hβ
  by_cases hβ4 : β (4 : Fin 5) = 0
  · let β4 : JetExp := Finsupp.equivFunOnFinite.symm fun i : Fin 4 => β i.castSucc
    have hβeq : β4.mapDomain Fin.castSucc = β := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · change (β4.mapDomain Fin.castSucc) (4 : Fin 5) = β (4 : Fin 5)
        rw [mapDomain_castSucc_last_5d]; exact hβ4.symm
      · rw [mapDomain_castSucc_apply_5d]; rfl
    have hβ4lt : multiOrder β4 < r := by
      have hs : multiOrder (β4.mapDomain Fin.castSucc) = multiOrder β4 := by
        unfold multiOrder; exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hs, hβeq]; exact hβ
    rw [← hβeq, ← oldEmbedding_hasseDeriv_5d]
    exact hle (hvan β4 hβ4lt)
  · have hzero : hasseDeriv β (oldEmbedding P) = 0 := by
      ext m; rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_zero]
      have hc0 : (oldEmbedding P).coeff (m + β) = 0 := by
        by_contra hne
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_5d _ (MvPolynomial.mem_support_iff.mpr hne))
        have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
        simp [Finsupp.add_apply, mapDomain_castSucc_last_5d] at h4; omega
      simp [hc0]
    rw [hzero]; exact Ideal.zero_mem _

private theorem flowRow4To5_toAlg5_eq (f : Row 4) :
    toAlg5 (toGenericField5 (flowRow4To5 f)) =
      oldEmbedding (toGeneric (K1_13_6.partialFlow f)) +
      MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant f)) * MvPolynomial.X (4 : Fin 5) := by
  have hdecomp : flowRow4To5 f =
      liftRow4To5 (K1_13_6.partialFlow f) +
      MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
    unfold flowRow4To5 Koala6978.Jet4.AlgGeo.partialFlow5 K1_13_6.partialFlow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
    have hpderiv_lift : ∀ (i : Fin 4) (P : Row 4),
        MvPolynomial.pderiv i.castSucc (liftRow4To5 P) = liftRow4To5 (MvPolynomial.pderiv i P) := by
      intro i P; induction P using MvPolynomial.induction_on with
      | C c => simp [liftRow4To5]
      | add p q ihp ihq => simp only [liftRow4To5, map_add] at ihp ihq ⊢; rw [ihp, ihq]
      | mul_X p j ih =>
        simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
          MvPolynomial.pderiv_X, smul_eq_mul] at ih ⊢
        rw [ih]; by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective 4 h)
          simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
    have hcd : Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) =
        liftRow4To5 (K1_13_6.coefficientDerivative f) := by
      apply MvPolynomial.ext; intro m
      by_cases hm4 : m (4 : Fin 5) = 0
      · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
        have hmu : u.mapDomain Fin.castSucc = m := by
          ext i; fin_cases i
          · exact mapDomain_castSucc_apply_5d u 0
          · exact mapDomain_castSucc_apply_5d u 1
          · exact mapDomain_castSucc_apply_5d u 2
          · exact mapDomain_castSucc_apply_5d u 3
          · exact (mapDomain_castSucc_last_5d u).trans hm4.symm
        rw [← hmu, Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow]
        unfold liftRow4To5
        rw [MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4),
          MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4)]
        unfold K1_13_6.coefficientDerivative; rw [MvPolynomial.coeff_sum]
        by_cases hu : u ∈ f.support
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
          · intro h; exact (h hu).elim
        · rw [Finset.sum_eq_zero fun b hb => by
            rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = u) => hu (h ▸ hb))],
            MvPolynomial.notMem_support_iff.mp hu, Polynomial.derivative_zero]
      · have hzero (P : Row 4) : (liftRow4To5 P).coeff m = 0 := by
          by_contra hne
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp
            (support_rename_castSucc_subset_gen_5d P (MvPolynomial.mem_support_iff.mpr hne))
          have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
          rw [mapDomain_castSucc_last_5d] at h4; exact hm4 h4.symm
        rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow, hzero, hzero, Polynomial.derivative_zero]
    have h3 : MvPolynomial.C (((3 : Fin 4).val + 1 : ℕ) : Polynomial Geom) *
        MvPolynomial.pderiv (3 : Fin 4).castSucc (liftRow4To5 f) * MvPolynomial.X (3 : Fin 4).succ =
        MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
      rw [hpderiv_lift 3 f]; rfl
    have hsum3 : (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ) =
        ∑ i : Fin 3, liftRow4To5 (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc f) := by
      symm; refine Finset.sum_nbij Fin.castSucc
        (fun i _ => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective 3 h)
        (fun j hj => ⟨⟨j.val, by have := (Finset.mem_erase.mp hj).1; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      have hx : (Fin.castSucc i.succ : Fin 5) = (Fin.castSucc i).succ := Fin.ext rfl
      rw [hpderiv_lift i.castSucc f]
      simp only [liftRow4To5, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Polynomial.C_eq_natCast, Fin.val_castSucc, hx]; ring
    rw [hcd, h3, hsum3]
    simp only [liftRow4To5, map_add, map_sum]; ring
  rw [hdecomp, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5,
    Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5]
  simp only [toAlg5, toGenericField5, Koala6978.Jet4.polyToGeneric, MvPolynomial.map_C,
    MvPolynomial.map_X, Nat.cast_ofNat, map_ofNat]

theorem flowRow4To5_not_mem_cylinder_5d {f : Row 4} {ZP : Ideal GeoJets}
    (hsep : toGeneric (separant f) ∉ ZP) :
    toAlg5 (toGenericField5 (flowRow4To5 f)) ∉ cylinder ZP := by
  intro hmem
  let φ (c : GeoField) : GeoJets5Alg →+* GeoJets :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases (MvPolynomial.C c) MvPolynomial.X)
  have hφ_old (c : GeoField) (g : GeoJets) : φ c (oldEmbedding g) = g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ, oldEmbedding]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, ih]; congr 1
      change φ c (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.rename_X]; simp [φ]
  have hφ_mem (c : GeoField) {D : GeoJets5Alg} (hD : D ∈ cylinder ZP) : φ c D ∈ ZP := by
    have hle : (cylinder ZP).map (φ c) ≤ ZP := by
      rw [cylinder, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro g hg; change φ c (oldEmbedding g) ∈ ZP; rw [hφ_old]; exact hg
    exact hle (Ideal.mem_map_of_mem (φ c) hD)
  have hGeq := flowRow4To5_toAlg5_eq f
  have hsub : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) -
      φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) ∈ ZP := ZP.sub_mem (hφ_mem 1 hmem) (hφ_mem 0 hmem)
  have hsub_eq : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) -
      φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) = MvPolynomial.C (4 : GeoField) * toGeneric (separant f) := by
    rw [hGeq, map_add, map_mul, map_mul, map_add, map_mul, map_mul, hφ_old, hφ_old, hφ_old, hφ_old]
    have hφC (c a : GeoField) : φ c (MvPolynomial.C a) = MvPolynomial.C a := by simp [φ]
    have hφX4 (c : GeoField) : φ c (MvPolynomial.X (4 : Fin 5)) = MvPolynomial.C c := by
      change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.X (Fin.last 4)) = _
      rw [MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
    rw [hφC, hφC, hφX4, hφX4, map_one, map_zero]; ring
  rw [hsub_eq] at hsub
  have hmul : MvPolynomial.C (4 : GeoField)⁻¹ * (MvPolynomial.C (4 : GeoField) * toGeneric (separant f)) ∈ ZP :=
    ZP.mul_mem_left _ hsub
  rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ K1_13_6_2_4_5.four_ne_zero, map_one, one_mul] at hmul
  exact hsep hmul

theorem comap_graph_eq_5d {f : Row 4} {ZP S : Ideal GeoJets5Alg}
    {Z4 : Ideal GeoJets} (hZ4p : Z4.IsPrime) (hZ : ZP = cylinder Z4) (hZdim : OfDim ZP 3)
    (hsepZ : toGeneric (separant f) ∉ Z4)
    (hSmin : (sectionIdeal ZP (toAlg5 (toGenericField5 (flowRow4To5 f)))).IsMinimalPrime S)
    (hsepS : oldEmbedding (toGeneric (separant f)) ∉ S) :
    S.comap oldEmbedding = Z4 := by
  subst hZ
  have hZp : (cylinder Z4).IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ Z4 hZ4p
  have hSp : S.IsPrime := hSmin.isPrime
  have hZ4le : Z4 ≤ S.comap oldEmbedding := fun g hg =>
    hSmin.1.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem oldEmbedding hg))
  by_contra hne
  have hlt : Z4 < S.comap oldEmbedding := lt_of_le_of_ne hZ4le (Ne.symm hne)
  let P' := S.comap oldEmbedding
  have hP'p : P'.IsPrime := hSp.comap oldEmbedding
  have hcylP'p : (cylinder P').IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ P' hP'p
  have hcyl_le : cylinder P' ≤ S := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hcyl_lt : cylinder Z4 < cylinder P' := by
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
    have hc := congrArg (Ideal.comap oldEmbedding) heq
    dsimp only [cylinder, oldEmbedding] at hc
    rwa [Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc, Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc] at hc
  have hcyl_eq : cylinder P' = S := by
    by_contra hne'
    have hcyl_lt2 : cylinder P' < S := lt_of_le_of_ne hcyl_le hne'
    let mk := Ideal.Quotient.mk (cylinder Z4)
    have _ : (cylinder Z4).IsPrime := hZp; have _ : (cylinder P').IsPrime := hcylP'p; have _ : S.IsPrime := hSp
    let Sbar := S.map mk; let Pbar := (cylinder P').map mk
    have hSbar_p : Sbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hcyl_lt.le.trans hcyl_le)
    have hPbar_p : Pbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hcyl_lt.le)
    have hbot_lt_P : (⊥ : Ideal (GeoJets5Alg ⧸ cylinder Z4)) < Pbar :=
      bot_lt_iff_ne_bot.mpr fun hbot => hcyl_lt.ne (le_antisymm hcyl_lt.le fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.mp (by have hm : mk x ∈ Pbar := Ideal.mem_map_of_mem mk hx; rwa [hbot, Ideal.mem_bot] at hm))
    have hP_lt_S : Pbar < Sbar :=
      lt_of_le_of_ne (Ideal.map_mono hcyl_le) fun heq => hcyl_lt2.ne (le_antisymm hcyl_le fun x hx => by
        have hm : mk x ∈ Pbar := heq ▸ Ideal.mem_map_of_mem mk hx
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hm
        have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
        rw [show x = (x - y) + y by ring]; exact (cylinder P').add_mem (hcyl_lt.le hdiff) hy)
    have hSbar_min : (Ideal.span ({mk (toAlg5 (toGenericField5 (flowRow4To5 f)))} : Set _)).IsMinimalPrime Sbar := by
      refine ⟨⟨hSbar_p, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem mk
        (hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))⟩, ?_⟩
      intro Q hQ hQle
      have hcomap_ge : sectionIdeal (cylinder Z4) (toAlg5 (toGenericField5 (flowRow4To5 f))) ≤ Q.comap mk :=
        sup_le (fun x hx => by change mk x ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem)
          ((Ideal.span_singleton_le_iff_mem _).mpr (hQ.2 (Ideal.subset_span rfl)))
      have hcomap_le : Q.comap mk ≤ S := fun x hx => by
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp (hQle hx)
        have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
        rw [show x = (x - y) + y by ring]; exact S.add_mem (hcyl_lt.le.trans hcyl_le hdiff) hy
      have hS_le : S ≤ Q.comap mk := hSmin.2 ⟨hQ.1.comap mk, hcomap_ge⟩ hcomap_le
      intro z hz; obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hz
      exact hS_le hx
    have hht1 : Sbar.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Sbar hSbar_min
    have hht2 : (2 : ℕ∞) ≤ Sbar.height := by
      have _ : Sbar.IsPrime := hSbar_p; have _ : Pbar.IsPrime := hPbar_p
      rw [PrimeSpectrum.height_eq_orderHeight ⟨Sbar, hSbar_p⟩]
      let rs : LTSeries (PrimeSpectrum (GeoJets5Alg ⧸ cylinder Z4)) :=
        { length := 2
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Pbar, hPbar_p⟩, ⟨Sbar, hSbar_p⟩]
          step := fun i => by fin_cases i; exact hbot_lt_P; exact hP_lt_S }
      exact Order.length_le_height (p := rs) (x := ⟨Sbar, hSbar_p⟩) le_rfl
    exact not_lt_of_ge hht1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hht2)
  have hGmem : toAlg5 (toGenericField5 (flowRow4To5 f)) ∈ cylinder P' :=
    hcyl_eq.symm ▸ hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  exact flowRow4To5_not_mem_cylinder_5d (ZP := P') hsepS hGmem

theorem div_le_cdivNat_q {a d : ℕ} (hd : 0 < d) :
    (a : ℚ) / (d : ℚ) ≤ (cdivNat a d : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdq]
  have hnat : a ≤ cdivNat a d * d := by
    unfold cdivNat
    have h1 := Nat.div_add_mod (a + d - 1) d
    have h2 : (a + d - 1) % d < d := Nat.mod_lt _ hd
    have h3 : (a + d - 1) / d * d = d * ((a + d - 1) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

theorem pow_mem_minimalPrimes_iff_5d {R : Type*} [CommRing R] {S C : Ideal R} {D : R} {a : ℕ}
    (ha : 1 ≤ a) :
    (S ⊔ Ideal.span {D ^ a}).IsMinimalPrime C ↔ (S ⊔ Ideal.span {D}).IsMinimalPrime C := by
  have hle_iff (P : Ideal R) (hP : P.IsPrime) : S ⊔ Ideal.span {D ^ a} ≤ P ↔ S ⊔ Ideal.span {D} ≤ P := by
    simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem]
    constructor
    · rintro ⟨hS, hDa⟩; exact ⟨hS, hP.mem_of_pow_mem a hDa⟩
    · rintro ⟨hS, hD⟩; exact ⟨hS, Ideal.pow_mem_of_mem P hD a ha⟩
  constructor
  · intro ⟨⟨hCp, hCle⟩, hCmin⟩
    refine ⟨⟨hCp, (hle_iff C hCp).mp hCle⟩, fun P ⟨hPp, hPle⟩ hPC =>
      hCmin ⟨hPp, (hle_iff P hPp).mpr hPle⟩ hPC⟩
  · intro ⟨⟨hCp, hCle⟩, hCmin⟩
    refine ⟨⟨hCp, (hle_iff C hCp).mpr hCle⟩, fun P ⟨hPp, hPle⟩ hPC =>
      hCmin ⟨hPp, (hle_iff P hPp).mp hPle⟩ hPC⟩

theorem pow_support_scale_cap6_5d {c_in c_out : BJHCap} {D : GeoJets5Alg}
    (hD : ∀ m ∈ D.support, Allowed3 c_in m) {a : ℕ}
    (hscale : a * c_in.1 ≤ c_out.1 ∧ a * c_in.2.1 ≤ c_out.2.1 ∧ a * c_in.2.2 ≤ c_out.2.2)
    (k : ℕ) (hk : k ≤ 6) :
    ∀ m ∈ ((D ^ a) ^ k).support, Allowed3 (bjhScale 6 c_out) m := by
  have hmul : ∀ (n : ℕ), ∀ m ∈ (D ^ n).support, Allowed3 (bjhScale n c_in) m := by
    intro n; induction n with
    | zero =>
      intro m hm; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm; simp [Allowed3, bjhScale]
    | succ n ih =>
      intro m hm; rw [pow_succ] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu' := ih u hu; have hv' := hD v hv
      simp only [Allowed3, bjhScale, Finsupp.add_apply] at hu' hv' ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  intro m hm
  rw [← pow_mul] at hm
  have h1 := hmul (a * k) m hm
  have h1' : a * k * c_in.1 ≤ 6 * c_out.1 := by nlinarith [hscale.1]
  have h2' : a * k * c_in.2.1 ≤ 6 * c_out.2.1 := by nlinarith [hscale.2.1]
  have h3' : a * k * c_in.2.2 ≤ 6 * c_out.2.2 := by nlinarith [hscale.2.2]
  exact allowed3_mono (by simp [bjhScale]; exact h1') (by simp [bjhScale]; exact h2')
    (by simp [bjhScale]; exact h3') h1

theorem mem_maximalIdeal_pow_pow_5d {C : Ideal GeoJets5Alg} [C.IsPrime] {D : GeoJets5Alg} {r a : ℕ}
    (hvan : VanishesTo C D r) :
    algebraMap GeoJets5Alg (Localization.AtPrime C) (D ^ a) ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime C)) ^ (a * r) := by
  rw [map_pow, show a * r = r * a by ring, pow_mul]
  exact Ideal.pow_mem_pow (mem_maximalIdeal_pow_of_vanishesTo hvan) a

/-- `enextPoly g` is supported inside `bjhLiftedCap p 133669` (`133668 ≤ 133669`). -/
theorem enextPoly_allowed3_next {p : Shape} {g : Row 4}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p) :
    ∀ m ∈ (enextPoly g).support, Allowed3 (bjhLiftedCap p 133669) m := by
  intro m hm
  have h := enextPoly_allowed3 hp ht hG m hm
  have htl : K1_13.taylorLength - 4 = 133668 := by decide
  rw [htl] at h
  refine allowed3_mono ?_ ?_ ?_ h
  · unfold bjhLiftedCap; dsimp only
    exact max_le_max (by omega) (by omega)
  · unfold bjhLiftedCap; dsimp only; omega
  · unfold bjhLiftedCap; dsimp only
    exact min_le_min (min_le_min (by omega) (Nat.div_le_div_right (by omega)))
      (Nat.div_le_div_right (by omega))

/-- `bvpPoly M g k x a` (`M ≤ k + 5`, `k ≤ 133669`) is supported inside `bjhLiftedCap p 133669`. -/
theorem bvpPoly_allowed3_c4E {p : Shape} {g : Row 4}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hM : M ≤ k + 5) (hk : k ≤ 133669) (x a : K) :
    ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 (bjhLiftedCap p 133669) m := by
  intro m hm
  have h := bvpPoly_allowed3 hp ht hG hM x a m hm
  refine allowed3_mono ?_ ?_ ?_ h
  · unfold bjhLiftedCap; dsimp only
    exact max_le_max (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  · unfold bjhLiftedCap; dsimp only
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
  · unfold bjhLiftedCap; dsimp only
    exact min_le_min
      (min_le_min (Nat.add_le_add_left hk _) (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)))
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _))

/-- Every tangent cut `tangentCut g Q v` (`v ≤ 1000`, `b_Q ≤ 35000`, `j_Q ≤ 15000`) fits inside
    `bjhLiftedCap p_g 133669` (with `t = 0`)! -/
theorem tangentCut_allowed3_c4E {p_g : Shape} {g Q : Row 4}
    (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t) (hG : InBox (shape g) p_g)
    {bQ jQ v : ℕ} (hQb : (shape Q).b ≤ bQ) (hQj : (shape Q).j ≤ jQ)
    (hbQ : bQ ≤ 35000) (hjQ : jQ ≤ 15000) (hv : v ≤ 1000) :
    ∀ m ∈ (oldEmbedding (toGeneric (K1_13_6_1.tangentCut g Q v))).support,
      Allowed3 (bjhLiftedCap p_g 133669) m := by
  have hpj3 : 3 ≤ p_g.j := by have := hp_g.2; omega
  have hpb3 : 3 ≤ p_g.b := by have := hp_g.1; omega
  have htbj := tangentCut_bj_le (f := g) (Q := Q) (bf := p_g.b) (jf := p_g.j) (bq := bQ) (jq := jQ)
    hG.1 hG.2.1 hQb hQj (by omega) (by omega) v
  intro m hm
  rw [← Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5] at hm
  have hm' : m ∈ (liftRow4To5 (K1_13_6_1.tangentCut g Q v)).support :=
    MvPolynomial.support_map_subset _ _ (MvPolynomial.support_map_subset _ _ hm)
  have h5 := allowed3Row5_liftRow4To5
    (q := ⟨bQ + v * (p_g.b - 1), jQ + v * (p_g.j - 2), (shape (K1_13_6_1.tangentCut g Q v)).t⟩)
    ⟨htbj.1, htbj.2, le_rfl⟩ m hm'
  have hb_le : bQ + v * (p_g.b - 1) ≤ (bjhLiftedCap p_g 133669).1 := by
    have hsub : 2 ≤ p_g.b - 1 := by omega
    have h2 : bQ + v * (p_g.b - 1) ≤ 1 + 133669 * (p_g.b - 1) := by nlinarith
    exact h2.trans (le_max_left _ _)
  have hj_le : jQ + v * (p_g.j - 2) ≤ (bjhLiftedCap p_g 133669).2.1 := by
    have hsub : 1 ≤ p_g.j - 2 := by omega
    unfold bjhLiftedCap; dsimp only; nlinarith
  exact allowed3_mono hb_le hj_le (Nat.zero_le _) h5

private theorem der_iter_add {R : Type*} [CommRing R] (D : Derivation ℤ R R) :
    ∀ k (x y : R), (D^[k]) (x + y) = (D^[k]) x + (D^[k]) y := by
  intro k; induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]

private theorem der_iter_mem_of_stable {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {I : Ideal R} (hstab : ∀ x ∈ I, D x ∈ I) : ∀ k x, x ∈ I → (D^[k]) x ∈ I := by
  intro k; induction k with
  | zero => intro x hx; exact hx
  | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hstab _ (ih x hx)

private theorem der_iter_mul_mem {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {I : Ideal R} : ∀ (k : ℕ) (b x : R), (∀ i ≤ k, (D^[i]) x ∈ I) → (D^[k]) (b * x) ∈ I := by
  intro k; induction k with
  | zero => intro b x hx; exact I.mul_mem_left b (hx 0 le_rfl)
  | succ k ih =>
    intro b x hx
    rw [Function.iterate_succ_apply]
    change (D^[k]) (D (b * x)) ∈ I
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, der_iter_add]
    have h1 : (D^[k]) (b * D x) ∈ I :=
      ih b (D x) (fun i hi => by rw [← Function.iterate_succ_apply]; exact hx (i + 1) (by omega))
    have h2 : (D^[k]) (x * D b) ∈ I := by
      rw [mul_comm]; exact ih (D b) x (fun i hi => hx i (by omega))
    exact I.add_mem h1 h2

private theorem der_iter_pow_mem {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {q : Ideal R} {a : R} (ha : a ∈ q) :
    ∀ m k : ℕ, k < m → (D^[k]) (a ^ m) ∈ q := by
  intro m; induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    induction k generalizing m with
    | zero => rw [Function.iterate_zero_apply, pow_succ]; exact q.mul_mem_left _ ha
    | succ k ihk =>
      rw [Function.iterate_succ_apply]; change (D^[k]) (D (a ^ (m + 1))) ∈ q
      rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      have hcast : (((m + 1 : ℕ) : R) * (a ^ m * D a)) = ((((m + 1 : ℕ) : R) * D a) * a ^ m) := by ring
      rw [hcast]
      exact der_iter_mul_mem D k _ (a ^ m) (fun i hi => ih i (by omega))

private theorem der_iter_mul_sub_mem {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {q : Ideal R} : ∀ (k : ℕ) (b y : R),
      (∀ i < k, (D^[i]) y ∈ q) → (D^[k]) (b * y) - b * (D^[k]) y ∈ q := by
  intro k; induction k with
  | zero => intro b y _; simp
  | succ k ihk =>
    intro b y hy
    rw [Function.iterate_succ_apply]
    change (D^[k]) (D (b * y)) - b * (D^[k + 1]) y ∈ q
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, der_iter_add, Function.iterate_succ_apply]
    have h1 : (D^[k]) (b * D y) - b * (D^[k]) (D y) ∈ q :=
      ihk b (D y) (fun i hi => by rw [← Function.iterate_succ_apply]; exact hy (i + 1) (by omega))
    have h2 : (D^[k]) (y * D b) ∈ q := by
      rw [mul_comm]; exact der_iter_mul_mem D k (D b) y (fun i hi => hy i (by omega))
    have hsum := q.add_mem h1 h2
    convert hsum using 1; ring

private theorem der_iter_pow_self_sub_mem {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {q : Ideal R} {a : R} (ha : a ∈ q) :
    ∀ r : ℕ, (D^[r]) (a ^ r) - (r.factorial : R) * (D a) ^ r ∈ q := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    change (D^[r]) (D (a ^ (r + 1))) - (((r + 1).factorial : ℕ) : R) * (D a) ^ (r + 1) ∈ q
    rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have hsplit : (((r + 1 : ℕ) : R) * (a ^ r * D a)) = ((((r + 1 : ℕ) : R) * D a) * a ^ r) := by ring
    rw [hsplit]
    have h1 := der_iter_mul_sub_mem D r (((r + 1 : ℕ) : R) * D a) (a ^ r) (fun i hi => der_iter_pow_mem D ha r i hi)
    have h2 := q.mul_mem_left (((r + 1 : ℕ) : R) * D a) ih
    have h3 := q.add_mem h1 h2
    convert h3 using 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private theorem der_iter_mul_pow_self_sub_mem {R : Type*} [CommRing R] (D : Derivation ℤ R R)
    {q : Ideal R} {a : R} (ha : a ∈ q) (r : ℕ) (s : R) :
    (D^[r]) (s * a ^ r) - (r.factorial : R) * s * (D a) ^ r ∈ q := by
  have h1 := der_iter_mul_sub_mem D r s (a ^ r) (fun i hi => der_iter_pow_mem D ha r i hi)
  have h2 := q.mul_mem_left s (der_iter_pow_self_sub_mem D ha r)
  have h3 := q.add_mem h1 h2
  convert h3 using 1; ring

private theorem poly_lift_mod_graph {g : Row 4} {S : Ideal GeoJets5Alg}
    (hflow : toAlg5 (toGenericField5 (flowRow4To5 g)) ∈ S) (P : GeoJets5Alg) :
    ∃ (N : ℕ) (P' : GeoJets),
      (MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant g))) ^ N * P - oldEmbedding P' ∈ S := by
  let c4s : GeoJets5Alg := MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant g))
  have hX4 : c4s * MvPolynomial.X (Fin.last 4) - oldEmbedding (-toGeneric (K1_13_6.partialFlow g)) ∈ S := by
    have hfl := flowRow4To5_toAlg5_eq g
    rw [hfl] at hflow
    have h4eq : (4 : Fin 5) = Fin.last 4 := rfl
    rw [h4eq] at hflow
    have heq : c4s * MvPolynomial.X (Fin.last 4) - oldEmbedding (-toGeneric (K1_13_6.partialFlow g)) =
        oldEmbedding (toGeneric (K1_13_6.partialFlow g)) +
        MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant g)) * MvPolynomial.X (Fin.last 4) := by
      simp only [c4s, map_neg]; ring
    exact heq ▸ hflow
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, MvPolynomial.C a, ?_⟩
    simp [oldEmbedding]
  | add p q ihp ihq =>
    obtain ⟨Np, p', hp'⟩ := ihp
    obtain ⟨Nq, q', hq'⟩ := ihq
    let N := max Np Nq
    let fp : GeoJets := (MvPolynomial.C (4 : GeoField) * toGeneric (separant g)) ^ (N - Np) * p'
    let fq : GeoJets := (MvPolynomial.C (4 : GeoField) * toGeneric (separant g)) ^ (N - Nq) * q'
    refine ⟨N, fp + fq, ?_⟩
    have h1 : c4s ^ N * p - oldEmbedding fp ∈ S := by
      have h := S.mul_mem_left (c4s ^ (N - Np)) hp'
      have hexp : c4s ^ (N - Np) * c4s ^ Np = c4s ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      have hfp : oldEmbedding fp = c4s ^ (N - Np) * oldEmbedding p' := by
        simp [fp, c4s, oldEmbedding, map_mul, map_pow]
      rw [mul_sub, ← mul_assoc, hexp, ← hfp] at h; exact h
    have h2 : c4s ^ N * q - oldEmbedding fq ∈ S := by
      have h := S.mul_mem_left (c4s ^ (N - Nq)) hq'
      have hexp : c4s ^ (N - Nq) * c4s ^ Nq = c4s ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      have hfq : oldEmbedding fq = c4s ^ (N - Nq) * oldEmbedding q' := by
        simp [fq, c4s, oldEmbedding, map_mul, map_pow]
      rw [mul_sub, ← mul_assoc, hexp, ← hfq] at h; exact h
    have hsum := S.add_mem h1 h2
    rw [map_add]; convert hsum using 1; ring
  | mul_X p i ih =>
    obtain ⟨N, p', hp'⟩ := ih
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨N + 1, p' * (-toGeneric (K1_13_6.partialFlow g)), ?_⟩
      have h1 := S.mul_mem_right (c4s * MvPolynomial.X (Fin.last 4)) hp'
      have h2 := S.mul_mem_left (oldEmbedding p') hX4
      have hsum := S.add_mem h1 h2
      rw [map_mul]; convert hsum using 1; rw [pow_succ]; ring
    · refine ⟨N, p' * MvPolynomial.X j, ?_⟩
      have h1 := S.mul_mem_right (MvPolynomial.X j.castSucc) hp'
      rw [map_mul, show oldEmbedding (MvPolynomial.X j) = MvPolynomial.X j.castSucc from MvPolynomial.rename_X _ _]
      convert h1 using 1; ring

/-- **6-Line Leibniz Cycle-Length Lower Bound (`lengthAt_sectionIdeal_ge_of_tangentCuts_mem`):**
    If `ZP` is `g`-invariant (and descends from `SepJets`), `C4 ≥ ZP` is NOT `g`-invariant (`separant g ∉ C4`),
    and `tangentCut g Q v ∈ C4` for ALL `0 ≤ v ≤ K` (`K < K1.p`), then in `GeoJets5Alg` along the graph `S`,
    `LengthAt (sectionIdeal S (oldEmbedding (toGeneric Q))) C5 ≥ K + 1`! -/
theorem lengthAt_sectionIdeal_ge_of_tangentCuts_mem
    {ZP C4 : Ideal GeoJets} (hZp : ZP.IsPrime) (hC4p : C4.IsPrime)
    (hdesc : (ZP.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = ZP)
    {g Q : Row 4} (hinvZ : Invariant g ZP) (hnotInvC4 : ¬ Invariant g C4)
    {S C5 : Ideal GeoJets5Alg} (hSp : S.IsPrime) (hC5p : C5.IsPrime)
    (hS_le_C5 : S ≤ C5)
    (hS_comap : S.comap oldEmbedding = ZP) (hC5_comap : C5.comap oldEmbedding = C4)
    (hflowS : toAlg5 (toGenericField5 (flowRow4To5 g)) ∈ S)
    (hsepC5 : oldEmbedding (toGeneric (separant g)) ∉ C5)
    {K : ℕ} (hKp : K < K1.p)
    (hTmem : ∀ v ≤ K, toGeneric (K1_13_6_1.tangentCut g Q v) ∈ C4) :
    ((K + 1 : ℕ) : ℕ∞) ≤ LengthAt (sectionIdeal S (oldEmbedding (toGeneric Q))) C5 hC5p := by
  classical
  have : ZP.IsPrime := hZp; have : C4.IsPrime := hC4p
  have : S.IsPrime := hSp; have : C5.IsPrime := hC5p
  have hZP_le_C4 : ZP ≤ C4 := by
    rw [← hS_comap, ← hC5_comap]; exact Ideal.comap_mono hS_le_C5
  let T := ZP.comap K1_13_6_3_1.sepToGeo
  let q := C4.comap K1_13_6_3_1.sepToGeo
  have hTp : T.IsPrime := hZp.comap _
  have hqp : q.IsPrime := hC4p.comap _
  have hTq : T ≤ q := Ideal.comap_mono hZP_le_C4
  obtain ⟨D, hD, hstab⟩ := K1_13_6_3_1_2.proof g ZP hZp hinvZ
  have hexU : ∃ U : Row 4, toGeneric U ∈ C4 ∧ toGeneric (K1_13_6.flowNumerator g U) ∉ C4 := by
    by_contra! hall; exact hnotInvC4 hall
  obtain ⟨U, hUC4, hflowU_not⟩ := hexU
  let α : K1_13_6_3_1.SepJets := K1_13_6_3_1.rowToSep U
  have hαq : α ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ C4
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hDα_not : D α ∉ q := by
    rw [hD U]
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.flowNumerator g U)) ∉ C4
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hDiter_Q (v : ℕ) : (D^[v]) (K1_13_6_3_1.rowToSep Q) = K1_13_6_3_1.rowToSep (K1_13_6_1.tangentCut g Q v) := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [Function.iterate_succ_apply', ih, hD]
      unfold K1_13_6_1.tangentCut; rw [Function.iterate_succ_apply']
  have hDQ_mem (v : ℕ) (hv : v ≤ K) : (D^[v]) (K1_13_6_3_1.rowToSep Q) ∈ q := by
    rw [hDiter_Q v]
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6_1.tangentCut g Q v)) ∈ C4
    rw [K1_13_6_3_1.sepToGeo_rowToSep]; exact hTmem v hv
  -- Step 1: In `SepJets`, for every `0 ≤ r ≤ K`, `s * α^r ∉ T ⊔ Ideal.span {rowToSep Q, α^(r+1)}` for any `s ∉ q`!
  have hstep1 (r : ℕ) (hr : r ≤ K) {s : K1_13_6_3_1.SepJets} (hs : s ∉ q) :
      s * α ^ r ∉ T ⊔ Ideal.span {K1_13_6_3_1.rowToSep Q, α ^ (r + 1)} := by
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨t, htT, y, hy, hsum⟩
    rw [Ideal.mem_span_pair] at hy
    obtain ⟨b, c, rfl⟩ := hy
    have hDr_lhs := der_iter_mul_pow_self_sub_mem D hαq r s
    have hDr_t : (D^[r]) t ∈ q := hTq (der_iter_mem_of_stable D hstab r t htT)
    have hDr_bQ : (D^[r]) (b * K1_13_6_3_1.rowToSep Q) ∈ q :=
      der_iter_mul_mem D r b _ (fun i hi => hDQ_mem i (by omega))
    have hDr_cα : (D^[r]) (c * α ^ (r + 1)) ∈ q :=
      der_iter_mul_mem D r c _ (fun i hi => der_iter_pow_mem D hαq (r + 1) i (by omega))
    have hDr_rhs : (D^[r]) (s * α ^ r) ∈ q := by
      have h12 : (D^[r]) (s * α ^ r) =
          (D^[r]) t + ((D^[r]) (b * K1_13_6_3_1.rowToSep Q) + (D^[r]) (c * α ^ (r + 1))) := by
        rw [← hsum]
        exact (der_iter_add D r _ _).trans (congrArg _ (der_iter_add D r _ _))
      exact h12.symm ▸ q.add_mem hDr_t (q.add_mem hDr_bQ hDr_cα)
    have hfac_mem : (r.factorial : K1_13_6_3_1.SepJets) * s * (D α) ^ r ∈ q := by
      have heq : (D^[r]) (s * α ^ r) - ((D^[r]) (s * α ^ r) - (r.factorial : K1_13_6_3_1.SepJets) * s * (D α) ^ r) =
          (r.factorial : K1_13_6_3_1.SepJets) * s * (D α) ^ r := by ring
      exact heq ▸ q.sub_mem hDr_rhs hDr_lhs
    have hfac_not : (r.factorial : K1_13_6_3_1.SepJets) ∉ q := by
      intro hf
      have hne0 : (r.factorial : K1.K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (R := K1.K) (p := K1.p)]
        intro hdvd
        have hprime : Nat.Prime K1.p := Fact.out
        have hle := hprime.dvd_factorial.mp hdvd
        omega
      have hunit_K : IsUnit (r.factorial : K1.K) := isUnit_iff_ne_zero.mpr hne0
      have hunit_S : IsUnit (r.factorial : K1_13_6_3_1.SepJets) := by
        have h1 : IsUnit (K1_13_6_3_1.rowToSep (MvPolynomial.C (Polynomial.C (K1_13.embed (r.factorial : K1.K))))) :=
          ((hunit_K.map K1_13.embed).map Polynomial.C).map (K1_13_6_3_1.rowToSep.comp MvPolynomial.C)
        simpa [map_natCast] using h1
      exact hqp.ne_top (Ideal.eq_top_of_isUnit_mem q hf hunit_S)
    rcases hqp.mem_or_mem hfac_mem with h1 | h2
    · rcases hqp.mem_or_mem h1 with h1a | h1b
      · exact hfac_not h1a
      · exact hs h1b
    · exact hDα_not (hqp.mem_of_pow_mem r h2)
  -- Step 2: Pull back from `GeoJets5Alg_{C5}` → `GeoJets_{C4}` → `SepJets_q`!
  let A := Localization.AtPrime C5
  let r5 : GeoJets5Alg →+* A := algebraMap GeoJets5Alg A
  let α4 : GeoJets := K1_13_6_3_1.sepToGeo α
  let α5 : GeoJets5Alg := oldEmbedding α4
  let J5 : Ideal GeoJets5Alg := sectionIdeal S (oldEmbedding (toGeneric Q))
  let L (r : ℕ) : Ideal A := (J5 ⊔ Ideal.span {α5 ^ r}).map r5
  have hL_anti (r : ℕ) : L (r + 1) ≤ L r := by
    apply Ideal.map_mono
    refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [pow_succ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hstep2 (r : ℕ) (hr : r ≤ K) : r5 (α5 ^ r) ∉ L (r + 1) := by
    intro hmem
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff C5.primeCompl A] at hmem
    obtain ⟨w, hwC5, hwmem⟩ := hmem
    rcases Submodule.mem_sup.mp hwmem with ⟨y1, hy1, y2, hy2, hsum1⟩
    rcases Submodule.mem_sup.mp hy1 with ⟨s0, hs0, y0, hy0, hsum0⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hy0
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hy2
    obtain ⟨Nw, w', hw'⟩ := poly_lift_mod_graph hflowS w
    obtain ⟨Nu, u', hu'⟩ := poly_lift_mod_graph hflowS u
    obtain ⟨Nv, v', hv'⟩ := poly_lift_mod_graph hflowS v
    let N := max Nw (max Nu Nv)
    let c4s4 : GeoJets := MvPolynomial.C (4 : GeoField) * toGeneric (separant g)
    let c4s5 : GeoJets5Alg := MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant g))
    have hc4s_eq : oldEmbedding c4s4 = c4s5 := by simp [c4s4, c4s5, oldEmbedding]
    let w'' : GeoJets := c4s4 ^ (N - Nw) * w'
    let u'' : GeoJets := c4s4 ^ (N - Nu) * u'
    let v'' : GeoJets := c4s4 ^ (N - Nv) * v'
    have hlift_eq (P : GeoJets5Alg) (Np : ℕ) (P' : GeoJets) (hP : c4s5 ^ Np * P - oldEmbedding P' ∈ S) (hNp : Np ≤ N) :
        c4s5 ^ N * P - oldEmbedding (c4s4 ^ (N - Np) * P') ∈ S := by
      have h := S.mul_mem_left (c4s5 ^ (N - Np)) hP
      rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hNp] at h
      rw [map_mul, map_pow, hc4s_eq]; exact h
    have hw'' := hlift_eq w Nw w' hw' (le_max_left _ _)
    have hu'' := hlift_eq u Nu u' hu' ((le_max_left _ _).trans (le_max_right _ _))
    have hv'' := hlift_eq v Nv v' hv' ((le_max_right _ _).trans (le_max_right _ _))
    have hcomb_S : oldEmbedding (w'' * α4 ^ r - toGeneric Q * u'' - α4 ^ (r + 1) * v'') ∈ S := by
      have h0 : c4s5 ^ N * (w * α5 ^ r - (oldEmbedding (toGeneric Q) * u + α5 ^ (r + 1) * v)) ∈ S := by
        have hs_eq : w * α5 ^ r - (oldEmbedding (toGeneric Q) * u + α5 ^ (r + 1) * v) = s0 := by
          rw [← hsum1, ← hsum0]; ring
        rw [hs_eq]; exact S.mul_mem_left _ hs0
      have h1 := S.mul_mem_right (α5 ^ r) hw''
      have h2 := S.mul_mem_left (oldEmbedding (toGeneric Q)) hu''
      have h3 := S.mul_mem_left (α5 ^ (r + 1)) hv''
      have hdiff := S.add_mem (S.add_mem (S.sub_mem h0 h1) h2) h3
      have halg : oldEmbedding (w'' * α4 ^ r - toGeneric Q * u'' - α4 ^ (r + 1) * v'') =
          c4s5 ^ N * (w * α5 ^ r - (oldEmbedding (toGeneric Q) * u + α5 ^ (r + 1) * v)) -
          (c4s5 ^ N * w - oldEmbedding w'') * α5 ^ r +
          oldEmbedding (toGeneric Q) * (c4s5 ^ N * u - oldEmbedding u'') +
          α5 ^ (r + 1) * (c4s5 ^ N * v - oldEmbedding v'') := by
        simp only [α5, map_sub, map_mul, map_pow]; ring
      rw [halg]; exact hdiff
    have hcomb_ZP : w'' * α4 ^ r - toGeneric Q * u'' - α4 ^ (r + 1) * v'' ∈ ZP := hS_comap ▸ hcomb_S
    have hw''_not_C4 : w'' ∉ C4 := by
      intro hw4
      have h1 : oldEmbedding w'' ∈ C5 := by rw [← Ideal.mem_comap, hC5_comap]; exact hw4
      have h2 : c4s5 ^ N * w ∈ C5 := by
        convert C5.add_mem (hS_le_C5 hw'') h1 using 1; ring
      have hc4s5_not : c4s5 ∉ C5 := by
        intro hc4
        rcases hC5p.mem_or_mem hc4 with h4 | hs
        · have h4u : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets5Alg) :=
            (isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map MvPolynomial.C
          exact hC5p.ne_top (Ideal.eq_top_of_isUnit_mem C5 h4 h4u)
        · exact hsepC5 hs
      rcases hC5p.mem_or_mem h2 with hpow | hw5
      · exact hc4s5_not (hC5p.mem_of_pow_mem N hpow)
      · exact hwC5 hw5
    have hmem_geo : w'' * α4 ^ r ∈ ZP ⊔ Ideal.span {toGeneric Q, α4 ^ (r + 1)} := by
      have heq : w'' * α4 ^ r = (w'' * α4 ^ r - toGeneric Q * u'' - α4 ^ (r + 1) * v'') +
          (u'' * toGeneric Q + v'' * α4 ^ (r + 1)) := by ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hcomb_ZP)
        (Ideal.mem_sup_right (Ideal.mem_span_pair.mpr ⟨u'', v'', rfl⟩))
    -- Faithfully flat descent from `GeoJets_{C4}` to `SepJets_q`!
    let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
    have : C4.LiesOver q := ⟨rfl⟩
    let Aq := Localization.AtPrime q
    let BC4 := Localization.AtPrime C4
    let _ : Algebra Aq BC4 := Localization.AtPrime.algebraOfLiesOver q C4
    have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
    have : IsLocalHom (algebraMap Aq BC4) := by
      change IsLocalHom (Localization.localRingHom q C4 K1_13_6_3_1.sepToGeo rfl); infer_instance
    have : Module.FaithfullyFlat Aq BC4 := Module.FaithfullyFlat.of_flat_of_isLocalHom
    let Isep : Ideal K1_13_6_3_1.SepJets := T ⊔ Ideal.span {K1_13_6_3_1.rowToSep Q, α ^ (r + 1)}
    have hIsep_map : Isep.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
        ZP ⊔ Ideal.span {toGeneric Q, α4 ^ (r + 1)} := by
      rw [Ideal.map_sup]
      change T.map K1_13_6_3_1.sepToGeo ⊔ Ideal.map K1_13_6_3_1.sepToGeo (Ideal.span {K1_13_6_3_1.rowToSep Q, α ^ (r + 1)}) = _
      rw [hdesc, Ideal.map_span, Set.image_pair, K1_13_6_3_1.sepToGeo_rowToSep, map_pow]
    have hα_BC4 : algebraMap Aq BC4 (algebraMap K1_13_6_3_1.SepJets Aq (α ^ r)) ∈
        (Isep.map (algebraMap K1_13_6_3_1.SepJets Aq)).map (algebraMap Aq BC4) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets Aq BC4,
        IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets BC4, ← Ideal.map_map, hIsep_map,
        ← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets Aq BC4,
        IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets BC4,
        IsLocalization.algebraMap_mem_map_algebraMap_iff C4.primeCompl BC4]
      refine ⟨w'', hw''_not_C4, ?_⟩
      change w'' * K1_13_6_3_1.sepToGeo (α ^ r) ∈ _
      rw [map_pow]; exact hmem_geo
    have hα_Aq : algebraMap K1_13_6_3_1.SepJets Aq (α ^ r) ∈ Isep.map (algebraMap K1_13_6_3_1.SepJets Aq) := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := BC4) (Isep.map (algebraMap K1_13_6_3_1.SepJets Aq))]
      exact hα_BC4
    obtain ⟨s, hs, hsmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl Aq Isep (α ^ r)).mp hα_Aq
    exact hstep1 r hr hs hsmem
  -- Step 3: Induction on `m ≤ K + 1` using `Submodule.factor` + `Module.length_eq_add_of_exact`!
  have hlen_m : ∀ m ≤ K + 1, (m : ℕ∞) ≤ Module.length A (A ⧸ L m) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hle : L (m + 1) ≤ L m := hL_anti m
      let f := Submodule.factor hle
      have hf_surj : Function.Surjective f := Submodule.factor_surjective hle
      let Ker := LinearMap.ker f
      have hKer_nontriv : Nontrivial Ker := by
        refine ⟨⟨⟨Ideal.Quotient.mk (L (m + 1)) (r5 (α5 ^ m)), ?_⟩, 0, ?_⟩⟩
        · rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk (L m) (r5 (α5 ^ m)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_map_of_mem r5 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        · intro h0
          have hmk : Ideal.Quotient.mk (L (m + 1)) (r5 (α5 ^ m)) = 0 := congrArg Subtype.val h0
          exact hstep2 m (by omega) (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
      have hlen_add : Module.length A (A ⧸ L (m + 1)) = Module.length A Ker + Module.length A (A ⧸ L m) :=
        Module.length_eq_add_of_exact Ker.subtype f Subtype.val_injective hf_surj
          (LinearMap.exact_iff.mpr (Submodule.range_subtype Ker).symm)
      have hKer_pos : (1 : ℕ∞) ≤ Module.length A Ker :=
        Order.one_le_iff_ne_zero.mpr (Module.length_pos (R := A) (M := Ker)).ne'
      rw [hlen_add, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add hKer_pos (ih (by omega))
  have hJ_le : J5.map r5 ≤ L (K + 1) := Ideal.map_mono le_sup_left
  exact (hlen_m (K + 1) le_rfl).trans (Module.length_le_of_surjective (Submodule.factor hJ_le) (Submodule.factor_surjective hJ_le))

/-- Multiplicativity of `LengthAt` under taking the `a`-th power of a non-zero-divisor `D ∉ S`:
    `a * LengthAt (sectionIdeal S D) C5 ≤ LengthAt (sectionIdeal S (D ^ a)) C5`! -/
theorem lengthAt_sectionIdeal_pow_ge
    {S C5 : Ideal GeoJets5Alg} (hSp : S.IsPrime) (hC5p : C5.IsPrime)
    (hS_le_C5 : S ≤ C5) {D : GeoJets5Alg} (hD_not_S : D ∉ S) (a : ℕ) :
    (a : ℕ∞) * LengthAt (sectionIdeal S D) C5 hC5p ≤
      LengthAt (sectionIdeal S (D ^ a)) C5 hC5p := by
  have : S.IsPrime := hSp; have : C5.IsPrime := hC5p
  let A := Localization.AtPrime C5
  let r5 : GeoJets5Alg →+* A := algebraMap GeoJets5Alg A
  let SA : Ideal A := S.map r5
  have hSA_prime : SA.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint C5.primeCompl A S hSp
      (Set.disjoint_compl_left_iff_subset.mpr hS_le_C5)
  have hrD_not_SA : r5 D ∉ SA := by
    intro hmem
    obtain ⟨w, hwC5, hwS⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff C5.primeCompl A S D).mp hmem
    rcases hSp.mem_or_mem hwS with hw | hD
    · exact hwC5 (hS_le_C5 hw)
    · exact hD_not_S hD
  let J (k : ℕ) : Ideal A := (sectionIdeal S (D ^ k)).map r5
  have hJ_eq (k : ℕ) : J k = SA ⊔ Ideal.span {r5 D ^ k} := by
    simp [J, sectionIdeal, SA, Ideal.map_sup, Ideal.map_span, map_pow]
  have hJ1 : LengthAt (sectionIdeal S D) C5 hC5p = Module.length A (A ⧸ J 1) := by
    have hle1 : (sectionIdeal S D).map r5 ≤ J 1 := by simp [J]
    have hle2 : J 1 ≤ (sectionIdeal S D).map r5 := by simp [J]
    exact le_antisymm
      (Module.length_le_of_surjective (Submodule.factor hle2) (Submodule.factor_surjective hle2))
      (Module.length_le_of_surjective (Submodule.factor hle1) (Submodule.factor_surjective hle1))
  rw [hJ1]
  change (a : ℕ∞) * Module.length A (A ⧸ J 1) ≤ Module.length A (A ⧸ J a)
  induction a with
  | zero => simp
  | succ k ih =>
    have hle : J (k + 1) ≤ J 1 := by
      rw [hJ_eq, hJ_eq, pow_one]
      refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      rw [pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let q := Submodule.factor hle
    have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
    let Ker := LinearMap.ker q
    -- Multiplication by `r5 D` maps `A ⧸ J k` injectively into `Ker = J 1 / J (k + 1)`!
    let mulD : A →ₗ[A] (A ⧸ J (k + 1)) := (Submodule.mkQ (J (k + 1))).comp (LinearMap.mulLeft A (r5 D))
    have hker_mulD : J k ≤ LinearMap.ker mulD := by
      rw [hJ_eq]; refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · intro s hs
        rw [LinearMap.mem_ker]; change Ideal.Quotient.mk (J (k + 1)) (r5 D * s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq]
        exact Ideal.mem_sup_left (SA.mul_mem_left _ hs)
      · rw [LinearMap.mem_ker]; change Ideal.Quotient.mk (J (k + 1)) (r5 D * r5 D ^ k) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq, ← pow_succ']
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    let ψ0 : (A ⧸ J k) →ₗ[A] (A ⧸ J (k + 1)) := Submodule.liftQ (J k) mulD hker_mulD
    have hψ0_mem : ∀ x, ψ0 x ∈ Ker := fun x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (J 1) (r5 D * b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq, pow_one]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
    let ψ : (A ⧸ J k) →ₗ[A] Ker := ψ0.codRestrict Ker hψ0_mem
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hx0 : Ideal.Quotient.mk (J (k + 1)) (r5 D * b) = 0 := congrArg Subtype.val hx
      have hmem : r5 D * b ∈ SA ⊔ Ideal.span {r5 D ^ (k + 1)} := by
        rw [← hJ_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
      rcases Submodule.mem_sup.mp hmem with ⟨s, hs, y, hy, hsum⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have hdiff : r5 D * (b - r5 D ^ k * c) ∈ SA := by
        have heq : r5 D * (b - r5 D ^ k * c) = s := by
          have : r5 D * b = s + r5 D ^ (k + 1) * c := hsum.symm
          rw [pow_succ'] at this; linear_combination this
        exact heq ▸ hs
      have hb_sub : b - r5 D ^ k * c ∈ SA := (hSA_prime.mem_or_mem hdiff).resolve_left hrD_not_SA
      have hb_Jk : b ∈ J k := by
        rw [hJ_eq]
        have heq : b = (b - r5 D ^ k * c) + r5 D ^ k * c := by ring
        rw [heq]; exact Ideal.add_mem _ (Ideal.mem_sup_left hb_sub)
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb_Jk
    have hlen_add : Module.length A (A ⧸ J (k + 1)) = Module.length A Ker + Module.length A (A ⧸ J 1) :=
      Module.length_eq_add_of_exact Ker.subtype q Subtype.val_injective hq_surj
        (LinearMap.exact_iff.mpr (Submodule.range_subtype Ker).symm)
    have hKer_ge : Module.length A (A ⧸ J k) ≤ Module.length A Ker :=
      Module.length_le_of_injective ψ hψ_inj
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hlen_add]
    exact add_le_add (ih.trans hKer_ge) le_rfl

end

end Koala6978.Jet4.Subcase2b5D

end
