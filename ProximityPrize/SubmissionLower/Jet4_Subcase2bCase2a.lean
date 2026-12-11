import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4
import ProximityPrize.SubmissionLower.Jet4_PrimaryBank
import ProximityPrize.SubmissionLower.Jet4_Step1Cut
import ProximityPrize.SubmissionLower.Jet4_Step2Descent
import ProximityPrize.SubmissionLower.Jet4_TaylorChart5
import ProximityPrize.SubmissionLower.Jet4_Step3Descent
import ProximityPrize.SubmissionLower.PortLow6

set_option autoImplicit false
set_option Elab.async false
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
