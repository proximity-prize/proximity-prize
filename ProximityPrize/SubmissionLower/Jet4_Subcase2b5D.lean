import ProximityPrize.SubmissionLower.PrimeFactorial68
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCase2a
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230

set_option autoImplicit false
set_option Elab.async false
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
