import ProximityPrize.SubmissionLower.E6970EulerAnchor
import ProximityPrize.SubmissionLower.Z6969Pack0832
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
# Low-Window Euler Anchor at `A = 179,701`, `1 ≤ M.overhead ≤ 2270` (`D = 133,341`)

Constructs the pure 69.73 `m = 107` Euler anchor `P : Row 4` for `1 ≤ M.overhead ≤ 2270`
at agreement `179,701` (`dim = 6,484,637,947,187 > 262,144 * 24,736,787 = 6,484,600,291,328`,
slack `+37,655,859`). Because `truncateX` truncates `u none < 107`, the translated polynomial
maps directly into PR #714's `E6970FinalAnchorSpace.anchorSpace`, reusing all 53 PR #714
local rank receipts (`E6970FinalRank.origin_rank`) verbatim. Every monomial satisfies
`TrueWeightLE_70 ≤ 19233357` (C7: the reference `Low6969Prices.anchorCutoff` is raised to `19233500`, so the `c = 0` cap is vacuous).
-/

namespace Koala6973.Low2270Anchor

noncomputable section

open K1 K1_13 K1_13_1_1 Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial
open E6970FinalAnchorSpace (gradeLimit gradeLimit_antitone cap_of_grade cap_active AnchorEligible
  anchorLocal anchorSpace)
open LowAnchor6970Columns (Ex DP jidx jdeg jdiff top Related Bounded HasTop)
open K1_13_1 (atJet_unflatten)
open K1_13_1_1 (exponent_le_of_mem_translation_monomial)
open scoped BigOperators Polynomial

abbrev anchorCutoff73 : ℕ := 19233357

def WideEligible2270 (u : JetVariable 3 →₀ ℕ) : Prop :=
  u.some.degree ≤ 143 ∧ u.some.weight (fun i => i.val) ≤ 60 ∧ u (some 3) ≤ 16 ∧
    u.some.degree ≤ gradeLimit (u (some 1) + u (some 2) + u (some 3)) ∧
    u.weight (differentialWeight 133378) ≤ anchorCutoff73 ∧
    u.weight (differentialWeight 133341) ≤ 107 * 179701 - 1 + 60

def wideSpace2270 : Submodule Geom (DifferentialPolynomial Geom 3) :=
  MvPolynomial.restrictSupport Geom {u | WideEligible2270 u}

def wideLocal2270 (x y : Geom) : wideSpace2270 →ₗ[Geom] LocalPolynomial Geom 3 :=
  (localConstraintAt 107 x y).domRestrict _

private def truncateX : DifferentialPolynomial Geom 3 →ₗ[Geom] DifferentialPolynomial Geom 3 :=
  filterSupport (fun u => u none < 107)

private theorem origin_monomial_zero (u : JetVariable 3 →₀ ℕ) (a : Geom) (hu : 107 ≤ u none) :
    localConstraintAt 107 0 0 (monomial u a) = 0 := by
  have hm : (MvPolynomial.X none ^ u none * monomial (u.erase none) a :
      DifferentialPolynomial Geom 3) = monomial u a := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  rw [← hm]
  apply (satisfiesLocalConstraints_iff_coeff_eq_zero 107 0 0 _).mpr
  intro e he
  rw [map_mul, map_pow, unscaledLocalSubstitution, bind₁_X_right]
  simp only [unscaledLocalImage, MvPolynomial.C_0, zero_add, MvPolynomial.X_pow_eq_monomial]
  rw [coeff_monomial_mul', if_neg]
  rw [Finsupp.single_le_iff]
  have hle : e (localT 3) ≤ localContactOrder 3 e := by
    rw [localContactOrder, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have h1 := Finset.single_le_sum (f := fun i : LocalVariable 3 => e i • localContactWeight 3 i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (localT 3))
    simpa [localContactWeight, localT] using h1
  intro hge
  omega

private theorem origin_truncateX (P : DifferentialPolynomial Geom 3) :
    localConstraintAt 107 0 0 (truncateX P) = localConstraintAt 107 0 0 P := by
  classical
  have hsplit : P = truncateX P + filterSupport (fun u => ¬ u none < 107) P := by
    ext u
    rw [MvPolynomial.coeff_add]
    simp only [truncateX, coeff_filterSupport]
    split_ifs <;> simp
  conv_rhs => rw [hsplit]
  rw [map_add]
  have hzero : localConstraintAt 107 0 0 (filterSupport (fun u => ¬ u none < 107) P) = 0 := by
    rw [(filterSupport (fun u => ¬ u none < 107) P).as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro u hu
    have hmem := mem_support_iff.mp hu
    rw [coeff_filterSupport] at hmem
    split at hmem
    · rename_i hge
      exact origin_monomial_zero u _ (Nat.le_of_not_lt hge)
    · exact (hmem rfl).elim
  rw [hzero, add_zero]

private theorem centered2270 {u v : JetVariable 3 →₀ ℕ}
    (h : ∀ j : JetVariable 3, v j ≤ u j) (hu : WideEligible2270 u) (hx : v none < 107) :
    AnchorEligible v := by
  have hd : v.some.degree ≤ u.some.degree := by
    simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    exact Finset.sum_le_sum fun i _ => by simpa using h (some i)
  have hi : v.some.weight (fun i => i.val) ≤ u.some.weight (fun i => i.val) := by
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h (some i))
  obtain ⟨hdeg, hidx, ht, htail, _⟩ := hu
  have hsum := add_le_add (add_le_add (h (some 1)) (h (some 2))) (h (some 3))
  refine ⟨hd.trans hdeg, hi.trans hidx, (h _).trans ht,
    hd.trans (htail.trans (gradeLimit_antitone hsum)), ?_⟩
  have hw := Finsupp.weight_le_weight
    (w := fun j : Fin 4 => 133378 - j.val) (w' := fun _ => 133378)
    (fun j => Nat.sub_le _ _) v.some
  have he : v.some.weight (fun _ => 133378) = 133378 * v.some.degree := by
    simp only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_eq_mul,
      Finset.mul_sum, Nat.mul_comm]
  rw [he] at hw
  have hweight : differentialWeight (d := 3) 133378 =
      fun j => j.elim 1 (fun i => 133378 - i.val) := by
    funext j; cases j <;> rfl
  rw [← Finsupp.optionElim_some v, hweight, Finsupp.weight_optionElim, one_mul]
  calc
    _ ≤ 106 + 133378 * 143 :=
      Nat.add_le_add (Nat.le_of_lt_succ hx) (hw.trans (Nat.mul_le_mul_left _ (hd.trans hdeg)))
    _ ≤ _ := by decide

private theorem centered_in_space2270 (x y : Geom) (Q : wideSpace2270) :
    truncateX (globalPointTranslation x y (Q : DifferentialPolynomial Geom 3)) ∈ anchorSpace := by
  classical
  rw [(Q : DifferentialPolynomial Geom 3).as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun u hu => ?_
  apply (mem_restrictSupport_iff Geom).mpr
  intro v hv
  have hn := mem_support_iff.mp hv
  rw [truncateX, coeff_filterSupport] at hn
  split at hn
  · exact centered2270
      (exponent_le_of_mem_translation_monomial x y u v _ (MvPolynomial.mem_support_iff.mpr hn))
      (Q.property hu) (by assumption)
  · exact (hn rfl).elim

theorem per_position_2270 (x y : Geom) :
    Module.finrank Geom (LinearMap.range (wideLocal2270 x y)) ≤ 24736787 := by
  have hpositive (j : JetVariable 3) : differentialWeight 133378 j ≠ 0 := by
    cases j with
    | none => decide
    | some j => have hj := j.isLt; change 133378 - j.val ≠ 0; omega
  have : Module.Finite Geom anchorSpace :=
    restrictSupport_finite <|
      (Finsupp.finite_of_nat_weight_le _ hpositive _).subset fun _ hu => hu.2.2.2.2
  let f : wideSpace2270 →ₗ[Geom] DifferentialPolynomial Geom 3 :=
    (truncateX.comp (globalPointTranslation x y).toLinearMap).domRestrict wideSpace2270
  let tr : wideSpace2270 →ₗ[Geom] anchorSpace := f.codRestrict _ fun Q =>
    centered_in_space2270 x y Q
  have he : wideLocal2270 x y = (anchorLocal 0 0).comp tr := by
    apply LinearMap.ext
    intro Q
    change localConstraintAt 107 x y (Q : DifferentialPolynomial Geom 3) =
      localConstraintAt 107 0 0 (truncateX (globalPointTranslation x y Q))
    rw [origin_truncateX, localConstraintAt_eq_zero_globalPointTranslation]
  rw [he]
  exact (LinearMap.finrank_range_comp_le_left _ _).trans E6970FinalRank.origin_rank

theorem finiteWide2270 : Module.Finite Geom wideSpace2270 := by
  have hpositive (j : JetVariable 3) : differentialWeight 133378 j ≠ 0 := by
    cases j with
    | none => decide
    | some j => have hj := j.isLt; change 133378 - j.val ≠ 0; omega
  exact MvPolynomial.restrictSupport_finite <|
    (Finsupp.finite_of_nat_weight_le _ hpositive _).subset fun _ hu => hu.2.2.2.2.1

theorem shape_bound_2270 (Q : wideSpace2270) :
    InBox (shape (MvPolynomial.optionEquivRight Geom (Fin 4) Q)) ⟨143, 60, 16⟩ := by
  classical
  let P : Row 4 := MvPolynomial.optionEquivRight Geom (Fin 4) Q
  have hQ := (MvPolynomial.mem_restrictSupport_iff Geom).mp Q.property
  have hm (m : Fin 4 →₀ ℕ) (h : m ∈ P.support) : ∃ i, WideEligible2270 (m.optionElim i) := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp h)
    refine ⟨i, hQ ?_⟩
    exact MvPolynomial.mem_support_iff.mpr (by
      rwa [← MvPolynomial.optionEquivRight_coeff_coeff, ← Polynomial.mem_support_iff])
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sup_le; intro m h; obtain ⟨i, hi⟩ := hm m h
    simpa only [Finsupp.some_optionElim, Finsupp.degree_apply, Finsupp.sum] using hi.1
  · apply Finset.sup_le; intro m h; obtain ⟨i, hi⟩ := hm m h
    simpa only [Finsupp.some_optionElim, Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm] using hi.2.1
  · change P.degreeOf 3 ≤ 16
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le; intro m h; obtain ⟨i, hi⟩ := hm m h
    simpa only [Finsupp.optionElim_apply_some] using hi.2.2.1

theorem active_bound_2270 (Q : wideSpace2270) :
    A6966LowBase.ActiveFits (MvPolynomial.optionEquivRight Geom (Fin 4) Q) 179 := by
  classical
  let P : Row 4 := MvPolynomial.optionEquivRight Geom (Fin 4) Q
  intro m hm
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
  have hQ := (MvPolynomial.mem_restrictSupport_iff Geom).mp Q.property
  have h : WideEligible2270 (m.optionElim i) := hQ (MvPolynomial.mem_support_iff.mpr (by
    rwa [← MvPolynomial.optionEquivRight_coeff_coeff, ← Polynomial.mem_support_iff]))
  have hd := h.1
  have hl := h.2.2.2.1
  have hw := h.2.1
  simp only [Finsupp.optionElim_apply_some] at hl
  rw [Finsupp.some_optionElim] at hd hw
  have hdeg : m.degree = m 0 + m 1 + m 2 + m 3 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  have hweight : m.weight (fun i : Fin 4 => i.val) = m 1 + 2 * m 2 + 3 * m 3 := by
    rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]
    simp [Nat.mul_comm, Nat.add_assoc]
  change m.weight (fun i : Fin 4 => i.val) ≤ 60 at hw
  rw [hweight] at hw
  have hc := cap_of_grade (s := m.degree) (t := m 1 + m 2 + m 3)
    (by omega) (by omega) (by simpa [Finsupp.some_optionElim] using hl)
  have hb := cap_active _ hd
  omega

theorem rawWeight_2270 (Q : wideSpace2270) :
    differentialWeightedDegree 133378 (Q : DifferentialPolynomial Geom 3) ≤ anchorCutoff73 := by
  rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  exact fun m hm => (Q.property hm).2.2.2.2.1

theorem rawWeight53_2270 (Q : wideSpace2270) :
    differentialWeightedDegree 133341 (Q : DifferentialPolynomial Geom 3) ≤ 107 * 179701 - 1 + 60 := by
  rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  exact fun m hm => (Q.property hm).2.2.2.2.2

/-! ### Pure Euler columns at `D = 133,341` (`dim = 6,484,637,947,187`) -/

private def eulTerm2270 (i k : ℕ) (hk : k < 4) : DP :=
  monomial (Finsupp.single none k + Finsupp.single (some ⟨k, hk⟩) 1)
    ((-1 : Geom) ^ k * (133341 - k).choose (i - k))

def eul2270 (i : Fin 4) : DP :=
  ∑ k : Fin (i.val + 1), eulTerm2270 i.val k.val (by omega)

private theorem eulTerm2270_related (i k : Fin 4) (h : k ≤ i) :
    Related (Finsupp.single (some i) 1)
      (Finsupp.single none k.val + Finsupp.single (some k) 1) := by
  have hval : k.val ≤ i.val := h
  simp only [Related, jdeg, jidx, jdiff, Finsupp.some_add, Finsupp.some_single_none,
    zero_add, Finsupp.some_single_some, Finsupp.degree_single, Finsupp.weight_single,
    nsmul_eq_mul, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, Option.some.injEq]
  fin_cases k <;> fin_cases i <;> (first | contradiction | decide)

theorem eul2270_top (i : Fin 4) :
    HasTop (Finsupp.single (some i) 1) ((-1 : Geom) ^ i.val) (eul2270 i) := by
  rw [eul2270, Fin.sum_univ_castSucc]
  let L := ∑ k : Fin i.val, eulTerm2270 i.val k.val (by omega)
  have he : eulTerm2270 i.val i.val i.isLt =
      monomial (top (Finsupp.single (some i) 1)) ((-1 : Geom) ^ i.val) := by
    simp [eulTerm2270, top, jidx, Finsupp.some_single_some, Finsupp.weight_single, add_comm]
  refine ⟨L, ?_, ?_⟩
  · rw [add_comm]; congr 1
  · intro v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (support_sum hv)
    have hv' := Finset.mem_singleton.mp (support_monomial_subset hk)
    subst v
    refine ⟨eulTerm2270_related i ⟨k, by omega⟩ (by exact k.isLt.le), ?_⟩
    simp [jidx, Finsupp.some_add, Finsupp.some_single_none, Finsupp.some_single_some,
      Finsupp.weight_single, k.isLt]

def ColumnEligible2270 (u : Ex) : Prop :=
  jdeg u ≤ 143 ∧ jidx u ≤ 60 ∧ u (some 3) ≤ 16 ∧
    jdeg u ≤ gradeLimit (jdiff u) ∧
    u none + 133341 * jdeg u < 107 * 179701 + 2 * jidx u ∧
    (u (some 3) = 0 → u none + 133378 * jdeg u < 19233501 + jidx u)

private def orth2270 (u : Ex) : DP :=
  eul2270 0 ^ u (some 0) * eul2270 1 ^ u (some 1) *
    eul2270 2 ^ u (some 2) * eul2270 3 ^ u (some 3)

private def jetOnly (u : Ex) : Ex := u.some.optionElim 0

private theorem normalized_jet (u : Ex) :
    u (some 0) • Finsupp.single (some (0 : Fin 4)) 1 +
      u (some 1) • Finsupp.single (some (1 : Fin 4)) 1 +
      u (some 2) • Finsupp.single (some (2 : Fin 4)) 1 +
      u (some 3) • Finsupp.single (some (3 : Fin 4)) 1 = jetOnly u := by
  ext k; cases k with
  | none => simp [jetOnly]
  | some k => fin_cases k <;> simp [jetOnly]

private def sign (u : Ex) : Geom :=
  ((-1 : Geom) ^ 0) ^ u (some 0) * ((-1 : Geom) ^ 1) ^ u (some 1) *
    ((-1 : Geom) ^ 2) ^ u (some 2) * ((-1 : Geom) ^ 3) ^ u (some 3)

private theorem sign_ne_zero (u : Ex) : sign u ≠ 0 := by simp [sign]

private theorem orth2270_top (u : Ex) : HasTop (jetOnly u) (sign u) (orth2270 u) := by
  rw [← normalized_jet]
  exact ((((eul2270_top 0).pow _).mul ((eul2270_top 1).pow _)).mul ((eul2270_top 2).pow _)).mul
    ((eul2270_top 3).pow _)

private theorem single_top (x : ℕ) : HasTop (Finsupp.single none x) 1
    (monomial (Finsupp.single none x) 1) := by
  refine ⟨0, ?_, by simp [Bounded]⟩
  simp [top, jidx, Finsupp.some_single_none]

private def adjusted (u : Ex) : Ex :=
  Finsupp.single none (u none - jidx u) + jetOnly u

private theorem adjusted_idx (u : Ex) : jidx (adjusted u) = jidx u := by
  rw [adjusted, jidx, Finsupp.some_add, Finsupp.some_single_none, zero_add, jetOnly,
    Finsupp.some_optionElim]
  rfl

private theorem adjusted_top (u : Ex) (h : jidx u ≤ u none) : top (adjusted u) = u := by
  rw [top, adjusted_idx]
  ext k; cases k with
  | none => simp [adjusted, jetOnly, Nat.sub_add_cancel h]
  | some k => simp [adjusted, jetOnly]

def column2270 (u : Ex) : DP :=
  if u none < jidx u then monomial u 1 else
    monomial (Finsupp.single none (u none - jidx u)) 1 * orth2270 u

private theorem column2270_hasTop (u : Ex) (h : ¬ u none < jidx u) :
    HasTop (adjusted u) (sign u) (column2270 u) := by
  rw [column2270, if_neg h]
  simpa only [adjusted, one_mul] using (single_top _).mul (orth2270_top u)

theorem column2270_coeff (u : Ex) : (column2270 u).coeff u ≠ 0 := by
  by_cases h : u none < jidx u
  · simp [column2270, h]
  · have he := (column2270_hasTop u h).coeff
    rw [adjusted_top u (Nat.le_of_not_gt h)] at he
    rw [he]
    exact sign_ne_zero u

theorem column2270_lower (u v : Ex) (h : v ≠ u) (hle : jidx u ≤ jidx v) :
    (column2270 u).coeff v = 0 := by
  apply MvPolynomial.notMem_support_iff.mp
  intro hv
  by_cases hcut : u none < jidx u
  · simp only [column2270, hcut, ↓reduceIte] at hv
    exact h (Finset.mem_singleton.mp (support_monomial_subset hv))
  · obtain he | hl := (column2270_hasTop u hcut).lower v hv
    · exact h (he.trans (adjusted_top u (Nat.le_of_not_gt hcut)))
    · rw [adjusted_idx] at hl; omega

private theorem jet_weight (m : Fin 4 →₀ ℕ) (w : Fin 4 → ℕ) :
    m.weight w = m 0 * w 0 + m 1 * w 1 + m 2 * w 2 + m 3 * w 3 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_succ, smul_eq_mul, add_assoc]

private theorem weight_formula_133378 (u : Ex) :
    u.weight (differentialWeight 133378) + jidx u = u none + 133378 * jdeg u := by
  have he : differentialWeight (d := 3) 133378 = fun i =>
      i.elim 1 (fun k => 133378 - k.val) := by funext i; cases i <;> rfl
  conv_lhs => enter [1]; rw [← Finsupp.optionElim_some u, he, Finsupp.weight_optionElim, one_mul]
  unfold jidx jdeg
  rw [Finsupp.degree_eq_weight_one, jet_weight, jet_weight, jet_weight]
  change u none + (u.some 0 * 133378 + u.some 1 * 133377 + u.some 2 * 133376 + u.some 3 * 133375) +
      (u.some 0 * 0 + u.some 1 * 1 + u.some 2 * 2 + u.some 3 * 3) =
    u none + 133378 * (u.some 0 * 1 + u.some 1 * 1 + u.some 2 * 1 + u.some 3 * 1)
  omega

private theorem weight_formula_133353 (u : Ex) :
    u.weight (differentialWeight 133341) + jidx u = u none + 133341 * jdeg u := by
  have he : differentialWeight (d := 3) 133341 = fun i =>
      i.elim 1 (fun k => 133341 - k.val) := by funext i; cases i <;> rfl
  conv_lhs => enter [1]; rw [← Finsupp.optionElim_some u, he, Finsupp.weight_optionElim, one_mul]
  unfold jidx jdeg
  rw [Finsupp.degree_eq_weight_one, jet_weight, jet_weight, jet_weight]
  change u none + (u.some 0 * 133341 + u.some 1 * 133340 + u.some 2 * 133339 + u.some 3 * 133338) +
      (u.some 0 * 0 + u.some 1 * 1 + u.some 2 * 2 + u.some 3 * 3) =
    u none + 133341 * (u.some 0 * 1 + u.some 1 * 1 + u.some 2 * 1 + u.some 3 * 1)
  omega

private theorem adjusted_shape (u : Ex) :
    jdeg (adjusted u) = jdeg u ∧ jdiff (adjusted u) = jdiff u ∧
      adjusted u (some 3) = u (some 3) ∧ adjusted u none = u none - jidx u := by
  have he : (adjusted u).some = u.some := by
    rw [adjusted, Finsupp.some_add, Finsupp.some_single_none, zero_add, jetOnly,
      Finsupp.some_optionElim]
  change (adjusted u).some.degree = u.some.degree ∧ _ ∧ _ ∧ _
  rw [he]
  simp [adjusted, jetOnly, jdiff]

theorem column2270_wide {u : Ex} (h : ColumnEligible2270 u) :
    column2270 u ∈ wideSpace2270 := by
  apply (MvPolynomial.mem_restrictSupport_iff Geom).mpr
  intro v hv
  obtain ⟨hd, hi, ht, hf, hw1, _⟩ := h
  have hvw := weight_formula_133378 v
  have hvw53 := weight_formula_133353 v
  by_cases hcut : u none < jidx u
  · simp only [column2270, hcut, ↓reduceIte] at hv
    have he := Finset.mem_singleton.mp (support_monomial_subset hv)
    subst v
    refine ⟨hd, hi, ht, hf, ?_, ?_⟩
    · dsimp only [anchorCutoff73]; omega
    · omega
  · obtain ⟨hvd, hvi, hvf, hvt, hvx⟩ := (column2270_hasTop u hcut).support v hv
    obtain ⟨had, haf, hat, hax⟩ := adjusted_shape u
    rw [had] at hvd
    rw [adjusted_idx] at hvi
    rw [haf] at hvf
    rw [hat] at hvt
    rw [hax] at hvx
    refine ⟨hvd.le.trans hd, hvi.trans hi, hvt.trans ht, ?_, ?_, ?_⟩
    · exact hvd.le.trans (hf.trans (gradeLimit_antitone hvf))
    · dsimp only [anchorCutoff73]; omega
    · omega

private theorem column2270_zero_top {u : Ex} (h : ColumnEligible2270 u) (hz : u (some 3) = 0) :
    ∀ v ∈ (column2270 u).support,
      v (some 3) = 0 ∧ v.weight (differentialWeight 133378) ≤ 19233500 := by
  intro v hv
  obtain ⟨_, _, _, _, _, hw0⟩ := h
  have hw0' := hw0 hz
  have hvw := weight_formula_133378 v
  by_cases hcut : u none < jidx u
  · simp only [column2270, hcut, ↓reduceIte] at hv
    have he := Finset.mem_singleton.mp (support_monomial_subset hv)
    subst v
    exact ⟨hz, by omega⟩
  · obtain ⟨hvd, _, _, hvt, hvx⟩ := (column2270_hasTop u hcut).support v hv
    obtain ⟨had, _, hat, hax⟩ := adjusted_shape u
    rw [had] at hvd
    rw [hat] at hvt
    rw [hax] at hvx
    exact ⟨by omega, by omega⟩

private theorem spec_eul2270 (S : Polynomial Geom) (i : Fin 4) :
    differentialSpecializationHom S (eul2270 i) = EulerJetDegree.euler 133341 i.val S := by
  rw [eul2270, map_sum, EulerJetDegree.euler, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold eulTerm2270
  rw [monomial_add_single, pow_one, ← MvPolynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_mul, map_pow]
  simp [differentialSpecializationHom, mul_assoc]

private theorem natDegree_prod_bound2270 (S : Polynomial Geom) (u : Ex) (hS : S.natDegree ≤ 133341) :
    (differentialSpecializationHom S (orth2270 u)).natDegree ≤ 133341 * jdeg u - jidx u := by
  rw [orth2270, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    spec_eul2270, spec_eul2270, spec_eul2270, spec_eul2270]
  have hh (i : Fin 4) := (Polynomial.natDegree_pow_le
    (p := EulerJetDegree.euler 133341 i.val S) (n := u (some i))).trans
      (Nat.mul_le_mul_left _ (EulerJetDegree.natDegree_euler_le_sub (i := i.val) hS))
  have ha := Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hh 0) (hh 1))) (hh 2))) (hh 3))
  refine ha.trans ?_
  rw [jdeg, Finsupp.degree_eq_weight_one, jidx, jet_weight, jet_weight]
  change (u (some 0) * 133341 + u (some 1) * 133340 + u (some 2) * 133339 + u (some 3) * 133338) ≤
    133341 * (u (some 0) * 1 + u (some 1) * 1 + u (some 2) * 1 + u (some 3) * 1) -
    (u (some 0) * 0 + u (some 1) * 1 + u (some 2) * 2 + u (some 3) * 3)
  omega

theorem column2270_eval_degree (S : Polynomial Geom) {u : Ex} (h : ColumnEligible2270 u)
    (hs : S.natDegree ≤ 133341) :
    (differentialSpecialization (column2270 u) S).natDegree ≤ 107 * 179701 - 1 := by
  obtain ⟨hd, hi, _, _, hw1⟩ := h
  by_cases hcut : u none < jidx u
  · simp only [column2270, hcut, ↓reduceIte]
    apply (natDegree_differentialSpecialization_le _ _ hs).trans
    rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
    intro v hv
    have he := Finset.mem_singleton.mp (support_monomial_subset hv)
    subst v
    have hf := weight_formula_133353 u
    omega
  · change (differentialSpecializationHom S (column2270 u)).natDegree ≤ _
    rw [column2270, if_neg hcut, map_mul, ← MvPolynomial.X_pow_eq_monomial, map_pow]
    have hx : differentialSpecializationHom S (MvPolynomial.X none : DP) = Polynomial.X := by
      simp [differentialSpecializationHom]
    rw [hx]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have hrel := natDegree_prod_bound2270 S u hs
    have hz : jidx u ≤ 133341 * jdeg u := by
      have hh := weight_formula_133353 u
      have hwnd : u none ≤ u.weight (differentialWeight 133341) := by
        have he : differentialWeight (d := 3) 133341 = fun i =>
            i.elim 1 (fun k => 133341 - k.val) := by funext i; cases i <;> rfl
        conv_rhs => rw [← Finsupp.optionElim_some u, he, Finsupp.weight_optionElim, one_mul]
        exact Nat.le_add_right _ _
      omega
    omega

/-! ### Exact count of `ColumnEligible2270`: `6,484,637,947,187` (`+37,655,859` slack) -/

private abbrev Eligible2270 := {u : Ex // ColumnEligible2270 u}

private def gradeSlots (a b c : ℕ) : ℕ :=
  gradeLimit (a + b + c) - (a + b + c) + 1

private def firstW (a b c : ℕ) : ℕ :=
  107 * 179701 + 2 * (a + 2 * b + 3 * c) - 133341 * gradeLimit (a + b + c)

private def firstW0 (a b : ℕ) : ℕ :=
  19233501 + (a + 2 * b) - 133378 * gradeLimit (a + b)

private def abscissaWidth (a b c j : ℕ) : ℕ :=
  if c = 0 then min (firstW a b 0 + 133341 * j) (firstW0 a b + 133378 * j)
  else firstW a b c + 133341 * j

private abbrev Slot :=
  Σ c : Fin 17, Σ b : Fin ((60 - 3 * c.val) / 2 + 1),
    Σ a : Fin (60 - 3 * c.val - 2 * b.val + 1),
      Σ j : Fin (gradeSlots a.val b.val c.val),
        Fin (abscissaWidth a.val b.val c.val j.val)

private instance : Fintype Slot := by
  infer_instance

private def makeEx (x v0 v1 v2 v3 : ℕ) : Ex :=
  Finsupp.single none x + Finsupp.single (some (0 : Fin 4)) v0 +
    Finsupp.single (some (1 : Fin 4)) v1 + Finsupp.single (some (2 : Fin 4)) v2 +
    Finsupp.single (some (3 : Fin 4)) v3

private theorem makeEx_apply (x v0 v1 v2 v3 : ℕ) :
    makeEx x v0 v1 v2 v3 none = x ∧
      makeEx x v0 v1 v2 v3 (some 0) = v0 ∧
      makeEx x v0 v1 v2 v3 (some 1) = v1 ∧
      makeEx x v0 v1 v2 v3 (some 2) = v2 ∧
      makeEx x v0 v1 v2 v3 (some 3) = v3 := by
  simp [makeEx]

private theorem makeEx_shapes (x v0 v1 v2 v3 : ℕ) :
    jdeg (makeEx x v0 v1 v2 v3) = v0 + v1 + v2 + v3 ∧
      jidx (makeEx x v0 v1 v2 v3) = v1 + 2 * v2 + 3 * v3 ∧
      jdiff (makeEx x v0 v1 v2 v3) = v1 + v2 + v3 := by
  have ha := makeEx_apply x v0 v1 v2 v3
  refine ⟨?_, ?_, ?_⟩
  · rw [jdeg, Finsupp.degree_eq_weight_one, jet_weight]
    simp [ha]
  · rw [jidx, jet_weight]
    simp [ha, Nat.mul_comm, add_assoc]
  · simp [jdiff, ha]

private theorem gradeLimit_ge (a b c : ℕ) (h : a + 2 * b + 3 * c ≤ 60) :
    a + b + c ≤ gradeLimit (a + b + c) := by
  unfold gradeLimit
  omega

private theorem gradeLimit_le_143 (d : ℕ) : gradeLimit d ≤ 143 := by
  unfold gradeLimit
  exact min_le_left _ _

private theorem slot_eligible (s : Slot) :
    let ⟨c, b, a, j, x⟩ := s
    let d := gradeLimit (a.val + b.val + c.val) - j.val
    ColumnEligible2270 (makeEx x.val (d - (a.val + b.val + c.val)) a.val b.val c.val) := by
  rcases s with ⟨c, b, a, j, x⟩
  have hc : c.val ≤ 16 := Nat.lt_succ_iff.mp c.isLt
  have hb : 2 * b.val + 3 * c.val ≤ 60 := by
    have := Nat.lt_succ_iff.mp b.isLt; omega
  have ha : a.val + 2 * b.val + 3 * c.val ≤ 60 := by
    have := Nat.lt_succ_iff.mp a.isLt; omega
  have hgl : a.val + b.val + c.val ≤ gradeLimit (a.val + b.val + c.val) :=
    gradeLimit_ge a.val b.val c.val ha
  have hgl143 : gradeLimit (a.val + b.val + c.val) ≤ 143 := gradeLimit_le_143 _
  have hj : j.val ≤ gradeLimit (a.val + b.val + c.val) - (a.val + b.val + c.val) :=
    Nat.lt_succ_iff.mp j.isLt
  have hx : x.val < abscissaWidth a.val b.val c.val j.val := x.isLt
  have hsh := makeEx_shapes x.val
    (gradeLimit (a.val + b.val + c.val) - j.val - (a.val + b.val + c.val)) a.val b.val c.val
  have hap := makeEx_apply x.val
    (gradeLimit (a.val + b.val + c.val) - j.val - (a.val + b.val + c.val)) a.val b.val c.val
  have hx1 : x.val < firstW a.val b.val c.val + 133341 * j.val := by
    have hle : ∀ (av bv cv jv : ℕ), abscissaWidth av bv cv jv ≤ firstW av bv cv + 133341 * jv := by
      intro av bv cv jv
      unfold abscissaWidth
      split_ifs with h0
      · subst h0; exact min_le_left _ _
      · exact le_rfl
    exact lt_of_lt_of_le hx (hle _ _ _ _)
  dsimp only [firstW] at hx1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsh.1]; omega
  · rw [hsh.2.1]; omega
  · rw [hap.2.2.2.2]; omega
  · rw [hsh.1, hsh.2.2]; omega
  · rw [hap.1, hsh.1, hsh.2.1]; omega
  · intro hc0
    rw [hap.2.2.2.2] at hc0
    have hle0 : ∀ (av bv cv jv : ℕ), cv = 0 → abscissaWidth av bv cv jv ≤ firstW0 av bv + 133378 * jv := by
      intro av bv cv jv h0
      subst h0
      exact min_le_right _ _
    have hx0 : x.val < firstW0 a.val b.val + 133378 * j.val :=
      lt_of_lt_of_le hx (hle0 _ _ _ _ hc0)
    dsimp only [firstW0] at hx0
    have hgl0 : gradeLimit (a.val + b.val + c.val) = gradeLimit (a.val + b.val) := by
      congr 1; omega
    rw [hap.1, hsh.1, hsh.2.1, hgl0]
    omega

private def slotExponent (s : Slot) : Eligible2270 :=
  let ⟨c, b, a, j, x⟩ := s
  let d := gradeLimit (a.val + b.val + c.val) - j.val
  ⟨makeEx x.val (d - (a.val + b.val + c.val)) a.val b.val c.val, slot_eligible ⟨c, b, a, j, x⟩⟩

private theorem slotExponent_injective : Function.Injective slotExponent := by
  rintro ⟨c1, b1, a1, j1, x1⟩ ⟨c2, b2, a2, j2, x2⟩ h
  have hv : makeEx x1.val (gradeLimit (a1.val + b1.val + c1.val) - j1.val - (a1.val + b1.val + c1.val))
      a1.val b1.val c1.val =
    makeEx x2.val (gradeLimit (a2.val + b2.val + c2.val) - j2.val - (a2.val + b2.val + c2.val))
      a2.val b2.val c2.val := congrArg Subtype.val h
  have h1 := makeEx_apply x1.val
    (gradeLimit (a1.val + b1.val + c1.val) - j1.val - (a1.val + b1.val + c1.val)) a1.val b1.val c1.val
  have h2 := makeEx_apply x2.val
    (gradeLimit (a2.val + b2.val + c2.val) - j2.val - (a2.val + b2.val + c2.val)) a2.val b2.val c2.val
  have hc : c1 = c2 := Fin.ext (by have := congrArg (fun u : Ex => u (some 3)) hv; rw [h1.2.2.2.2, h2.2.2.2.2] at this; exact this)
  subst hc
  have hb : b1 = b2 := Fin.ext (by have := congrArg (fun u : Ex => u (some 2)) hv; rw [h1.2.2.2.1, h2.2.2.2.1] at this; exact this)
  subst hb
  have ha : a1 = a2 := Fin.ext (by have := congrArg (fun u : Ex => u (some 1)) hv; rw [h1.2.2.1, h2.2.2.1] at this; exact this)
  subst ha
  have hj1 : j1.val ≤ gradeLimit (a1.val + b1.val + c1.val) - (a1.val + b1.val + c1.val) :=
    Nat.lt_succ_iff.mp j1.isLt
  have hj2 : j2.val ≤ gradeLimit (a1.val + b1.val + c1.val) - (a1.val + b1.val + c1.val) :=
    Nat.lt_succ_iff.mp j2.isLt
  have hj : j1 = j2 := Fin.ext (by
    have := congrArg (fun u : Ex => u (some 0)) hv
    rw [h1.2.1, h2.2.1] at this
    omega)
  subst hj
  have hx : x1 = x2 := Fin.ext (by
    have := congrArg (fun u : Ex => u none) hv
    rw [h1.1, h2.1] at this
    exact this)
  subst hx
  rfl

private theorem slotExponent_surjective : Function.Surjective slotExponent := by
  rintro ⟨u, hd, hi, ht, hf, hw1, hw0⟩
  have hdeg : jdeg u = u (some 0) + u (some 1) + u (some 2) + u (some 3) := by
    rw [jdeg, Finsupp.degree_eq_weight_one, jet_weight]; simp
  have hidx : jidx u = u (some 1) + 2 * u (some 2) + 3 * u (some 3) := by
    rw [jidx, jet_weight]; simp [Nat.mul_comm, add_assoc]
  have hdif : jdiff u = u (some 1) + u (some 2) + u (some 3) := rfl
  let c : Fin 17 := ⟨u (some 3), by omega⟩
  let b : Fin ((60 - 3 * c.val) / 2 + 1) := ⟨u (some 2), by dsimp [c]; omega⟩
  let a : Fin (60 - 3 * c.val - 2 * b.val + 1) := ⟨u (some 1), by dsimp [b, c]; omega⟩
  have hgl : u (some 1) + u (some 2) + u (some 3) ≤ gradeLimit (u (some 1) + u (some 2) + u (some 3)) :=
    gradeLimit_ge _ _ _ (by omega)
  let j : Fin (gradeSlots a.val b.val c.val) :=
    ⟨gradeLimit (a.val + b.val + c.val) - jdeg u, by dsimp [gradeSlots, a, b, c]; omega⟩
  have hgl143 : gradeLimit (a.val + b.val + c.val) ≤ 143 := gradeLimit_le_143 _
  have hjd : jdeg u ≤ gradeLimit (u (some 1) + u (some 2) + u (some 3)) := hf
  have hxlt : u none < abscissaWidth a.val b.val c.val j.val := by
    unfold abscissaWidth
    split_ifs with hc0
    · apply lt_min
      · dsimp only [firstW, j, a, b, c] at hc0 ⊢
        simp only [hc0, Nat.add_zero, Nat.mul_zero] at hjd hgl143 hw1 hidx hdif ⊢
        omega
      · have hw0' := hw0 hc0
        dsimp only [firstW0, j, a, b, c] at hc0 ⊢
        simp only [hc0, Nat.add_zero, Nat.mul_zero] at hjd hgl143 hw0' hidx hdif ⊢
        omega
    · dsimp only [firstW, j, a, b, c]; omega
  let x : Fin (abscissaWidth a.val b.val c.val j.val) := ⟨u none, hxlt⟩
  refine ⟨⟨c, b, a, j, x⟩, Subtype.ext ?_⟩
  ext k
  have hap := makeEx_apply x.val
    (gradeLimit (a.val + b.val + c.val) - j.val - (a.val + b.val + c.val)) a.val b.val c.val
  cases k with
  | none => exact hap.1
  | some i =>
    fin_cases i
    · change makeEx _ _ _ _ _ (some 0) = u (some 0)
      rw [hap.2.1]; dsimp only [a, b, c, j]; omega
    · exact hap.2.2.1
    · exact hap.2.2.2.1
    · exact hap.2.2.2.2

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]

private theorem sumRange_eq_fin (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range, sumRange_eq]

private def arithSum (f step len : ℕ) : ℕ :=
  len * f + step * (len * (len - 1) / 2)

private theorem sum_arith (f step len : ℕ) :
    (∑ j ∈ Finset.range len, (f + step * j)) = arithSum f step len := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_range_id, arithSum]

private theorem sum_min_arith (p q n : ℕ) :
    (∑ j ∈ Finset.range n, min (p + 133341 * j) (q + 133378 * j)) =
      let k := if p < q then 0 else min n ((p - q) / 37 + 1)
      arithSum q 133378 k + arithSum (p + 133341 * k) 133341 (n - k) := by
  dsimp only
  set k := if p < q then 0 else min n ((p - q) / 37 + 1)
  have hkn : k ≤ n := by
    dsimp only [k]
    split_ifs
    · exact Nat.zero_le _
    · exact min_le_left _ _
  have hsplit : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  congr 1
  · rw [← sum_arith]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hle : q + 133378 * j ≤ p + 133341 * j := by
      dsimp only [k] at hjk
      split_ifs at hjk with hpq
      · omega
      · have : j < (p - q) / 37 + 1 := lt_of_lt_of_le hjk (min_le_right _ _)
        omega
    exact min_eq_right hle
  · rw [← sum_arith]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n - k := Finset.mem_range.mp hj
    have hle : p + 133341 * (k + j) ≤ q + 133378 * (k + j) := by
      dsimp only [k] at hjn ⊢
      split_ifs at hjn ⊢ with hpq
      · omega
      · by_cases hnm : n ≤ (p - q) / 37 + 1
        · rw [min_eq_left hnm] at hjn
          omega
        · have hkmin : min n ((p - q) / 37 + 1) = (p - q) / 37 + 1 := min_eq_right (by omega)
          rw [hkmin]
          omega
    rw [min_eq_left hle]
    ring

private def splitK (a b : ℕ) : ℕ :=
  if firstW a b 0 < firstW0 a b then 0
  else min (gradeSlots a b 0) ((firstW a b 0 - firstW0 a b) / 37 + 1)

private def tripleCount (a b c : ℕ) : ℕ :=
  if c = 0 then
    arithSum (firstW0 a b) 133378 (splitK a b) +
      arithSum (firstW a b 0 + 133341 * splitK a b) 133341 (gradeSlots a b 0 - splitK a b)
  else
    arithSum (firstW a b c) 133341 (gradeSlots a b c)

private theorem sum_abscissaWidth (a b c : ℕ) :
    (∑ j : Fin (gradeSlots a b c), abscissaWidth a b c j) = tripleCount a b c := by
  rw [Fin.sum_univ_eq_sum_range (abscissaWidth a b c)]
  unfold abscissaWidth tripleCount
  split_ifs with hc0
  · subst hc0
    exact sum_min_arith (firstW a b 0) (firstW0 a b) (gradeSlots a b 0)
  · exact sum_arith (firstW a b c) 133341 (gradeSlots a b c)

private def rowCount (b c : ℕ) : ℕ :=
  sumRange (fun a => tripleCount a b c) (60 - 3 * c - 2 * b + 1)

private def sliceCount (c : ℕ) : ℕ :=
  sumRange (fun b => rowCount b c) ((60 - 3 * c) / 2 + 1)

private theorem slot_card : Fintype.card Slot = sumRange sliceCount 17 := by
  simp only [Slot, sliceCount, rowCount, Fintype.card_sigma, Fintype.card_fin, sumRange_eq_fin,
    sum_abscissaWidth]

private def totals : List ℕ :=
  [850758939407, 776431642970, 705309195647, 636596585562, 571283918686, 508560955336,
   449433562836, 393076140355, 340510449911, 290895396184, 245268769227, 202773845890,
   164464577602, 129468480042, 98855824595, 71739616296, 49210046641]

private theorem slice_value (i : Fin 17) : sliceCount i = totals[i.val]! := by
  fin_cases i <;> decide +kernel

private theorem totalCount : sumRange sliceCount 17 = 6484637947187 := by
  rw [sumRange_eq_fin]
  calc
    _ = ∑ c : Fin 17, totals[c.val]! := Finset.sum_congr rfl fun c _ => slice_value c
    _ = _ := by rw [← sumRange_eq_fin]; decide +kernel

theorem eligible_card : Nonempty (Eligible2270 ≃ Fin 6484637947187) := by
  let e : Slot ≃ Eligible2270 :=
    Equiv.ofBijective slotExponent ⟨slotExponent_injective, slotExponent_surjective⟩
  exact ⟨e.symm.trans ((Fintype.equivFin Slot).trans (finCongr (slot_card.trans totalCount)))⟩

private theorem independent_dp : LinearIndependent Geom (fun u : Eligible2270 => column2270 u.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c he i hi
  by_contra hn
  let F := s.filter (fun i => c i ≠ 0)
  have hF : F.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  obtain ⟨j, hj, hm⟩ := F.exists_max_image (fun u => jidx u.val) hF
  have hj' := Finset.mem_filter.mp hj
  have hcoeff := congrArg (fun p : DP => p.coeff j.val) he
  change (∑ i ∈ s, c i • column2270 i.val).coeff j.val = (0 : DP).coeff j.val at hcoeff
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
    Finset.sum_eq_single_of_mem j hj'.1] at hcoeff
  · rw [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
    exact (mul_ne_zero hj'.2 (column2270_coeff j.val)) hcoeff
  · intro k hk hkj
    rw [MvPolynomial.coeff_smul]
    by_cases hc : c k = 0
    · simp [hc]
    · have hne : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
      have hi := hm k (Finset.mem_filter.mpr ⟨hk, hc⟩)
      simp [column2270_lower k.val j.val hne hi]

private def source2270 : Submodule Geom DP :=
  Submodule.span Geom (Set.range fun u : Eligible2270 => column2270 u.val)

private theorem source2270_le_wide : source2270 ≤ wideSpace2270 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  exact column2270_wide u.property

private theorem dim_source2270 : Module.finrank Geom source2270 = 6484637947187 := by
  classical
  obtain ⟨e⟩ := eligible_card
  let _ : Fintype Eligible2270 := Fintype.ofEquiv _ e.symm
  rw [source2270, finrank_span_eq_card independent_dp, Fintype.card_congr e, Fintype.card_fin]

private theorem source2270_zero_top_weight70 (Q : source2270)
    (hz : ∀ v ∈ Q.val.support, v (some 3) = 0) :
    differentialWeightedDegree 133378 Q.val ≤ 19233500 := by
  classical
  obtain ⟨f, hf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp Q.property
  have hzero_coeff : ∀ u ∈ f.support, u.val (some 3) = 0 := by
    by_contra h
    push_neg at h
    let F := f.support.filter fun u => 0 < u.val (some 3)
    have hF : F.Nonempty := by
      obtain ⟨u, hu, hne⟩ := h
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, Nat.pos_of_ne_zero hne⟩⟩
    obtain ⟨j, hj, hm⟩ := F.exists_max_image (fun u => jidx u.val) hF
    have hj' := Finset.mem_filter.mp hj
    have hcoeff : Q.val.coeff j.val = f j * (column2270 j.val).coeff j.val := by
      rw [← hf, Finsupp.sum, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem j hj'.1]
      · rw [MvPolynomial.coeff_smul, smul_eq_mul]
      · intro k hk hkj
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hk3 : k.val (some 3) = 0
        · have hc0 : (column2270 k.val).coeff j.val = 0 := by
            apply MvPolynomial.notMem_support_iff.mp
            intro hmem
            have hv0 := (column2270_zero_top k.property hk3 j.val hmem).1
            omega
          rw [hc0, mul_zero]
        · have hkF : k ∈ F := Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hk3⟩
          have hne : j.val ≠ k.val := fun he => hkj (Subtype.ext he.symm)
          rw [column2270_lower k.val j.val hne (hm k hkF), mul_zero]
    have hqne : Q.val.coeff j.val ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hj'.1) (column2270_coeff j.val)
    have h3 := hz j.val (MvPolynomial.mem_support_iff.mpr hqne)
    omega
  rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  intro v hv
  rw [← hf, Finsupp.sum] at hv
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hv)
  have hvu' : v ∈ (column2270 u.val).support := MvPolynomial.support_smul hvu
  exact (column2270_zero_top u.property (hzero_coeff u hu) v hvu').2

private theorem source2270_eval (Q : source2270) (S : Polynomial Geom) (hs : S.natDegree ≤ 133341) :
    (differentialSpecialization (Q.val : DP) S).natDegree ≤ 107 * 179701 - 1 := by
  change (differentialSpecializationHom S Q.val).natDegree ≤ _
  let f := (differentialSpecializationHom (d := 3) S).toLinearMap
  change (f Q.val).natDegree ≤ _
  have hq : Q.val ∈ Submodule.span Geom (Set.range fun u : Eligible2270 => column2270 u.val) := Q.property
  refine Submodule.span_induction (p := fun p _ => (f p).natDegree ≤ 107 * 179701 - 1) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨u, rfl⟩
    exact column2270_eval_degree S u.property hs
  · rw [map_zero]; simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact (Polynomial.natDegree_add_le (f a) (f b)).trans (max_le ha hb)
  · intro a p _ hp
    rw [map_smul]
    exact (Polynomial.natDegree_smul_le _ _).trans hp

private def row2270 (w : I → K) (i : I) : source2270 →ₗ[Geom] LocalPolynomial Geom 3 :=
  (localConstraintAt 107 (embed (node i)) (embed (w i))).domRestrict _

private theorem row2270_rank (w : I → K) (i : I) :
    Module.finrank Geom (LinearMap.range (row2270 w i)) ≤ 24736787 := by
  let _ : Module.Finite Geom wideSpace2270 := finiteWide2270
  let L := wideLocal2270 (embed (node i)) (embed (w i))
  have hle : LinearMap.range (row2270 w i) ≤ LinearMap.range L := by
    rintro _ ⟨Q, rfl⟩
    exact ⟨⟨Q.val, source2270_le_wide Q.property⟩, rfl⟩
  have hfin : Module.finrank Geom (LinearMap.range (row2270 w i)) ≤
      Module.finrank Geom (LinearMap.range L) := Submodule.finrank_mono hle
  exact hfin.trans (per_position_2270 (embed (node i)) (embed (w i)))

private theorem exists_local2270 (w : I → K) :
    ∃ Q : source2270, Q ≠ 0 ∧ ∀ i, row2270 w i Q = 0 := by
  have hr : (∑ i, Module.finrank Geom (LinearMap.range (row2270 w i))) ≤ 262144 * 24736787 := calc
    _ ≤ ∑ _ : I, (24736787 : ℕ) := Finset.sum_le_sum fun i _ => row2270_rank w i
    _ = _ := by simp
  have hroom : 262144 * 24736787 < Module.finrank Geom source2270 := by
    rw [dim_source2270]
    decide
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (row2270 w) (hr.trans_lt hroom)

theorem exists_anchor (w : I → K) :
    ∃ P : Row 4, P ≠ 0 ∧ InBox (shape P) ⟨143, 60, 16⟩ ∧ A6966LowBase.ActiveFits P 179 ∧
      differentialWeightedDegree 133378 ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm P) ≤
        anchorCutoff73 ∧
      differentialWeightedDegree 133341 ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm P) ≤
        107 * 179701 - 1 + 60 ∧
      ((shape P).t = 0 →
        differentialWeightedDegree 133378 ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm P) ≤
          19233500) ∧
      ∀ (S : Polynomial K) (T : Finset I), S.natDegree ≤ 133341 → 179701 ≤ T.card →
        (∀ i ∈ T, S.eval (node i) = w i) → atJet P (extend S) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local2270 w
  let V : wideSpace2270 := ⟨Q.val, source2270_le_wide Q.property⟩
  let P : Row 4 := MvPolynomial.optionEquivRight Geom (Fin 4) Q.val
  have hP : P ≠ 0 := by
    intro h
    exact hQ (Subtype.ext ((MvPolynomial.optionEquivRight Geom (Fin 4)).injective
      (h.trans (map_zero _).symm)))
  refine ⟨P, hP, shape_bound_2270 V, active_bound_2270 V, ?_, ?_, ?_, ?_⟩
  · simpa only [P, AlgEquiv.symm_apply_apply] using rawWeight_2270 V
  · simpa only [P, AlgEquiv.symm_apply_apply] using rawWeight53_2270 V
  · intro ht0
    rw [show (MvPolynomial.optionEquivRight Geom (Fin 4)).symm P = Q.val from
      AlgEquiv.symm_apply_apply _ _]
    apply source2270_zero_top_weight70 Q
    intro v hv
    have hcoeff : (P.coeff v.some).coeff (v none) ≠ 0 := by
      have h1 := MvPolynomial.mem_support_iff.mp hv
      rw [show Q.val = (MvPolynomial.optionEquivRight Geom (Fin 4)).symm P from
        (AlgEquiv.symm_apply_apply _ _).symm] at h1
      rwa [← K1_13_1.coeff_flatten, Finsupp.optionElim_some]
    have hms : v.some ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 => by
      rw [h0, Polynomial.coeff_zero] at hcoeff; exact hcoeff rfl
    have hle : v.some 3 ≤ P.degreeOf 3 := MvPolynomial.monomial_le_degreeOf 3 hms
    change P.degreeOf 3 = 0 at ht0
    change v.some 3 = 0
    omega
  · intro S T hd hT hits
    rw [atJet_unflatten]
    have hS : (extend S).natDegree ≤ 133341 := Polynomial.natDegree_map_le.trans hd
    have hdeg := (source2270_eval Q (extend S) hS).trans_lt (by decide : 107 * 179701 - 1 < 107 * 179701)
    have heval (i : I) (hi : i ∈ T) : (extend S).eval (embed (node i)) = embed (w i) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, hits i hi]
    exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
      (fun i => embed (node i)) T 107 179701
      ((RingHom.injective embed).comp node.injective).injOn hT
      (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
        Q.val (extend S) (embed (node i)) (embed (w i)) (heval i hi) (hloc i)) hdeg

theorem anchor_of_family {cap u del Γ} (M : P1.ModelAt cap u del) (F : P1.FamilyAt 179701 M Γ)
    (hi : M.overhead ≤ 2270) :
    ∃ P : Row 4, P ≠ 0 ∧ InBox (shape P) ⟨143, 60, 16⟩ ∧ A6966LowBase.ActiveFits P 179 ∧
      Low6969Prices.TrueWeightLE P anchorCutoff73 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (133341 - i.val) * a) ≤
        107 * 179701 - 1 + 60) ∧
      ((shape P).t = 0 → Low6969Prices.TrueWeightLE P Low6969Prices.anchorCutoff) ∧
      ∀ γ ∈ Γ, atJet P (extend (F.scalar γ)) = 0 := by
  obtain ⟨P, nz, box, active, weight, weight53, weight0, zero⟩ := exists_anchor M.word
  refine ⟨P, nz, box, active, ?_, ?_, ?_, ?_⟩
  · apply (LowProfile6969.trueWeight_iff P).mpr
    rw [← LowProfile6969.differentialWeight_eq, ← PolynomialDifferential.differentialWeightedDegree]
    exact weight
  · intro m hm
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : JetVariable 3 →₀ ℕ := m.optionElim d
    have hu : u ∈ ((MvPolynomial.optionEquivRight Geom (Fin 4)).symm P).support := by
      rw [MvPolynomial.mem_support_iff, K1_13_1.coeff_flatten]
      simpa [u] using hdc
    have hle := (Finset.le_sup hu).trans weight53
    have hwu : u.weight (differentialWeight 133341) = d + m.sum (fun i a => (133341 - i.val) * a) := by
      have he : differentialWeight (d := 3) 133341 = fun v => v.elim 1 (fun i => 133341 - i.val) := by
        funext v; cases v <;> rfl
      dsimp only [u]
      rw [he, Finsupp.weight_optionElim, one_mul]
      simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
    rwa [hwu] at hle
  · intro ht0
    apply (LowProfile6969.trueWeight_iff P).mpr
    rw [← LowProfile6969.differentialWeight_eq, ← PolynomialDifferential.differentialWeightedDegree]
    exact weight0 ht0
  · intro γ hγ
    let mark := F.mark γ hγ
    have degree : (F.scalar γ).natDegree ≤ 133341 := by
      rcases mark.scalar_degree with z | h
      · simp [z]
      · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
        omega
    exact zero _ mark.bad.support degree mark.bad.agreement mark.scalar_hits

end
end Koala6973.Low2270Anchor
