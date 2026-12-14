import ProximityPrize.SubmissionLower.Rank92
import ProximityPrize.SubmissionLower.Jet4_Anchor70
import ProximityPrize.SubmissionLower.Jet4_PrimaryBank
import ProximityPrize.SubmissionLower.Jet4_HasseOrder
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import ProximityPrize.SubmissionLower.Jet4_TaylorChart5
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970ExpandedHceilH2307Actual

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`), PR #714 `69.78` Wrapper, & Anchor Regularity (`Jet4_Step1Cut`)

Module Group 4, File 1 (`Koala6978.Jet4.Descent`).

Provides:
1. `anchor70_exists_xdeg`: `m_anc = 70` anchor in `Row5` with explicit `x`-degree cap
   `(P.coeff m).natDegree ≤ 12575640` (reusing `Jet4_NodeRank`, zero Group 1 edits).
2. `PR714_78` bank wrapper from unmodified `ExpandedWidePrimary6970.primary_family 179613 133438`,
   yielding `exists_pr714_cut40` (`OrderAt ≥ 41`, `Box₄(4024, 1679, 500)`, `deg_x ≤ 538955999`)
   and `exists_bank4_cut31` (`bank4ContactSpace Γ s 32 ≠ ⊥`).
3. Algebraic-closure bridges (`GeoJets5Alg`, `GeoJets4Alg`), unconditional non-divisibility
   `row4ToAlg5_not_mem_span_of_deg4_pos`, and cylinder-height exclusion
   `ht_comap_lt_of_regularAt5` (`RegularAt5 f S` forbids `P = (P ∩ GeoJets4Alg)[y₄]`).
4. `step1_bezout_5D`: cutting any `f : Row5` (`1 ≤ f.degreeOf 4`) by `Q₁ : Row 4`
   (`Q₁ ≠ 0`, `OrderAt ≥ 41`) into prime 3-folds `V ⊂ 𝔸⁵` (`ht V = 2`, `dim V = 3`)
   with `∑_V cycleLength · affineDegree V ≤ f.totalDegree * 4024`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `anchor70_exists_xdeg` (with explicit `x`-degree bound `≤ 12,575,640`) -/

section Anchor70XDeg

open Koala6978.Jet4.NodeRank

private def aCut70List' : List ℕ :=
  [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 62, 60, 57, 56, 55,
   54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
   38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 25, 24,
   23, 22, 21, 20, 20, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12,
   11, 11, 10,  9,  9,  8,  8,  7,  7,  6,  6,  6,  5,  5,  4,  4,
    4,  3,  3,  3,  2,  2,  2,  2,  1,  1,  1,  1,  1,  1]

private def aCut70' (s : ℕ) : ℕ := aCut70List'.getD s 0

private def anchorDimCheck24' : ℤ :=
  fsum (fun s =>
    24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * flayerCard5 s 47 10 + flayerIdx24 s 47 10) 0 94

private def anchorRankCheck24' : ℤ :=
  fsum (fun s => frowSum24 70 47 10 (min s 47) s (aCut70' s)) 0 94

private theorem anchorDimCheck24'_ge : (24 * 4944690945281 : ℤ) ≤ anchorDimCheck24' := by
  decide +kernel

private theorem anchorRankCheck24'_le : anchorRankCheck24' ≤ 24 * 18840929 := by
  decide +kernel

private theorem anchorRoom' : 262144 * 18840929 < 4944690945281 := by
  decide

end Anchor70XDeg

section Anchor70XDegProof

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open Koala6978.Jet4 Koala6978.Jet4.NodeRank
open scoped BigOperators

private abbrev anchorSpace70' : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179613 133438 93 47 10

private instance instFiniteAnchorSpace70' : Module.Finite K1_13.Geom anchorSpace70' :=
  eulerSpace5_finite 70 179613 133438 93 47 10 (by decide)

private theorem finrank_anchorSpace70'_ge :
    4944690945281 ≤ Module.finrank K1_13.Geom anchorSpace70' := by
  have h1 := finrank_eulerSpace5_ge 70 179613 133438 93 47 10 (by decide)
  have heq : anchorDimCheck24' =
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) := by
    unfold anchorDimCheck24'
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 4944690945281 : ℤ) ≤
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179613 : ℤ) - 133438 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) :=
    heq ▸ anchorDimCheck24'_ge
  have h3 : (24 * 4944690945281 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace70' : ℤ) :=
    h2.trans h1
  omega

private def anchorRow70' (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace70' →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 70 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace70'

private theorem anchorRow70'_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i)) ≤ 18840929 := by
  have h1 := euler_node_rank_le_5 70 179613 133438 93 47 10 (by decide) aCut70'
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchorRankCheck24' =
      ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70' s) := by
    unfold anchorRankCheck24'
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70' s) ≤ 24 * 18840929 :=
    heq ▸ anchorRankCheck24'_le
  have h3 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i)) : ℤ) ≤ 24 * 18840929 :=
    h1.trans h2
  omega

private theorem exists_local70' (w : K1.I → K1.K) :
    ∃ Q : anchorSpace70', Q ≠ 0 ∧ ∀ i : K1.I, anchorRow70' w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i))) ≤
      262144 * 18840929 := calc
    _ ≤ ∑ _ : K1.I, (18840929 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow70'_rank w i
    _ = 262144 * 18840929 := by simp
  have hroom : 262144 * 18840929 < Module.finrank K1_13.Geom anchorSpace70' :=
    anchorRoom'.trans_le finrank_anchorSpace70'_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow70' w) (hr.trans_lt hroom)

private theorem coeff_flatten5' (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 70` anchor with explicit `x`-degree cap `(P.coeff m).natDegree ≤ 12575640`. -/
theorem anchor70_exists_xdeg {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 93 ∧ K1_13.indexDegree P ≤ 47 ∧
      P.degreeOf 4 ≤ 10 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ 12575640) ∧
      ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local70' w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := by
    intro h
    exact hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
      (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 93 ∧ m.sum (fun i a => i.val * a) ≤ 47 ∧ m 4 ≤ 10 ∧
        (P.coeff m).natDegree ≤ 12575640 := by
    intro m hm_supp
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : SourceExp5 := m.optionElim d
    have hu : u ∈ Q.val.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcf := coeff_flatten5' P m d
      rw [show (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P = Q.val from
        AlgEquiv.symm_apply_apply _ _] at hcf
      rw [hcf]
      exact hdc
    have helig : BoxEligible5 93 47 10 u := (Q.property hu).1
    have hwt : u.weight (differentialWeight (d := 4) 133438) < 70 * 179613 := (Q.property hu).2
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    have hd_le : d ≤ u.weight (differentialWeight (d := 4) 133438) := by
      have hnone : u none = d := by simp [u]
      have hsingle : u none * differentialWeight (d := 4) 133438 none ≤
          u.weight (differentialWeight (d := 4) 133438) := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · exact Finset.single_le_sum (f := fun x => u x * differentialWeight (d := 4) 133438 x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ none)
        · intro x; simp
      have hdw : differentialWeight (d := 4) 133438 none = 1 := rfl
      rw [hnone, hdw, mul_one] at hsingle
      exact hsingle
    refine ⟨hdeg_eq ▸ helig.1, hidx_eq ▸ helig.2.1, h4_eq ▸ helig.2.2, ?_⟩
    exact (hd_le.trans hwt.le).trans (by decide)
  have htot : P.totalDegree ≤ 93 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).1
  have hidx : K1_13.indexDegree P ≤ 47 := by
    rw [K1_13.indexDegree, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).2.1
  have hdeg4 : P.degreeOf 4 ≤ 10 := by
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).2.2.1
  have hxdeg : ∀ m ∈ P.support, (P.coeff m).natDegree ≤ 12575640 :=
    fun m hm_supp => (hmem_box m hm_supp).2.2.2
  refine ⟨P, hP, htot, hidx, hdeg4, hxdeg, ?_⟩
  intro γ hγ
  rw [atJet_unflatten5]
  obtain ⟨T, hTcard, hThits⟩ := hm.hits γ hγ
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133438 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 70 * 179613 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133438 Q.val ≤ 70 * 179613 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133438) < 70 * 179613 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 70 179613
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end
end Anchor70XDegProof

/-! ## Section 2: Unmodified PR #714 Bank at `A = 179,652`, `D = 133,458` + `exists_bank4_cut31` -/

section PR714AndBank4

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open Koala6978.Jet4
open ProximityPrize.Benchmark
open scoped BigOperators

abbrev pr714Cutoff78 : ℕ := 3000 * agreement6978 - 1
abbrev pr714Width78 : ℕ := agreement6978 - bankDegree6978 + 3
abbrev pr714SymCount : ℕ := 427286700047
abbrev pr714LayerNeed78 : ℕ := 16738496304722
abbrev pr714SourceRank78 : ℕ := ExpandedWidePrimary6970.sourceRank agreement6978 bankDegree6978

def PR714TrueWeight78 (P : Row 4) (T : ℕ) : Prop :=
  ExpandedPrimary6970.TrueWeightLE bankDegree6978 P T

def PR714RequiredOrder78 (T : ℕ) : ℕ :=
  (pr714Cutoff78 - T) / pr714Width78 + 1

def PR714BankRow78 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ PR714TrueWeight78 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

def PR714PrimaryRank78 (w : I → K) : Prop :=
  ∃ e : Fin pr714SourceRank78 → Row 4, LinearIndependent Geom e ∧
    ∀ i, PR714BankRow78 w pr714Cutoff78 (e i)

theorem pr714_primary_rank_78 (w : I → K) : PR714PrimaryRank78 w :=
  ExpandedWidePrimary6970.primary_family agreement6978 bankDegree6978
    (by decide) (by decide) (by decide) w le_rfl

theorem pr714_sourceRank_ge : 773276589922150222 ≤ pr714SourceRank78 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 773276589922150222 ≤
    (3000 * 179613 * 427286700047 + 528262870825850 - 133438 * 1015009542543574) - 262144 * R
  omega

theorem pr714_ceil_gt : pr714Width78 * (pr714LayerNeed78 - 1) < pr714SourceRank78 := by
  have h := pr714_sourceRank_ge
  change 46178 * (16738496304722 - 1) < pr714SourceRank78
  omega

private def Bounded78 (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + pr714Width78 * j

private theorem bounded78_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded78 F a) (hG : Bounded78 G b) : Bounded78 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded78_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded78 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded78_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded78 (f i) (b i)) :
    Bounded78 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded78_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded78_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded78_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded78 f b) (n : ℕ) : Bounded78 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded78_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded78_mul ih hf

private theorem line_degree_78 (P : Row 4) (S U : Polynomial Geom) (T : ℕ)
    (hP : PR714TrueWeight78 P T) (hS : S.natDegree ≤ bankDegree6978)
    (hU : U.natDegree ≤ agreement6978 + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + pr714Width78 * j := by
  let b (i : Fin 4) : ℕ := bankDegree6978 - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded78 (F i) (b i) := by
    intro k
    have hs : (K1_13.jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + pr714Width78 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ bankDegree6978 := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement6978 + 3 = pr714Width78 + bankDegree6978 := by decide
      change agreement6978 + 3 - i.val ≤ (bankDegree6978 - i.val) + pr714Width78
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm pr714Width78]
    change ((Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + pr714Width78 * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded78_mul (bounded78_C (P.coeff m) le_rfl)
    (bounded78_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded78_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

private def locator78 (x : I → Geom) (A : Finset I) : Polynomial Geom :=
  ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))

private theorem locator78_monic (x : I → Geom) (A : Finset I) : (locator78 x A).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private theorem locator78_natDegree (x : I → Geom) (A : Finset I) :
    (locator78 x A).natDegree = A.card := by
  classical
  unfold locator78
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

private theorem locator78_eval_zero (x : I → Geom) (A : Finset I) (i : I) (hi : i ∈ A) :
    (locator78 x A).eval (x i) = 0 := by
  unfold locator78
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

theorem pr714_order_of_contact_78 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ pr714Cutoff78)
    (hw : PR714TrueWeight78 P T) (hc : Contact w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6978)
    {H : Finset I} (hH : agreement6978 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (PR714RequiredOrder78 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator78 x A) (locator78_monic x A).ne_zero
  intro V hV j hj
  let L := locator78 x A
  let U := L * V
  have hU : U.natDegree ≤ agreement6978 + 3 :=
    natDegree_mul_le.trans (by rw [locator78_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 3000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator78_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hj' : j ≤ (pr714Cutoff78 - T) / pr714Width78 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (pr714Cutoff78 - T) pr714Width78
  rw [Nat.mul_comm _ pr714Width78] at hq
  have hjle : T + pr714Width78 * j ≤ pr714Cutoff78 := by
    calc
      T + pr714Width78 * j ≤ T + pr714Width78 * ((pr714Cutoff78 - T) / pr714Width78) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left pr714Width78 hj') T
      _ ≤ T + (pr714Cutoff78 - T) := Nat.add_le_add_left hq T
      _ = pr714Cutoff78 := Nat.add_sub_of_le hT
  have hb := (line_degree_78 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree

private def jetWeight78 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree6978 - i.val) * a)

private def jetEval78 (S : Polynomial Geom) : Row 4 →ₗ[Geom] Polynomial Geom where
  toFun P := atJet P S
  map_add' P Q := map_add (MvPolynomial.eval (K1_13.jet S)) P Q
  map_smul' c P := by
    change MvPolynomial.eval (K1_13.jet S) (c • P) = c • MvPolynomial.eval (K1_13.jet S) P
    have hsmul : (c • P : Row 4) = MvPolynomial.C (Polynomial.C c) * P := by
      ext m k
      simp [MvPolynomial.coeff_C_mul]
    rw [hsmul, map_mul, MvPolynomial.eval_C]
    ext k
    simp

private theorem jetEval78_apply (S : Polynomial Geom) (P : Row 4) :
    jetEval78 S P = atJet P S := rfl

private theorem dvd_smul_poly78 (p q : Polynomial Geom) (c : Geom) (h : p ∣ q) :
    p ∣ c • q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨c • r, (Algebra.mul_smul_comm c p r).symm⟩

private theorem bankRow78_iff {w : I → K} {T : ℕ} {P : Row 4} :
    PR714BankRow78 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [PR714BankRow78, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, PR714TrueWeight78,
    ExpandedPrimary6970.JetsBounded, ExpandedPrimary6970.TrueWeightLE, jetWeight78]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub78 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | PR714BankRow78 w T P}
  zero_mem' := by
    apply bankRow78_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow78_iff.mp hQ
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight78 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight78 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval78_apply, map_add, jetEval78_apply, jetEval78_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval78 S (c • P) = c • jetEval78 S P := (jetEval78 S).map_smul c P
      rw [jetEval78_apply, jetEval78_apply] at h
      rw [h]
      exact dvd_smul_poly78 _ _ c (hp i S hS)

private def wideCoeffArray78 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank78 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub78 w T) := by
  classical
  let f : bankSub78 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray78 T).comp (bankSub78 w T).subtype
  have hzero (Q : bankSub78 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change PR714BankRow78 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private def linearFactor78 (x : Geom) : Polynomial Geom :=
  Polynomial.X - Polynomial.C x

private theorem linearFactor78_ne (x : Geom) : linearFactor78 x ≠ 0 :=
  (Polynomial.monic_X_sub_C x).ne_zero

private theorem linearFactor78_degree (x : Geom) : (linearFactor78 x).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C x

private theorem support_linear_mul78 (x : Geom) (P : Row 4) :
    (MvPolynomial.C (linearFactor78 x) * P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
    linearFactor78_ne x, false_or]

private def symbolLinear78 (x : Geom) : Row 4 →ₗ[Geom] Symbol where
  toFun := symbolAt x
  map_add' := map_add (symbolAt x)
  map_smul' c P := by
    change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
      c • MvPolynomial.map (Polynomial.evalRingHom x) P
    ext m
    simp [MvPolynomial.coeff_map, Polynomial.eval_smul]

private theorem divide_specialization78 (P : Row 4) (x : Geom) (h : symbolAt x P = 0) :
    ∃ Q : Row 4, MvPolynomial.C (linearFactor78 x) * Q = P := by
  have hdvd (m : JetExp) : linearFactor78 x ∣ P.coeff m := by
    rw [linearFactor78, Polynomial.dvd_iff_isRoot]
    have hm := congrArg (fun R : Symbol => R.coeff m) h
    simpa [symbolAt, MvPolynomial.coeff_map] using hm
  choose q hq using hdvd
  let Q : Row 4 := ∑ m ∈ P.support, MvPolynomial.monomial m (q m)
  refine ⟨Q, ?_⟩
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_C_mul]
  change linearFactor78 x * (∑ n ∈ P.support, MvPolynomial.monomial n (q n)).coeff m = P.coeff m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp [hq m]
    · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
    · intro h'; exact (h' hm).elim
  · rw [Finset.sum_eq_zero (fun n hn => by
      have hnm : n ≠ m := fun e => hm (e ▸ hn)
      simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

private def bankEval78 (w : I → K) (x : Geom) (T : ℕ) : bankSub78 w T →ₗ[Geom] Symbol :=
  (symbolLinear78 x).comp (bankSub78 w T).subtype

private theorem mul_cutoff_iff_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    PR714BankRow78 w (T + 1) (MvPolynomial.C (linearFactor78 x) * P) ↔ PR714BankRow78 w T P := by
  rw [bankRow78_iff, bankRow78_iff, support_linear_mul78]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor78_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor78_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'; intro i
    apply forall_congr'; intro S
    apply forall_congr'; intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor78 (embed (node i))) (linearFactor78 x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor78 (embed (node i)) ^ m) (linearFactor78 x) := hc.pow_left
    exact hd.dvd_mul_left_iff

private theorem zero_cutoff_kernel_78 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval78 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization78 P.val x hP
  have hp : PR714TrueWeight78 P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul78]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor78_ne x) hnz,
    linearFactor78_degree] at h
  omega

private theorem kernel_finrank_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval78 w x (T + 1))) =
      Module.finrank Geom (bankSub78 w T) := by
  let mulL : bankSub78 w T →ₗ[Geom] bankSub78 w (T + 1) :=
    { toFun := fun P => ⟨MvPolynomial.C (linearFactor78 x) * P.val,
        (mul_cutoff_iff_78 w x hx T P.val).mpr P.property⟩
      map_add' := fun P Q => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c P => Subtype.ext
        ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor78 x))).map_smul c P.val) }
  have hker_mem (P : bankSub78 w T) : mulL P ∈ LinearMap.ker (bankEval78 w x (T + 1)) := by
    rw [LinearMap.mem_ker]
    have hstep : bankEval78 w x (T + 1) (mulL P) =
        symbolAt x (MvPolynomial.C (linearFactor78 x) * P.val) := rfl
    rw [hstep]
    have h0 : symbolAt x (MvPolynomial.C (linearFactor78 x)) = 0 := by
      simp only [symbolAt, linearFactor78, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    rw [RingHom.map_mul, h0, zero_mul]
  let L : bankSub78 w T →ₗ[Geom] (LinearMap.ker (bankEval78 w x (T + 1))) :=
    LinearMap.codRestrict _ mulL hker_mem
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor78 x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor78_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval78 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor78 x) * P.val =
        MvPolynomial.C (linearFactor78 x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization78 P.val.val x h
      have hmem : PR714BankRow78 w (T + 1) (MvPolynomial.C (linearFactor78 x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_78 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem pr714_symbol_families_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, pr714SourceRank78 ≤ ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T ∧
      ∀ T ≤ pr714Cutoff78, ∃ e : Fin (r T) → Row 4,
        (∀ i, PR714BankRow78 w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval78 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub78 w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub78 w 0) (V₂ := Symbol) (bankEval78 w x 0)
        rw [zero_cutoff_kernel_78, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub78 w (T + 1)) (V₂ := Symbol) (bankEval78 w x (T + 1))
        rw [kernel_finrank_78 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := pr714_primary_rank_78 w
    have hi : LinearIndependent Geom
        (fun i => (⟨e i, hmem i⟩ : bankSub78 w pr714Cutoff78)) :=
      LinearIndependent.of_comp (bankSub78 w pr714Cutoff78).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval78 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval78 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem exists_fresh_geom : ∃ x : Geom, ∀ i : I, x ≠ embed (node i) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  refine ⟨x, fun i h => hx ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩

/-- Unconditional existence of a nonzero PR #714 polynomial `Q : Row 4` vanishing to order `≥ 40`
    along all `γ ∈ Γ`, with `InBox (4024, 1679, 500)` and `x`-degree `≤ 538,955,999`. -/
theorem exists_pr714_cut40 {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ Q : Row 4, Q ≠ 0 ∧ InBox (shape Q) ExpandedPrimary6970.primaryBox ∧
      (∀ m ∈ Q.support, (Q.coeff m).natDegree ≤ pr714Cutoff78) ∧
      ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) 40 := by
  classical
  obtain ⟨x, hx⟩ := exists_fresh_geom
  obtain ⟨r, hr, hfam⟩ := pr714_symbol_families_78 w x hx
  have hr_le (T : ℕ) (hT : T ≤ pr714Cutoff78) : r T ≤ pr714SymCount := by
    obtain ⟨e, he, hli⟩ := hfam T hT
    let amb : Submodule Geom Symbol :=
      MvPolynomial.restrictSupport Geom (ExpandedColumns6970.jetColumns : Set JetExp)
    have _ : Module.Finite Geom amb :=
      MvPolynomial.restrictSupport_finite (ExpandedColumns6970.jetColumns.finite_toSet)
    let _ : Fintype (ExpandedColumns6970.jetColumns : Set JetExp) :=
      ExpandedColumns6970.jetColumns.finite_toSet.fintype
    have hfr : Module.finrank Geom amb = pr714SymCount := by
      unfold amb
      rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport Geom _)]
      rw [← Set.toFinset_card _]
      have heq : (ExpandedColumns6970.jetColumns : Set JetExp).toFinset =
          ExpandedColumns6970.jetColumns := by
        ext e; simp
      rw [heq, ExpandedShape6970.jet_count]
    let u (i : Fin (r T)) : amb := ⟨symbolAt x (e i), by
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      have hm_fin : m ∈ (symbolAt x (e i)).support := Finset.mem_coe.mp hm
      have hm' : m ∈ (e i).support := by
        rw [MvPolynomial.mem_support_iff] at hm_fin ⊢
        intro h0
        apply hm_fin
        simp [symbolAt, MvPolynomial.coeff_map, h0]
      have hjets := (he i).2.2.1 m hm'
      simpa only [ExpandedColumns6970.jetColumns, Set.Finite.mem_toFinset, Finset.mem_coe] using hjets⟩
    have hu : LinearIndependent Geom u := hli.of_comp amb.subtype
    have hc := hu.fintype_card_le_finrank
    rw [Fintype.card_fin, hfr] at hc
    exact hc
  -- Threshold: T ≤ 537038057 gives PR714RequiredOrder78 T ≥ 40
  have hex : ∃ T ∈ Finset.range (pr714Cutoff78 + 1), T ≤ 537038057 ∧ 0 < r T := by
    by_contra hnone
    push Not at hnone
    have hsplit : ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T ≤
        ∑ T ∈ Finset.Ico 537038058 (pr714Cutoff78 + 1), pr714SymCount := by
      have hsub : (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T) ⊆
          Finset.Ico 537038058 (pr714Cutoff78 + 1) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_Ico]
        have hlt := Finset.mem_range.mp hT.1
        have hnot := hnone T hT.1
        have hgt : 537038057 < T := by
          by_contra hle; exact Nat.not_lt_of_ge (hnot (Nat.le_of_not_lt hle)) hT.2
        exact ⟨by omega, hlt⟩
      calc
        ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T
          = ∑ T ∈ (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T), r T := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun T _ => ?_
              split_ifs with h
              · rfl
              · omega
        _ ≤ ∑ T ∈ (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T), pr714SymCount :=
              Finset.sum_le_sum fun T hT =>
                hr_le T (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hT).1))
        _ ≤ ∑ T ∈ Finset.Ico 537038058 (pr714Cutoff78 + 1), pr714SymCount :=
              Finset.sum_le_sum_of_subset hsub
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsplit
    have hlow := pr714_sourceRank_ge
    have hlt : (pr714Cutoff78 + 1 - 537038058) * pr714SymCount < 773276589922150222 := by decide
    omega
  obtain ⟨T, hTrange, hTsmall, hrpos⟩ := hex
  have hTle : T ≤ pr714Cutoff78 := Nat.le_of_lt_succ (Finset.mem_range.mp hTrange)
  obtain ⟨e, he, hli⟩ := hfam T hTle
  let i0 : Fin (r T) := ⟨0, hrpos⟩
  let Q : Row 4 := e i0
  have hQne : Q ≠ 0 := by
    intro h0
    apply hli.ne_zero i0
    change symbolAt x Q = 0
    rw [h0, map_zero]
  have hQbank := he i0
  have hord_ge : 40 ≤ PR714RequiredOrder78 T := by
    unfold PR714RequiredOrder78 pr714Cutoff78 pr714Width78 agreement6978 bankDegree6978
    omega
  refine ⟨Q, hQne, hQbank.1, ?_, ?_⟩
  · intro m hm_supp
    have htw := hQbank.2.1 m hm_supp
    have hle : (Q.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans htw
    exact hle.trans hTle
  · intro γ hγ
    obtain ⟨H, hHcard, hHhits⟩ := hm.hits γ hγ
    have hord := pr714_order_of_contact_78 w Q hTle hQbank.2.1 hQbank.2.2.2
      (S := extend (s γ))
      (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hHcard
      (fun i hi => by
        change (Polynomial.map embed (s γ)).eval (embed (node i)) = embed (w i)
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hHhits i hi])
    intro m hm_supp
    exact hord_ge.trans (hord m hm_supp)

/-- Unconditional existence of a nonzero `bank4` polynomial `Q ∈ bank4ContactSpace Γ s 31`. -/
theorem exists_bank4_cut31 {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ Q : GeoJets5, Q ≠ 0 ∧ Q ∈ bank4ContactSpace Γ s 31 := by
  have hsum := bank4_layer_sum hm
  have hfin_amb : Module.Finite K1_13_6.GenericField bank4AmbientSpace := by
    have hset : Box5Support 1350 720 180 =
        (Koala6978.Jet4.NodeRank.box5SymFinset 1350 720 180 : Set (Fin 5 →₀ ℕ)) := by
      ext u
      simp only [Box5Support, Set.mem_ofPred_eq, Finset.mem_coe,
        Koala6978.Jet4.NodeRank.mem_box5SymFinset]
      have h1 : u.sum (fun _ a => a) = u.weight Koala6978.Jet4.NodeRank.gradeWeight5 := by
        rw [Koala6978.Jet4.NodeRank.weight_gradeWeight5]
        simp [Finsupp.sum_fintype, Fin.sum_univ_five]
      have h2 : u.sum (fun i a => i.val * a) = u.weight Koala6978.Jet4.NodeRank.oldWeight5 := by
        rw [Koala6978.Jet4.NodeRank.weight_oldWeight5]
        simp [Finsupp.sum_fintype, Fin.sum_univ_five]
      rw [h1, h2]
    unfold bank4AmbientSpace
    exact MvPolynomial.restrictSupport_finite
      (hset ▸ (Koala6978.Jet4.NodeRank.box5SymFinset 1350 720 180).finite_toSet)
  have _ : Module.Finite K1_13_6.GenericField bank4AmbientSpace := hfin_amb
  have hle_amb (l : ℕ) :
      Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) ≤ bank4SymCount := by
    rw [← finrank_bank4AmbientSpace]
    exact Submodule.finrank_mono (inf_le_left : bank4ContactSpace Γ s (l + 1) ≤ bank4AmbientSpace)
  have hne : bank4ContactSpace Γ s 31 ≠ ⊥ := by
    intro hbot
    have hzero (l : ℕ) (hl : 30 ≤ l) :
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) = 0 := by
      have hsub : bank4ContactSpace Γ s (l + 1) ≤ ⊥ :=
        (bank4ContactSpace_antitone Γ s (by omega : 31 ≤ l + 1)).trans hbot.le
      rw [le_bot_iff.mp hsub, finrank_bot]
    have hcap : ∑ l ∈ Finset.range 1000,
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) ≤
        30 * bank4SymCount := by
      calc
        ∑ l ∈ Finset.range 1000,
            Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1))
          = ∑ l ∈ Finset.range 30,
              Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) := by
              rw [← Finset.sum_subset (Finset.range_mono (by decide : 30 ≤ 1000))]
              intro l hl hnot
              rw [Finset.mem_range] at hl hnot
              exact hzero l (by omega)
        _ ≤ ∑ _l ∈ Finset.range 30, bank4SymCount :=
              Finset.sum_le_sum fun l _ => hle_amb l
        _ = 30 * bank4SymCount := by simp
    have hgt : 30 * bank4SymCount < bank4LayerNeed := by decide
    omega
  obtain ⟨Q, hQmem, hQne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨Q, hQne, hQmem⟩

end
end PR714AndBank4

/-! ## Section 3: Algebraic-Closure Bridges (`GeoJets5Alg`, `GeoJets4Alg`), Non-Divisibility, & Cylinder Height -/

section AlgClosureBridge

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

abbrev GeoJets4 := MvPolynomial (Fin 4) K1_13_6.GenericField
abbrev GeoJets4Alg := MvPolynomial (Fin 4) K1_13_6.GeoField

/-- Canonical field embedding `GenericField →+* GeoField`. -/
abbrev genericToAlg : K1_13_6.GenericField →+* K1_13_6.GeoField :=
  algebraMap K1_13_6.GenericField K1_13_6.GeoField

/-- Coefficient-wise embedding `GeoJets5 →+* GeoJets5Alg`. -/
def toAlg5 : GeoJets5 →+* GeoJets5Alg :=
  MvPolynomial.map genericToAlg

/-- Coefficient-wise embedding `GeoJets4 →+* GeoJets4Alg`. -/
def toAlg4 : GeoJets4 →+* GeoJets4Alg :=
  MvPolynomial.map genericToAlg

/-- Embedding `Row5 →+* GeoJets5Alg`. -/
def row5ToAlg : Row5 →+* GeoJets5Alg :=
  toAlg5.comp toGenericField5

/-- Embedding `Row 4 →+* GeoJets4`. -/
def row4ToGeneric4 : K1_13.Row 4 →+* GeoJets4 :=
  MvPolynomial.map polyToGeneric

/-- Embedding `Row 4 →+* GeoJets4Alg`. -/
def row4ToAlg4 : K1_13.Row 4 →+* GeoJets4Alg :=
  toAlg4.comp row4ToGeneric4

/-- Variable inclusion `GeoJets4Alg →+* GeoJets5Alg` (`y_i ↦ y_i`, `i : Fin 4`). -/
def liftGeo4Alg : GeoJets4Alg →+* GeoJets5Alg :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Embedding `Row 4 →+* GeoJets5Alg` via `liftRow` / `liftGeo4Alg`. -/
def row4ToAlg5 : K1_13.Row 4 →+* GeoJets5Alg :=
  liftGeo4Alg.comp row4ToAlg4

theorem genericToAlg_injective : Function.Injective genericToAlg :=
  RingHom.injective genericToAlg

theorem toAlg5_injective : Function.Injective toAlg5 :=
  MvPolynomial.map_injective genericToAlg genericToAlg_injective

theorem toAlg4_injective : Function.Injective toAlg4 :=
  MvPolynomial.map_injective genericToAlg genericToAlg_injective

theorem row5ToAlg_injective : Function.Injective row5ToAlg :=
  toAlg5_injective.comp toGenericField5_injective

theorem row4ToAlg4_injective : Function.Injective row4ToAlg4 :=
  toAlg4_injective.comp (MvPolynomial.map_injective polyToGeneric polyToGeneric_injective)

theorem liftGeo4Alg_injective : Function.Injective liftGeo4Alg :=
  MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 4)

theorem row4ToAlg5_injective : Function.Injective row4ToAlg5 :=
  liftGeo4Alg_injective.comp row4ToAlg4_injective

theorem row4ToAlg5_eq_row5ToAlg_liftRow (Q : K1_13.Row 4) :
    row4ToAlg5 Q = row5ToAlg (liftRow Q) := by
  have h : row4ToAlg5 = row5ToAlg.comp liftRow := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
    · intro i; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
  exact RingHom.congr_fun h Q

theorem support_toAlg5 (Q : GeoJets5) : (toAlg5 Q).support = Q.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toAlg5, MvPolynomial.coeff_map, ne_eq]
  constructor
  · intro h h0; exact h (by rw [h0, map_zero])
  · intro h h0; exact h (genericToAlg_injective (h0.trans (map_zero genericToAlg).symm))

theorem totalDegree_toAlg5 (Q : GeoJets5) : (toAlg5 Q).totalDegree = Q.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_toAlg5]

theorem totalDegree_row5ToAlg (P : Row5) : (row5ToAlg P).totalDegree = P.totalDegree := by
  rw [row5ToAlg, RingHom.comp_apply, totalDegree_toAlg5, totalDegree_toGenericField5]

theorem degreeOf_toAlg5 (Q : GeoJets5) (i : Fin 5) : (toAlg5 Q).degreeOf i = Q.degreeOf i := by
  simp only [MvPolynomial.degreeOf_eq_sup, support_toAlg5]

theorem degreeOf_row5ToAlg (P : Row5) (i : Fin 5) : (row5ToAlg P).degreeOf i = P.degreeOf i := by
  rw [row5ToAlg, RingHom.comp_apply, degreeOf_toAlg5]
  simp only [MvPolynomial.degreeOf_eq_sup, support_toGenericField5]

theorem totalDegree_row4ToAlg5 (Q : K1_13.Row 4) : (row4ToAlg5 Q).totalDegree = Q.totalDegree := by
  rw [row4ToAlg5_eq_row5ToAlg_liftRow, totalDegree_row5ToAlg]
  unfold liftRow
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  change (MvPolynomial.rename Fin.castSucc Q).support.sup (fun m => m.sum fun _ a => a) = _
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.sup_image]
  refine Finset.sup_congr rfl fun u _ => ?_
  exact Finsupp.sum_mapDomain_index (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

theorem degreeOf_four_liftGeo4Alg (Q : GeoJets4Alg) : (liftGeo4Alg Q).degreeOf 4 = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc Q).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  have h0 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    have hi4 : i.val < 4 := i.isLt
    have hval := congrArg Fin.val hi
    dsimp at hval
    omega
  exact h0.le

theorem degreeOf_four_row4ToAlg5 (Q : K1_13.Row 4) : (row4ToAlg5 Q).degreeOf 4 = 0 :=
  degreeOf_four_liftGeo4Alg (row4ToAlg4 Q)

/-- Unconditional non-divisibility: if `F ∈ GeoJets5Alg` has `1 ≤ F.degreeOf 4` and `0 ≠ Q ∈ GeoJets4Alg`,
    then `liftGeo4Alg Q ∉ Ideal.span {F}`. -/
theorem liftGeo4Alg_not_mem_span_of_deg4_pos {F : GeoJets5Alg} (hF : 1 ≤ F.degreeOf 4)
    {Q : GeoJets4Alg} (hQ : Q ≠ 0) :
    liftGeo4Alg Q ∉ Ideal.span ({F} : Set GeoJets5Alg) := by
  intro hmem
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp hmem
  have hQ' : liftGeo4Alg Q ≠ 0 := fun h0 => hQ (liftGeo4Alg_injective (h0.trans (map_zero liftGeo4Alg).symm))
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hH; exact hQ' hH
  have hHne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH; exact hQ' hH
  let equivLast : GeoJets5Alg ≃ₐ[K1_13_6.GeoField] Polynomial GeoJets4Alg :=
    (MvPolynomial.renameEquiv K1_13_6.GeoField (finRotate 5)).trans
      (MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
  have hnat_deg (G : GeoJets5Alg) : (equivLast G).natDegree = G.degreeOf 4 := by
    change ((MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
      (MvPolynomial.rename (finRotate 5) G)).natDegree = G.degreeOf 4
    rw [MvPolynomial.natDegree_finSuccEquiv]
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_rename_of_injective (finRotate 5).injective, Finset.sup_image]
    refine Finset.sup_congr rfl fun m _ => ?_
    change (Finsupp.mapDomain (finRotate 5) m) 0 = m 4
    have hrot0 : (finRotate 5).symm (0 : Fin 5) = (4 : Fin 5) := by decide
    rw [Finsupp.mapDomain_equiv_apply, hrot0]
  have hmul : equivLast (liftGeo4Alg Q) = equivLast F * equivLast H := by
    rw [← map_mul, hH]
  have h1 : equivLast F ≠ 0 := fun h0 => hFne (equivLast.injective (h0.trans (map_zero equivLast).symm))
  have h2 : equivLast H ≠ 0 := fun h0 => hHne (equivLast.injective (h0.trans (map_zero equivLast).symm))
  have hd := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul h1 h2, hnat_deg, hnat_deg, hnat_deg,
    degreeOf_four_liftGeo4Alg Q] at hd
  omega

theorem row4ToAlg5_not_mem_span_of_deg4_pos {F : GeoJets5Alg} (hF : 1 ≤ F.degreeOf 4)
    {Q : K1_13.Row 4} (hQ : Q ≠ 0) :
    row4ToAlg5 Q ∉ Ideal.span ({F} : Set GeoJets5Alg) :=
  liftGeo4Alg_not_mem_span_of_deg4_pos hF
    (fun h0 => hQ (row4ToAlg4_injective (h0.trans (map_zero _).symm)))

/-- Generic 5-jet point over `GeoField`. -/
def jetPoint5Alg (S : Polynomial K1_13.Geom) : Fin 5 → K1_13_6.GeoField :=
  fun i => genericToAlg (jetPoint5 S i)

/-- Evaluation of `Q ∈ GeoJets5Alg` at `jetPoint5Alg S`. -/
def evalAlg5 (S : Polynomial K1_13.Geom) : GeoJets5Alg →+* K1_13_6.GeoField :=
  MvPolynomial.eval (jetPoint5Alg S)

theorem evalAlg5_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    evalAlg5 S (toAlg5 Q) = genericToAlg (evalGeneric5 S Q) := by
  unfold evalAlg5 toAlg5 evalGeneric5 jetPoint5Alg
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id _) genericToAlg (jetPoint5 S)).symm

theorem evalAlg5_row5ToAlg (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = genericToAlg (polyToGeneric (K1_13.atJet P S)) := by
  rw [row5ToAlg, RingHom.comp_apply, evalAlg5_toAlg5, evalGeneric5_toGenericField5]

theorem evalAlg5_row5ToAlg_eq_zero_iff (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = 0 ↔ K1_13.atJet P S = 0 := by
  rw [evalAlg5_row5ToAlg]
  constructor
  · intro h
    have h1 : polyToGeneric (K1_13.atJet P S) = 0 :=
      genericToAlg_injective (h.trans (map_zero genericToAlg).symm)
    exact polyToGeneric_injective (h1.trans (map_zero polyToGeneric).symm)
  · intro h; rw [h, map_zero, map_zero]

/-- Vanishing of `Q ∈ GeoJets5Alg` to order `≥ d` at `jetPoint5Alg S`. -/
def OrderAtAlg5 (Q : GeoJets5Alg) (S : Polynomial K1_13.Geom) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftPoly (jetPoint5Alg S) Q).support, d ≤ multiOrder m

theorem shiftPoly_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    shiftPoly (jetPoint5Alg S) (toAlg5 Q) = toAlg5 (shiftJetGeo5 Q S) := by
  rw [shiftJetGeo5_eq_shiftPoly]
  have h : ((shiftPoly (jetPoint5Alg S)).toRingHom).comp toAlg5 =
      toAlg5.comp (shiftPoly (jetPoint5 S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPoly, toAlg5]
    · intro i; simp [shiftPoly, toAlg5, jetPoint5Alg]
  exact RingHom.congr_fun h Q

theorem orderAtAlg5_toAlg5 {Q : GeoJets5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : OrderAtGeo5 Q S d) : OrderAtAlg5 (toAlg5 Q) S d := by
  intro m hm
  rw [shiftPoly_toAlg5, support_toAlg5] at hm
  exact h m hm

theorem orderAtAlg5_row5ToAlg {P : Row5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt P S d) : OrderAtAlg5 (row5ToAlg P) S d :=
  orderAtAlg5_toAlg5 ((orderAt_iff_orderAtGeo5 P S d).mp h)

theorem orderAtAlg5_row4ToAlg5 {Q : K1_13.Row 4} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt Q S d) : OrderAtAlg5 (row4ToAlg5 Q) S d := by
  rw [row4ToAlg5_eq_row5ToAlg_liftRow]
  apply orderAtAlg5_row5ToAlg
  intro m hm
  have hshift : K1_13.shiftJet (liftRow Q) S = liftRow (K1_13.shiftJet Q S) := by
    let sh5 : Row5 →+* Row5 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    let sh4 : K1_13.Row 4 →+* K1_13.Row 4 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    have hcomp : sh5.comp liftRow = liftRow.comp sh4 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sh5, sh4, liftRow]
      · intro i; simp [sh5, sh4, liftRow, K1_13.jet]
    exact RingHom.congr_fun hcomp Q
  rw [hshift] at hm
  change m ∈ (MvPolynomial.rename Fin.castSucc (K1_13.shiftJet Q S)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  have hsum : (Finsupp.mapDomain Fin.castSucc u).sum (fun _ a => a) = u.sum (fun _ a => a) :=
    Finsupp.sum_mapDomain_index_inj (Fin.castSucc_injective 4)
  rw [hsum]
  exact h u hu

theorem orderAtAlg5_hasseDeriv {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (α : Fin 5 →₀ ℕ) :
    OrderAtAlg5 (hasseDeriv α Q) S (r - multiOrder α) := by
  intro m hm
  rw [shiftPoly_hasseDeriv] at hm
  have hsupp := mem_support_hasseDeriv hm
  have hr := h (m + α) hsupp
  rw [multiOrder_add] at hr
  omega

theorem evalAlg5_eq_zero_of_orderAtAlg5 {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (hr : 1 ≤ r) :
    evalAlg5 S Q = 0 := by
  by_contra hnz
  have h0 : (shiftPoly (jetPoint5Alg S) Q).coeff 0 = evalAlg5 S Q := by
    have hev : MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField) (shiftPoly (jetPoint5Alg S) Q) =
        evalAlg5 S Q := by
      have hcomp : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField)).comp
          (shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftPoly, evalAlg5]
        · intro i; simp [shiftPoly, evalAlg5]
      exact RingHom.congr_fun hcomp Q
    rw [← hev, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hmem : (0 : Fin 5 →₀ ℕ) ∈ (shiftPoly (jetPoint5Alg S) Q).support :=
    MvPolynomial.mem_support_iff.mpr (h0.trans_ne hnz)
  have hord := h 0 hmem
  rw [multiOrder_zero] at hord
  omega

theorem evalAlg5_hasseDeriv_eq_zero {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) {α : Fin 5 →₀ ℕ} (hα : multiOrder α < r) :
    evalAlg5 S (hasseDeriv α Q) = 0 :=
  evalAlg5_eq_zero_of_orderAtAlg5 (orderAtAlg5_hasseDeriv h α) (by omega)

/-- **Cylinder Height Exclusion (3-line proof):**
    If `P ⊂ GeoJets5Alg` is prime containing `row5ToAlg f` and vanishing at a regular point `S`
    (`RegularAt5 f S`), then `P` cannot be a cylinder `(P ∩ GeoJets4Alg)[y₄]`, so
    `(P.comap liftGeo4Alg).height < P.height`!
    This immediately forces `ht (V ∩ GeoJets4Alg) = 1` when `ht V = 2` and
    `ht (S ∩ GeoJets4Alg) = 2` when `ht S = 3`. -/
theorem ht_comap_lt_of_regularAt5 {f : Row5} {S : Polynomial K1_13.Geom}
    (hreg : RegularAt5 f S) {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hfP : row5ToAlg f ∈ P) (hS : ∀ g ∈ P, evalAlg5 S g = 0) :
    (P.comap liftGeo4Alg).height < P.height := by
  let I₄ := P.comap liftGeo4Alg
  have hI4_prime : I₄.IsPrime := hP.comap liftGeo4Alg
  -- Show `I₄.map liftGeo4Alg` is prime and strictly contained in `P`!
  -- Use `equivLast : GeoJets5Alg ≃ₐ[GeoField] Polynomial GeoJets4Alg`!
  let equivLast : GeoJets5Alg ≃ₐ[K1_13_6.GeoField] Polynomial GeoJets4Alg :=
    (MvPolynomial.renameEquiv K1_13_6.GeoField (finRotate 5)).trans
      (MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
  have hrot_cast (i : Fin 4) : (finRotate 5) i.castSucc = i.succ := by
    fin_cases i <;> decide
  have hrot_four : (finRotate 5) (4 : Fin 5) = (0 : Fin 5) := by decide
  have hequiv_lift (q : GeoJets4Alg) : equivLast (liftGeo4Alg q) = Polynomial.C q := by
    change MvPolynomial.finSuccEquiv K1_13_6.GeoField 4
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.rename Fin.castSucc q)) = Polynomial.C q
    rw [MvPolynomial.rename_rename]
    have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by
      funext i; exact hrot_cast i
    rw [hfun]
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ,
        ← Polynomial.C_mul]
  have hequiv_X4 : equivLast (MvPolynomial.X 4) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv K1_13_6.GeoField 4
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.X 4)) = Polynomial.X
    rw [MvPolynomial.rename_X, hrot_four, MvPolynomial.finSuccEquiv_X_zero]
  let π : Polynomial GeoJets4Alg →+* Polynomial (GeoJets4Alg ⧸ I₄) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk I₄)
  let Φ : GeoJets5Alg →+* Polynomial (GeoJets4Alg ⧸ I₄) := π.comp equivLast.toRingHom
  have hker_prime : (RingHom.ker Φ).IsPrime := by
    have _ : IsDomain (GeoJets4Alg ⧸ I₄) := Ideal.Quotient.isDomain I₄
    exact RingHom.ker_isPrime Φ
  have hker_le_P : RingHom.ker Φ ≤ P := by
    intro g hg
    have hcoeff (k : ℕ) : (equivLast g).coeff k ∈ I₄ := by
      have hk := congrArg (fun p : Polynomial (GeoJets4Alg ⧸ I₄) => p.coeff k)
        (RingHom.mem_ker.mp hg)
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast g)).coeff k = 0 at hk
      rw [Polynomial.coeff_map] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    have hg_eq : g = ∑ k ∈ (equivLast g).support,
        liftGeo4Alg ((equivLast g).coeff k) * (MvPolynomial.X 4 : GeoJets5Alg) ^ k := by
      apply equivLast.injective
      rw [map_sum]
      conv_lhs => rw [(equivLast g).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hequiv_lift, hequiv_X4]
    rw [hg_eq]
    exact Ideal.sum_mem P fun k _ => Ideal.mul_mem_right _ P (hcoeff k)
  have hker_lt_P : RingHom.ker Φ < P := by
    refine lt_of_le_of_ne hker_le_P ?_
    intro heq
    have hf_ker : row5ToAlg f ∈ RingHom.ker Φ := heq ▸ hfP
    have hcoeff_f (k : ℕ) : (equivLast (row5ToAlg f)).coeff k ∈ I₄ := by
      have hk := congrArg (fun p : Polynomial (GeoJets4Alg ⧸ I₄) => p.coeff k)
        (RingHom.mem_ker.mp hf_ker)
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast (row5ToAlg f))).coeff k = 0 at hk
      rw [Polynomial.coeff_map] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    have hsep_eq : equivLast (row5ToAlg (separant5 f)) =
        Polynomial.derivative (equivLast (row5ToAlg f)) := by
      have hpderiv : row5ToAlg (separant5 f) = MvPolynomial.pderiv 4 (row5ToAlg f) := by
        unfold separant5 row5ToAlg toAlg5 toGenericField5
        simp only [RingHom.comp_apply]
        rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
      rw [hpderiv]
      generalize row5ToAlg f = G
      induction G using MvPolynomial.induction_on with
      | C a =>
        have hC : equivLast (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          have := hequiv_lift (MvPolynomial.C a)
          simpa [liftGeo4Alg] using this
        rw [MvPolynomial.pderiv_C, map_zero, hC, Polynomial.derivative_C]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p i ih =>
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, ih]
        by_cases hi : i = 4
        · subst hi
          rw [Pi.single_eq_same, map_one, mul_one, hequiv_X4, Polynomial.derivative_mul,
            Polynomial.derivative_X, mul_one, add_comm, mul_comm (Polynomial.derivative _)]
        · rw [Pi.single_eq_of_ne hi, map_zero, mul_zero, zero_add]
          have hi' : ∃ j : Fin 4, i = Fin.castSucc j :=
            ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
          obtain ⟨j, rfl⟩ := hi'
          have hXi : (MvPolynomial.X (Fin.castSucc j) : GeoJets5Alg) =
              liftGeo4Alg (MvPolynomial.X j) := by
            simp [liftGeo4Alg]
          rw [hXi, hequiv_lift, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
            add_zero, mul_comm]
    have hsep_ker : row5ToAlg (separant5 f) ∈ RingHom.ker Φ := by
      rw [RingHom.mem_ker]
      ext k
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast (row5ToAlg (separant5 f)))).coeff k = 0
      rw [Polynomial.coeff_map, hsep_eq, Polynomial.coeff_derivative,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I₄.mul_mem_right _ (hcoeff_f (k + 1))
    have hsep_P : row5ToAlg (separant5 f) ∈ P := hker_le_P hsep_ker
    have hsep_zero : K1_13.atJet (separant5 f) S = 0 :=
      (evalAlg5_row5ToAlg_eq_zero_iff S (separant5 f)).mp (hS _ hsep_P)
    exact hreg hsep_zero
  have hht_lt : (RingHom.ker Φ).height < P.height := by
    have hle := Ideal.height_add_one_le_of_lt_of_isPrime hker_lt_P
    have hfin_ker : (RingHom.ker Φ).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    exact (ENat.add_one_le_iff hfin_ker).mp hle
  have hht_le : I₄.height ≤ (RingHom.ker Φ).height := by
    let liftP (Q : Ideal GeoJets4Alg) : Ideal GeoJets5Alg :=
      RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp equivLast.toRingHom)
    have hlift_prime (Q : Ideal GeoJets4Alg) (hQ : Q.IsPrime) : (liftP Q).IsPrime := by
      have _ : IsDomain (GeoJets4Alg ⧸ Q) := Ideal.Quotient.isDomain Q
      exact RingHom.ker_isPrime _
    have hlift_comap (Q : Ideal GeoJets4Alg) : (liftP Q).comap liftGeo4Alg = Q := by
      ext q
      simp only [Ideal.mem_comap, liftP, RingHom.mem_ker]
      change Polynomial.map (Ideal.Quotient.mk Q) (equivLast (liftGeo4Alg q)) = 0 ↔ q ∈ Q
      rw [hequiv_lift, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    have hlift_mono {Q₁ Q₂ : Ideal GeoJets4Alg} (h : Q₁ ≤ Q₂) : liftP Q₁ ≤ liftP Q₂ := by
      intro g hg
      rw [RingHom.mem_ker] at hg ⊢
      ext k
      have hk := congrArg (fun p => p.coeff k) hg
      change (Polynomial.map (Ideal.Quotient.mk Q₁) (equivLast g)).coeff k = 0 at hk
      change (Polynomial.map (Ideal.Quotient.mk Q₂) (equivLast g)).coeff k = 0
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hk ⊢
      exact h hk
    have hlift_strict {Q₁ Q₂ : Ideal GeoJets4Alg} (h : Q₁ < Q₂) : liftP Q₁ < liftP Q₂ := by
      refine lt_of_le_of_ne (hlift_mono h.le) ?_
      intro heq
      exact h.ne (by rw [← hlift_comap Q₁, heq, hlift_comap Q₂])
    obtain ⟨c, hclast, hclen⟩ := Ideal.exists_ltSeries_length_eq_height I₄
    let fMap : PrimeSpectrum GeoJets4Alg → PrimeSpectrum GeoJets5Alg :=
      fun q => ⟨liftP q.asIdeal, hlift_prime q.asIdeal q.isPrime⟩
    let c' : LTSeries (PrimeSpectrum GeoJets5Alg) :=
      c.map fMap (fun _ _ h => hlift_strict h)
    have hc'_last : c'.last = ⟨RingHom.ker Φ, hker_prime⟩ := by
      apply PrimeSpectrum.ext
      change liftP c.last.asIdeal = RingHom.ker Φ
      rw [hclast]
    have h1 : (c'.length : ℕ∞) ≤ (RingHom.ker Φ).height := by
      have hord : (RingHom.ker Φ).height =
          Order.height (⟨RingHom.ker Φ, hker_prime⟩ : PrimeSpectrum GeoJets5Alg) :=
        PrimeSpectrum.height_eq_orderHeight ⟨RingHom.ker Φ, hker_prime⟩
      rw [hord]
      exact Order.length_le_height (x := (⟨RingHom.ker Φ, hker_prime⟩ : PrimeSpectrum GeoJets5Alg)) hc'_last.le
    rw [← hclen]
    exact h1
  exact lt_of_le_of_lt hht_le hht_lt

end
end AlgClosureBridge

/-! ## Section 4: Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`) via `bezout_proper_cut_5D_alg` -/

section Step1Cut

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

/-- If `f : Row5` has `RegularAt5 f S` and `atJet f S = 0`, then any irreducible factor `F`
    of `row5ToAlg f` in `GeoJets5Alg` vanishing at `jetPoint5Alg S` satisfies `1 ≤ F.degreeOf 4`. -/
theorem factor_deg4_pos_of_regularAt5 {f : Row5} {S : Polynomial K1_13.Geom}
    (hreg : RegularAt5 f S)
    {F : GeoJets5Alg} (hdvd : F ∣ row5ToAlg f) (hF0 : evalAlg5 S F = 0) :
    1 ≤ F.degreeOf 4 := by
  by_contra hlt
  have hdeg0 : F.degreeOf 4 = 0 := by omega
  obtain ⟨G, hG⟩ := hdvd
  have hpderiv_F : MvPolynomial.pderiv 4 F = 0 := MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hdeg0
  have hsep : row5ToAlg (separant5 f) = MvPolynomial.pderiv 4 (row5ToAlg f) := by
    unfold separant5 row5ToAlg toAlg5 toGenericField5
    simp only [RingHom.comp_apply]
    rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  have hsep0 : evalAlg5 S (row5ToAlg (separant5 f)) = 0 := by
    rw [hsep, hG, Derivation.leibniz, hpderiv_F, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      map_mul, hF0, zero_mul]
  exact hreg ((evalAlg5_row5ToAlg_eq_zero_iff S (separant5 f)).mp hsep0)

/-- Sum of `totalDegree` of distinct irreducible factors of a nonzero polynomial `G`
    in `GeoJets5Alg` is bounded by `G.totalDegree`. -/
theorem sum_totalDegree_factors_le [DecidableEq GeoJets5Alg] {G : GeoJets5Alg} (hG : G ≠ 0) :
    ∑ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F.totalDegree ≤ G.totalDegree := by
  have hprod_le : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) ∣ G := by
    have hnd : (UniqueFactorizationMonoid.factors G).toFinset.val ≤
        UniqueFactorizationMonoid.factors G := Multiset.dedup_le _
    have hprod_eq : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) =
        (UniqueFactorizationMonoid.factors G).toFinset.val.prod := by
      simp [Finset.prod_eq_multiset_prod]
    rw [hprod_eq]
    exact (Multiset.prod_dvd_prod_of_le hnd).trans (UniqueFactorizationMonoid.factors_prod hG).dvd
  obtain ⟨H, hH⟩ := hprod_le
  have hPne : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro F hF
    exact (UniqueFactorizationMonoid.irreducible_of_factor F
      (Multiset.mem_toFinset.mp hF)).ne_zero
  have hHne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH; exact hG hH
  have htd_mul (A B : GeoJets5Alg) (hA : A ≠ 0) (hB : B ≠ 0) :
      (A * B).totalDegree = A.totalDegree + B.totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have htd_prod : ∀ (s : Finset GeoJets5Alg), (∀ F ∈ s, F ≠ 0) →
      (∏ F ∈ s, F).totalDegree = ∑ F ∈ s, F.totalDegree := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert F s hFs ih =>
      rw [Finset.prod_insert hFs, Finset.sum_insert hFs, htd_mul]
      · rw [ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))]
      · exact hs F (Finset.mem_insert_self _ _)
      · exact Finset.prod_ne_zero_iff.mpr fun x hx => hs x (Finset.mem_insert_of_mem hx)
  conv_rhs => rw [hH]
  rw [htd_mul _ _ hPne hHne, htd_prod _ (fun F hF =>
    (UniqueFactorizationMonoid.irreducible_of_factor F
      (Multiset.mem_toFinset.mp hF)).ne_zero)]
  exact Nat.le_add_right _ _

/-- `MvPolynomial.affineDegree (Ideal.span {F}) ≤ F.totalDegree` for any irreducible `F ∈ GeoJets5Alg`. -/
theorem affineDegree_span_singleton_le {F : GeoJets5Alg} (hFirr : Irreducible F) :
    MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) ≤ (F.totalDegree : ℚ) := by
  have hFne : F ≠ 0 := hFirr.ne_zero
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFne).mpr hFprime
  have hFnot : F ∉ (⊥ : Ideal GeoJets5Alg) := fun h => hFne (Ideal.mem_bot.mp h)
  have hbez := bezout_proper_cut_5D_alg (Ideal.isPrime_bot (α := GeoJets5Alg)) hFnot
  have hbot_sup : (⊥ : Ideal GeoJets5Alg) ⊔ Ideal.span ({F} : Set GeoJets5Alg) =
      Ideal.span ({F} : Set GeoJets5Alg) := bot_sup_eq _
  rw [hbot_sup] at hbez
  have hmem : Ideal.span ({F} : Set GeoJets5Alg) ∈
      (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimesFinset := by
    rw [Ideal.mem_minimalPrimesFinset]
    exact ⟨⟨hPprime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hterm : (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) *
      MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) ≤
      ∑ W ∈ (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg)) W : ℚ) *
        MvPolynomial.affineDegree W :=
    Finset.single_le_sum (fun W _ => mul_nonneg (Nat.cast_nonneg _)
      (MvPolynomial.affineDegree_nonneg W)) hmem
  have hcw1 : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) := by
    have _ : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime := hPprime
    have hcl : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength
        (Ideal.span ({F} : Set GeoJets5Alg)) (Ideal.span ({F} : Set GeoJets5Alg)) := by
      unfold Koala6978.Jet4.AlgGeo.cycleLength
      have hmap : (Ideal.span ({F} : Set GeoJets5Alg)).map
          (algebraMap GeoJets5Alg (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))) =
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg))) :=
        Localization.AtPrime.map_eq_maximalIdeal
      rw [hmap]
      have hlen : Module.length (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))
          (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))) = 1 := by
        rw [Module.length_eq_of_surjective (IsLocalRing.residue_surjective),
          Module.length_eq_one]
      exact hlen.ge
    have hbez_all := bezout_proper_cut (Ideal.isPrime_bot (α := GeoJets5Alg)) hFnot
    have hfin : Koala6978.Jet4.AlgGeo.cycleLength
        (Ideal.span ({F} : Set GeoJets5Alg)) (Ideal.span ({F} : Set GeoJets5Alg)) ≠ ⊤ := by
      have h1 := hbez_all.1 (Ideal.span ({F} : Set GeoJets5Alg))
        (by rw [hbot_sup]; exact ⟨⟨hPprime, le_rfl⟩, fun _ hQ _ => hQ.2⟩)
      simpa only [hbot_sup] using h1
    have hcw_eq : Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
        (Ideal.span ({F} : Set GeoJets5Alg)) =
        (Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span ({F} : Set GeoJets5Alg))
          (Ideal.span ({F} : Set GeoJets5Alg))).toNat := by
      simp only [Koala6978.Jet4.AlgGeo.cycleWeight, hPprime, ↓reduceDIte]
    rw [hcw_eq]
    have := ENat.toNat_le_toNat hcl hfin
    simpa using this
  have hbot_deg : MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) = 1 :=
    MvPolynomial.affineDegree_bot
  have h1le : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) := by exact_mod_cast hcw1
  calc
    MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg))
      = 1 * MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) := (one_mul _).symm
    _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
          (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) *
          MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) :=
        mul_le_mul_of_nonneg_right h1le (MvPolynomial.affineDegree_nonneg _)
    _ ≤ MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) * (F.totalDegree : ℚ) :=
        hterm.trans hbez
    _ = (F.totalDegree : ℚ) := by rw [hbot_deg, one_mul]

/-- **Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`):**
    For any irreducible factor `F ∈ GeoJets5Alg` with `1 ≤ F.degreeOf 4` and any nonzero
    `Q₁ : Row 4` with `Q₁.totalDegree ≤ 4024`, cutting `Ideal.span {F}` by `row4ToAlg5 Q₁`
    yields a finite cover by prime 3-folds `V ⊂ 𝔸⁵` (`ht V = 2`, `dim V = 3`) with
    `∑_V cycleWeight · affineDegree V ≤ F.totalDegree * 4024`. -/
theorem step1_bezout_5D {F : GeoJets5Alg} (hFirr : Irreducible F) (hF4 : 1 ≤ F.degreeOf 4)
    {Q₁ : K1_13.Row 4} (hQne : Q₁ ≠ 0) (hQdeg : Q₁.totalDegree ≤ 4024) :
    let P := Ideal.span ({F} : Set GeoJets5Alg)
    let I := P ⊔ Ideal.span ({row4ToAlg5 Q₁} : Set GeoJets5Alg)
    P.IsPrime ∧ row4ToAlg5 Q₁ ∉ P ∧
      (∑ V ∈ I.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I V : ℚ) * MvPolynomial.affineDegree V) ≤
      (F.totalDegree : ℚ) * 4024 := by
  intro P I
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  have hQnot : row4ToAlg5 Q₁ ∉ P := row4ToAlg5_not_mem_span_of_deg4_pos hF4 hQne
  have hbez := bezout_proper_cut_5D_alg hPprime hQnot
  have hdegP : MvPolynomial.affineDegree P ≤ (F.totalDegree : ℚ) :=
    affineDegree_span_singleton_le hFirr
  have hdegQ : ((row4ToAlg5 Q₁).totalDegree : ℚ) ≤ 4024 := by
    rw [totalDegree_row4ToAlg5]
    exact_mod_cast hQdeg
  refine ⟨hPprime, hQnot, ?_⟩
  calc
    ∑ V ∈ I.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I V : ℚ) * MvPolynomial.affineDegree V
      ≤ MvPolynomial.affineDegree P * ((row4ToAlg5 Q₁).totalDegree : ℚ) := hbez
    _ ≤ (F.totalDegree : ℚ) * 4024 :=
        mul_le_mul hdegP hdegQ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end Step1Cut

end Koala6978.Jet4.Descent
