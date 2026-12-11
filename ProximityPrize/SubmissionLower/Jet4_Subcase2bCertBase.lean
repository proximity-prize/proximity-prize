import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Plateau
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rank
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rem
import ProximityPrize.SubmissionLower.Jet4_Step3Descent
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore

set_option Elab.async true
-- merged module: Jet4_PrimaryRow4_8000
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# `m_p = 8000` 4-Pivot Tapered `Row 4` Primary Bank — Frozen Export (`Jet4_PrimaryRow4_8000`)

Target: Operation Mog-6977 (`A = 179,662`, `D = 133,441`, `W₄ = A - D + 3 = 46,224`).

Combines the verified modules:
- `Jet4_PrimaryRow4_8000_Rank` (`dim = 14,145,275,878,012,468,987,681`, `symCount8000 = 23,913,097,986,534`)
- `Jet4_PrimaryRow4_8000_Plateau` (4-pivot plateau `q ∈ [4667, 9200)`: `≤ 19,379,655,517,049,412`)
- `Jet4_PrimaryRow4_8000_Rem` (`HEAD ≤ 33,649,407,910,832,312`, `TAIL ≤ 424,144,217,928,562`)

to certify:
- Per-node rank `rankCharge8000 ≤ 53,453,207,645,810,286`
- Global source kernel dimension `sourceRank8000 ≥ 132,838,212,909,177,374,497`
- `layerNeed8000 = 2,873,793,114,165,312` (`L_4 = 120.176529` layers, `+3.73%` on `W7` over PR #714)
- Exports `row4_8000_generic_layers_77` with the exact same `generic_layers` interface as
  `pr714_generic_layers_77` in `Jet4_Step3Descent.lean`.
-/

namespace Koala6978.Jet4.Row4Bank8000

noncomputable section

open Polynomial Finset ProximityPrize.Benchmark
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet)
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial (mem_support_iff monomial)
open P0_9_2 (weight_eq_sum map_independent_family pointContact)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977)
open scoped BigOperators

abbrev symCount8000 : ℕ := 23913097986534
abbrev cutoff8000 : ℕ := 8000 * agreement6977 - 1
abbrev layerWidth8000 : ℕ := agreement6977 - bankDegree6977 + 3
abbrev maxOrder8000 : ℕ := 31095
abbrev layerNeed8000 : ℕ := 2873793114165312

def primaryBox8000 : Shape := ⟨10667, 4667, 1390⟩

def TrueWeightLE8000 (D : ℕ) (P : Row 4) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

def JetsBounded8000 (P : Row 4) : Prop := ∀ m ∈ P.support, m ∈ jetExponents8000

def Contact8000 (w : I → K) (P : Row 4) : Prop :=
  ∀ i : I, ∀ S : Polynomial Geom,
    S.eval (embed (node i)) = embed (w i) →
      (Polynomial.X - Polynomial.C (embed (node i))) ^ 8000 ∣ atJet P S

/-- Downward closure of `jetExponents8000` under monomial subtraction (`x + y ∈ box → y ∈ box`). -/
theorem jetExponents8000_downward {x y : JetExp} (h : x + y ∈ jetExponents8000) :
    y ∈ jetExponents8000 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  change (x + y).weight gradeWeight ≤ 10667 at h1
  change (x + y).weight oldWeight ≤ 4667 at h2
  change (x + y) 3 ≤ 1390 at h3
  change (x + y) 1 + (x + y) 2 + (x + y) 3 ≤ cap8000 ((x + y).weight gradeWeight) at h4
  rw [map_add] at h1 h2 h4
  simp only [Finsupp.add_apply] at h3 h4
  have hanti : cap8000 (x.weight gradeWeight + y.weight gradeWeight) ≤ cap8000 (y.weight gradeWeight) :=
    cap8000_antitone (Nat.le_add_left _ _)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Global Rank Budget & Primary Kernel Family -/

@[irreducible] noncomputable def rankCharge8000 : ℕ := ∑ i : BlockIndex8000, debit8000 i

theorem rankCharge8000_eq : rankCharge8000 = ∑ i : BlockIndex8000, debit8000 i := by
  unfold rankCharge8000; rfl

private theorem sum_three_part_le {α : Type*} [Fintype α]
    (f f1 f2 f3 : α → ℕ) (A B C D : ℕ)
    (hpt : ∀ i, f i = f1 i + f2 i + f3 i)
    (h1 : (∑ i : α, f1 i) ≤ A) (h2 : (∑ i : α, f2 i) ≤ B) (h3 : (∑ i : α, f3 i) ≤ C)
    (hsum : A + B + C ≤ D) :
    (∑ i : α, f i) ≤ D := by
  have heq : (∑ i : α, f i) = (∑ i : α, f1 i) + (∑ i : α, f2 i) + (∑ i : α, f3 i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hpt i
  rw [heq]
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans hsum

theorem rankCharge8000_le : rankCharge8000 ≤ 53453207645810286 := by
  rw [rankCharge8000_eq]
  refine sum_three_part_le debit8000 _ _ _ _ _ _ _ (fun i => ?_)
    Rem.head_sum_le8000 Plateau.plateau_sum_le8000 Rem.tail_sum_le8000 (by decide)
  by_cases h1 : i.1.val < 4667
  · have h2 : ¬ plateau8000 i := by unfold plateau8000; omega
    have h3 : ¬ (9200 ≤ i.1.val) := by omega
    simp only [h1, h2, h3, ite_true, ite_false, add_zero]
  · by_cases h2 : i.1.val < 9200
    · have hp : plateau8000 i := by unfold plateau8000; omega
      have h3 : ¬ (9200 ≤ i.1.val) := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add, add_zero]
    · have hp : ¬ plateau8000 i := by unfold plateau8000; omega
      have h3 : 9200 ≤ i.1.val := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add]

private theorem row_bounds8000 {A D : ℕ} (Q : Source8000 A D) :
    InBox (shape (toRow Q.1)) primaryBox8000 ∧
      TrueWeightLE8000 D (toRow Q.1) (8000 * A - 1) ∧ JetsBounded8000 (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 10667 ∧
      m.sum (fun i a => i.val * a) ≤ 4667 ∧ m 3 ≤ 1390 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 8000 * A - 1 ∧
      m ∈ jetExponents8000 := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := Q.2 (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents8000 := by
      change m.weight gradeWeight ≤ 10667 ∧ m.weight oldWeight ≤ 4667 ∧
        m 3 ≤ 1390 ∧ m 1 + m 2 + m 3 ≤ cap8000 (m.weight gradeWeight)
      have hG : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
      have hO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
      have hC : (m.optionElim n).weight jetDegreeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
      have hI : (m.optionElim n).weight jetDerivativeWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
          smul_eq_mul, Nat.mul_comm]
      have hD : (m.optionElim n).weight differentiated8000 = m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated8000]
      have hT : (m.optionElim n).weight topWeight = m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul]
      rw [hG, hO]; rw [hC] at hb hcap; rw [hI] at hj; rw [hD] at hcap; rw [hT] at ht
      exact ⟨hb, hj, ht, hcap⟩
    have jb : jetDegreeWeight (d := 3) = (fun v => v.elim 0 (fun _ => 1)) := by
      funext v; cases v <;> rfl
    have ji : jetDerivativeWeight (d := 3) = (fun v => v.elim 0 (fun i => i.val)) := by
      funext v; cases v <;> rfl
    have jw : differentialWeight (d := 3) D = (fun v => v.elim 1 (fun i => D - i.val)) := by
      funext v; cases v <;> rfl
    rw [jb] at hb; rw [ji] at hj; rw [jw] at hw
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 1390 at ht
    simp only [Finsupp.weight_optionElim, zero_mul, zero_add, one_mul] at hb hj ht hw
    rw [Finsupp.weight_single_one_apply] at ht
    rw [weight_eq_sum m (fun _ => 1)] at hb
    rw [weight_eq_sum m (fun i => i.val)] at hj
    rw [weight_eq_sum m (fun i => D - i.val)] at hw
    exact ⟨by simpa only [one_mul] using hb, hj, ht, hw, hmem⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sup_le fun m hm => (h m hm).1
  · exact Finset.sup_le fun m hm => (h m hm).2.1
  · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
  · exact fun m hm => (h m hm).2.2.2.1
  · exact fun m hm => (h m hm).2.2.2.2

private def nodeMap8000 {A D : ℕ} (x y : Geom) : Source8000 A D →ₗ[Geom] Local :=
  (localConstraintAt 8000 x y).domRestrict (Source8000 A D)

private def wordMap8000 (A D : ℕ) (w : I → K) : Source8000 A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap8000 (embed (node i)) (embed (w i))

private theorem contact_of_word_kernel8000 {A D : ℕ} (w : I → K) (Q : Source8000 A D)
    (hQ : wordMap8000 A D w Q = 0) : Contact8000 w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 8000 (embed (node i)) (embed (w i)) Q.1 := congrFun hQ i
  exact pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi

private theorem high_monomial_vanishes8000 (e : SourceExponent) (c : Geom) (he : 8000 ≤ e none) :
    localConstraintAt 8000 0 0 (MvPolynomial.monomial e c) = 0 := by
  change MvPolynomial.weightedTruncation (localContactWeight 3) 8000
    (MvPolynomial.bind₁ (unscaledLocalImage 3 0 0) (MvPolynomial.monomial e c)) = 0
  apply (MvPolynomial.weightedTruncation_eq_zero_iff _ _ _).mpr
  refine MvPolynomial.bind₁_mem_restrictWeightedOrder
    (w := fun v : JetVariable 3 => v.elim 1 (fun _ => 0)) ?_ ?_
  · intro v
    cases v with
    | none =>
      simpa only [unscaledLocalImage, map_zero, zero_add, Option.elim_none] using
        (MvPolynomial.X_mem_restrictWeightedOrder (R := Geom)
          (localContactWeight 3) (localT 3) (m := 1) (by rfl))
    | some j => simp
  · exact (MvPolynomial.monomial_mem_restrictWeightedOrder _ _ _ _).mpr
      (Or.inl (by simpa only [Finsupp.weight_elim_one_zero] using he))

private theorem local_range_finite8000 (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 8000 x y).domRestrict (space8000 cap8000))) := by
  let SourceSpace8000 : Submodule Geom SourcePolynomial :=
    MvPolynomial.restrictSupport Geom sourceExponents8000
  let : Module.Finite Geom SourceSpace8000 :=
    MvPolynomial.restrictSupport_finite sourceExponents8000_finite
  have hsub :
      LinearMap.range ((localConstraintAt 8000 x y).domRestrict (space8000 cap8000)) ≤
        LinearMap.range ((localConstraintAt 8000 0 0).domRestrict SourceSpace8000) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space8000 cap8000 := translate8000 cap8000_antitone x y Q
    change localConstraintAt 8000 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 8000 0 0 R ∈ _
    rw [congrArg (localConstraintAt 8000 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 8000
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133441 e
      change e.weight (differentialWeight 133441) ≤ e none + 133441 * e.weight jetDegreeWeight at hw
      have hOld : SourceEligible8000 e := ⟨hg, hj, ht, by omega⟩
      have hMono : monomial e (R.coeff e) ∈ SourceSpace8000 :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes8000 _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem rank_at_position8000 {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap8000 (A := A) (D := D) x y)) ≤ rankCharge8000 := by
  let := local_range_finite8000 x y
  have hr := local_rank8000 x y
  rw [← rankCharge8000_eq] at hr
  refine (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

private theorem sumConstant8000 {ι : Type*} [Fintype ι] (c : ℕ) :
    (∑ _ : ι, c) = Fintype.card ι * c := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem word_rank8000 (A D : ℕ) (hD : 3 < D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap8000 A D w)) ≤ 262144 * rankCharge8000 := by
  let : Fact (3 < D) := ⟨hD⟩
  let nmap (i : I) := nodeMap8000 (A := A) (D := D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source8000 A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap8000 A D w = g.comp f := rfl
  rw [hw]
  calc _ ≤ Module.finrank Geom (LinearMap.range g) := Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge8000 := Finset.sum_le_sum fun i _ => rank_at_position8000 _ _
    _ = 262144 * rankCharge8000 := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant8000 (ι := I) rankCharge8000).trans
        (congrArg (fun n : ℕ => n * rankCharge8000) hc)

def sourceRank8000 : ℕ := 132838212909177374497

def BankRow8000 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox8000 ∧ TrueWeightLE8000 bankDegree6977 P T ∧
    JetsBounded8000 P ∧ Contact8000 w P

theorem row4_8000_primary_rank_77 (w : I → K) :
    ∃ e : Fin sourceRank8000 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow8000 w cutoff8000 (e i) := by
  let : Fact (3 < bankDegree6977) := ⟨by decide⟩
  let lift : LinearMap.ker (wordMap8000 agreement6977 bankDegree6977 w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source8000 agreement6977 bankDegree6977).subtype.comp (LinearMap.ker _).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; exact toRow.injective hab
  have hdim := (wordMap8000 agreement6977 bankDegree6977 w).finrank_range_add_finrank_ker
  have hcols := finrank_source8000_6977
  have hr := word_rank8000 agreement6977 bankDegree6977 (by decide) w
  have hrc := rankCharge8000_le
  have hker : sourceRank8000 ≤ Module.finrank Geom (LinearMap.ker (wordMap8000 agreement6977 bankDegree6977 w)) := by
    unfold sourceRank8000
    change _ ≤ _ at hr
    change Module.finrank Geom (Source8000 agreement6977 bankDegree6977) = 14145275878012468987681 at hcols
    omega
  refine map_independent_family (V := LinearMap.ker (wordMap8000 agreement6977 bankDegree6977 w))
    (W := Row 4) (n := sourceRank8000) lift hinj (BankRow8000 w cutoff8000) ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds8000 Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel8000 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

/-! ### Symbol-Filtration & Frozen `row4_8000_generic_layers_77` Export -/

private def bankSub8000 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow8000 w T P }
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, K1_13.indexDegree], by simp [shape]⟩,
      fun m hm => by simp at hm, fun m hm => by simp at hm,
      fun i S _ => by simp [atJet]⟩
  add_mem' := by
    intro P Q hP hQ
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · exact Finset.sup_le fun m hm =>
        (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
          (fun hp => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hp).trans hP.1.2.1)
          (fun hq => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hq).trans hQ.1.2.1)
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro m hm
      change (P.coeff m + Q.coeff m).natDegree + _ ≤ T
      have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
      have hdeg := Polynomial.natDegree_add_le (P.coeff m) (Q.coeff m)
      have hP' : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := by
        by_cases hp : m ∈ P.support
        · exact hP.2.1 m hp
        · rw [MvPolynomial.notMem_support_iff.mp hp, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (hp h1).elim
          · exact (Nat.le_add_left _ _).trans (hQ.2.1 m h2)
      have hQ' : (Q.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := by
        by_cases hq : m ∈ Q.support
        · exact hQ.2.1 m hq
        · rw [MvPolynomial.notMem_support_iff.mp hq, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (Nat.le_add_left _ _).trans (hP.2.1 m h1)
          · exact (hq h2).elim
      omega
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.2.2.1 m) (hQ.2.2.1 m)
    · intro i S hS; rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' := by
    intro c P hP
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_smul_le c P).trans hP.1.1
    · exact Finset.sup_le fun m hm =>
        (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) (MvPolynomial.support_smul hm)).trans hP.1.2.1
    · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
        (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · intro m hm
      have hmP : m ∈ P.support := MvPolynomial.support_smul hm
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans (hP.2.1 m hmP)
    · intro m hm; exact hP.2.2.1 m (MvPolynomial.support_smul hm)
    · intro i S hS
      have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
        ext m; simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]
      rw [atJet, hsmul, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private instance bankSub8000_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub8000 w T) := by
  let idx := (Fin 4 → Fin 10668) × Fin (T + 1)
  let phi : bankSub8000 w T →ₗ[Geom] (idx → Geom) :=
    { toFun := fun P p => (P.val.coeff (Finsupp.equivFunOnFinite.symm (fun i => (p.1 i).val))).coeff p.2.val
      map_add' := fun P Q => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  apply Module.Finite.of_injective phi
  intro P Q hPQ
  have hz : phi (P - Q) = 0 := by
    ext p; have hp := congrFun hPQ p
    change ((P.val - Q.val).coeff _).coeff _ = 0
    rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]; exact hp
  apply Subtype.ext; apply sub_eq_zero.mp; apply MvPolynomial.ext; intro m
  change ((P - Q).val).coeff m = 0
  by_contra hnz
  have hm := MvPolynomial.mem_support_iff.mpr hnz
  have hT : (((P - Q).val).coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans ((P - Q).property.2.1 m hm)
  let u : Fin 4 → Fin 10668 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder8000 (T : ℕ) : ℕ := (cutoff8000 - T) / layerWidth8000 + 1

private theorem order_of_contact_8000 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff8000)
    (hw : TrueWeightLE8000 bankDegree6977 P T) (hc : Contact8000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder8000 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6977 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 8000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff8000 - T) / layerWidth8000 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff8000 - T) layerWidth8000
  rw [Nat.mul_comm _ layerWidth8000] at hq
  have hjle : T + layerWidth8000 * j ≤ cutoff8000 := by
    calc T + layerWidth8000 * j ≤ T + layerWidth8000 * ((cutoff8000 - T) / layerWidth8000) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth8000 hj') T
      _ ≤ T + (cutoff8000 - T) := Nat.add_le_add_left hq T
      _ = cutoff8000 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth8000 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977 - i.val) * a) + layerWidth8000 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth8000 * k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro k; by_cases hk : k = 0
          · subst hk; simp
          · simp [Polynomial.coeff_one, hk]
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (e r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ e).coeff r).natDegree ≤
                (bankDegree6977 - a.val) * e + layerWidth8000 * r := by
            intro e
            induction e with
            | zero =>
              intro r; by_cases hr : r = 0
              · subst hr; simp
              · simp [Polynomial.coeff_one, hr]
            | succ e ihe =>
              intro r
              set base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6977 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6977 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (e + 1) =
                  base ^ e * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ e * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihe r; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihe r'
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977 - a.val) + layerWidth8000 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth8000 agreement6977 bankDegree6977; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977 - a.val) * m a + layerWidth8000 * p.1) +
                ((∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth8000 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977 - a.val) * m a + ∑ i ∈ s, (bankDegree6977 - i.val) * m i) +
                layerWidth8000 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977 - i.val) * m i =
          m.sum (fun i a => (bankDegree6977 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 8000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 8000 hcontact j hdegree

private theorem symbol_families_8000 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank8000 ≤ ∑ T ∈ Finset.range (cutoff8000 + 1), r T ∧
      ∀ T ≤ cutoff8000, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow8000 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub8000 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub8000 w T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (m : JetExp) : linF ∣ P.coeff m := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff m) h0
    choose q hq using hdvd
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (q m), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [hq m]
      · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn); simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      BankRow8000 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow8000 w T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape K1_13.indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun m hm => hj m ((hsupp P).symm ▸ hm), ?_⟩
      · intro m hm
        have h := hw m ((hsupp P).symm ▸ hm)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm), hlinDeg] at h
        omega
      · intro i S hS
        have hci := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at hci
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 8000) linF := by
          apply IsCoprime.pow_left
          have hne : x - embed (node i) ≠ 0 := sub_ne_zero.mpr (hx i)
          refine ⟨Polynomial.C (x - embed (node i))⁻¹, -Polynomial.C (x - embed (node i))⁻¹, ?_⟩
          have h1 : (Polynomial.X - Polynomial.C (embed (node i))) - linF =
              Polynomial.C (x - embed (node i)) := by dsimp [linF]; rw [map_sub]; ring
          calc Polynomial.C (x - embed (node i))⁻¹ * (Polynomial.X - Polynomial.C (embed (node i))) +
                -Polynomial.C (x - embed (node i))⁻¹ * linF
              = Polynomial.C (x - embed (node i))⁻¹ * ((Polynomial.X - Polynomial.C (embed (node i))) - linF) := by ring
            _ = Polynomial.C (x - embed (node i))⁻¹ * Polynomial.C (x - embed (node i)) := by rw [h1]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hci
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun m hm => hj m ((hsupp P) ▸ hm), ?_⟩
      · intro m hm
        have hm' : m ∈ P.support := (hsupp P) ▸ hm
        have h := hw m hm'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm'), hlinDeg]
        omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]
        exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    obtain ⟨Q, hQ⟩ := hdiv P.val hP
    apply Subtype.ext; change P.val = 0; rw [← hQ]
    suffices Q = 0 by simp [this]
    apply MvPolynomial.ext; intro m; by_contra hnz
    have hm : m ∈ P.val.support := by rw [← hQ, hsupp]; exact MvPolynomial.mem_support_iff.mpr hnz
    have h := P.property.2.1 m hm
    rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe hnz, hlinDeg] at h; omega
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (bankSub8000 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub8000 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub8000 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub8000 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩, hker_mem P⟩
        map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
        map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
    have hL : Function.Bijective L := by
      have hnz : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
      constructor
      · intro P Q h; apply Subtype.ext
        have heq := congrArg (fun V : LinearMap.ker (bankEval (T + 1)) => V.val.val) h
        change MvPolynomial.C linF * P.val = MvPolynomial.C linF * Q.val at heq
        exact mul_left_cancel₀ hnz heq
      · intro P
        obtain ⟨Q, hQ⟩ := hdiv P.val.val (LinearMap.mem_ker.mp P.property)
        have hmem : BankRow8000 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub8000 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub8000 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub8000 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_8000_primary_rank_77 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub8000 w cutoff8000)) :=
      LinearIndependent.of_comp (bankSub8000 w cutoff8000).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem orderAt_C_mul8000 {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add8000 {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum8000 {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add8000 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt8000 {r : ℕ} (x : Geom) (e : Fin r → Row 4)
    (hli : LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i))) :
    LinearIndependent GenericField
      (fun i => MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  have hex_frac (i : Fin r) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      c i = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex_frac
  let D : Polynomial Geom := ∏ i : Fin r, (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin r) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin r) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  have hp1_ne : p i₁ ≠ 0 := by
    intro hp0
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have : algebraMap (Polynomial Geom) GenericField D * c i₁ = 0 := by rw [← hp_eq i₁, hp0, map_zero]
    exact hi₁ ((mul_eq_zero.mp this).resolve_left hDgen_ne)
  have hsum_row : ∑ i : Fin r, MvPolynomial.C (p i) * e i = 0 := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
      (IsFractionRing.injective (Polynomial Geom) GenericField)
    rw [map_zero, map_sum]
    calc ∑ i : Fin r, MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.C (p i) * e i)
        = ∑ i : Fin r, MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            (c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.map_C, hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
      _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) *
            ∑ i : Fin r, c i • MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (e i) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hc, mul_zero]
  let S : Finset (Fin r) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne⟩⟩
  let mult (i : Fin r) : ℕ := (p i).rootMultiplicity x
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S mult hS
  let k := mult i₀
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hdvd (i : Fin r) : linF ^ k ∣ p i := by
    by_cases h0 : p i = 0
    · rw [h0]; exact dvd_zero _
    · have hk : k ≤ (p i).rootMultiplicity x := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact (pow_dvd_pow linF hk).trans (Polynomial.pow_rootMultiplicity_dvd (p i) x)
  choose q hq using hdvd
  have hsum_q : ∑ i : Fin r, MvPolynomial.C (q i) * e i = 0 := by
    have hpow_ne : (MvPolynomial.C (linF ^ k) : Row 4) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using pow_ne_zero k hlinNe
    apply mul_left_cancel₀ hpow_ne
    rw [mul_zero, Finset.mul_sum]
    convert hsum_row using 2 with i
    rw [← mul_assoc, ← MvPolynomial.C_mul, ← hq i]
  have hqi0 : (q i₀).eval x ≠ 0 := by
    intro hroot
    have hlin_dvd : linF ∣ q i₀ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hpow1 : linF ^ (k + 1) ∣ p i₀ := by rw [hq i₀, pow_succ]; exact mul_dvd_mul_left (linF ^ k) hlin_dvd
    have hp0 : p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hpow1
    dsimp [k, mult] at hle; omega
  have hsym0 : ∑ i : Fin r, ((q i).eval x) • K1_13_3.symbolAt x (e i) = 0 := by
    have h0 := congrArg (K1_13_3.symbolAt x) hsum_q
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with i
    rw [map_mul, MvPolynomial.smul_eq_C_mul]
    congr 1; simp [K1_13_3.symbolAt, MvPolynomial.map_C]
  exact hqi0 (Fintype.linearIndependent_iff.mp hli (fun i => (q i).eval x) hsym0 i₀)

/-- Frozen `m_p = 8000` `Row 4` Generic-Field layer filtration at `69.77`:
    gives `d : ℕ → ℕ` with `layerNeed8000 = 2,873,793,114,165,312 ≤ ∑ r ∈ Icc 1 31095, d r`
    (`L_4 = 120.176529` layers), `∀ r, d r ≤ symCount8000 = 23,913,097,986,534`,
    and for each `r ∈ Icc 1 31095`, a `GenericField`-subspace `U r ⊆ restrictSupport GenericField jetColumns8000`
    of dimension `d r` whose nonzero elements clear denominators to `Row 4` polynomials of `OrderAt ≥ r`. -/
theorem row4_8000_generic_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000, d r ∧
      (∀ r, d r ≤ symCount8000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder8000,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns8000) ∧
        ∀ P ∈ U r, P ≠ 0 →
          ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
            (∃ c : Polynomial Geom, c ≠ 0 ∧
              MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
                MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
            (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h =>
    hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_8000 w x hx'
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [phi]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩⟩
      have : (N - T) / W ≤ N / W := Nat.div_le_div_right (by omega); omega
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hmod : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hdiv : (N - T1) / W = (N - T2) / W := by
        have := congrArg Prod.snd heq; dsimp only [phi] at this; omega
      have h1' := Nat.div_add_mod (N - T1) W
      have h2' := Nat.div_add_mod (N - T2) W
      rw [hdiv, hmod] at h1'; omega
    have hval_phi (T : ℕ) (hT : T ∈ Finset.range (N + 1)) : valG (phi T).1 (phi T).2 = rT T := by
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [valG, phi]
      have hdm : ((N - T) / W) * W + (N - T) % W = N - T := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (N - T) W
      have hsub1 : (N - T) / W + 1 - 1 = (N - T) / W := rfl
      have hle' : N - T ≤ N := Nat.sub_le N T
      rw [hsub1, hdm]; simp only [hle', ite_true]; congr 1; omega
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 :=
            Finset.sum_congr rfl fun T hT => (hval_phi T hT).symm
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := cutoff8000 - ((r - 1) * layerWidth8000 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth8000 + u ≤ cutoff8000 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff8000 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth8000, ∑ r ∈ Finset.Icc 1 maxOrder8000, val u r :=
    hpart_gen cutoff8000 layerWidth8000 maxOrder8000 (by decide) (by decide)
  have hex_u : ∃ u ∈ Finset.range layerWidth8000,
      layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth8000, ∑ r ∈ Finset.Icc 1 maxOrder8000, val u r ≤
        layerWidth8000 * (layerNeed8000 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth8000, (layerNeed8000 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth8000 * (layerNeed8000 - 1) := by simp
    have hgt : layerWidth8000 * (layerNeed8000 - 1) < sourceRank8000 := by decide
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth8000 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder8000 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000)
      (hle : (r - 1) * layerWidth8000 + u₀ ≤ cutoff8000) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder8000 then
      if hle : (r - 1) * layerWidth8000 + u₀ ≤ cutoff8000 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000) (i : Fin (d r)) :
      BankRow8000 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth8000 + u₀ ≤ cutoff8000 := by
    have hle : (r - 1) * layerWidth8000 + u₀ ≤ cutoff8000 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth8000 + u₀ ≤ cutoff8000
    · apply linearIndependent_generic_of_symbolAt8000 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns8000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents8000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  refine ⟨d, U, ?_, ?_, ?_⟩
  · refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder8000
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns8000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns8000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns8000_card] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      exact hdim ▸ hfin
    · dsimp only [d]; simp only [hr, ite_false]; exact Nat.zero_le _
  · intro r hr
    refine ⟨by rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin], hsupp_gen r hr, ?_⟩
    intro P hP hPne
    rw [Submodule.mem_span_range_iff_exists_fun] at hP
    obtain ⟨c, hc⟩ := hP
    have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        c i = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
      exact ⟨num, den, h.symm⟩
    choose num den hden using hex_frac
    let D : Polynomial Geom := ∏ i : Fin (d r), (den i).1
    have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
    let p (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have hp_eq (i : Fin (d r)) : algebraMap (Polynomial Geom) GenericField (p i) =
        algebraMap (Polynomial Geom) GenericField D * c i := by
      rw [hden i]
      have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
          (nonZeroDivisors.ne_zero (den i).2)
      apply mul_right_cancel₀ hden_ne
      calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
          = algebraMap (Polynomial Geom) GenericField (num i) *
              (algebraMap (Polynomial Geom) GenericField (den i).1 *
                algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
            simp only [p, map_mul]; ring
        _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
            rw [← map_mul, ← hD_split]
        _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
              IsLocalization.mk' GenericField (num i) (den i)) := by
            rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
        _ = _ := by ring
    let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (p i) * rowGen r i
    have hQmap : toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * P := by
      simp only [Q, toG, map_sum, map_mul, MvPolynomial.map_C]
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have hQne : Q ≠ 0 := by
      intro h0; dsimp only [toG] at hQmap; rw [h0, map_zero] at hQmap
      exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hDgen_ne) hPne hQmap.symm
    have hQsupp : Q.support = P.support := by
      ext m
      have hinj := IsFractionRing.injective (Polynomial Geom) GenericField
      simp only [MvPolynomial.mem_support_iff, ne_eq]
      have hc' := congrArg (fun R => R.coeff m) hQmap
      simp only [toG, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hc'
      constructor
      · intro hqm hpm; apply hqm
        have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [hc', hpm, mul_zero]
        exact hinj (this.trans (map_zero _).symm)
      · intro hpm hqm; apply hpm
        rw [hqm, map_zero] at hc'
        exact (mul_eq_zero.mp hc'.symm).resolve_left hDgen_ne
    refine ⟨Q, hQne, hQsupp, ⟨D, hDne, hQmap⟩, ?_⟩
    intro γ hγ
    apply orderAt_sum8000
    intro i _
    apply orderAt_C_mul8000
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977 :=
      Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_8000 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder8000 (Tof u₀ r) = r := by
      unfold RequiredOrder8000; dsimp only [Tof]
      have hsub : cutoff8000 - (cutoff8000 - ((r - 1) * layerWidth8000 + u₀)) =
          (r - 1) * layerWidth8000 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth8000 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < layerWidth8000), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

/-! ### `h ≤ 2354` (`D = 133,425`) Export (`row4_8000_generic_layers_77_2354`) -/

abbrev bankDegree6977_2354 : ℕ := 133425
abbrev layerWidth8000_2354 : ℕ := agreement6977 - bankDegree6977_2354 + 3
abbrev maxOrder8000_2354 : ℕ := 31084
abbrev sourceRank8000_2354 : ℕ := 135263255442664391569
abbrev layerNeed8000_2354 : ℕ := 2925243413552431

def BankRow8000_2354 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox8000 ∧ TrueWeightLE8000 bankDegree6977_2354 P T ∧
    JetsBounded8000 P ∧ Contact8000 w P

private theorem finrank_source8000_6977_2354 :
    Module.finrank Geom (Source8000 agreement6977 bankDegree6977_2354) = 14147700920545956004753 := by
  rw [exact_finrank8000 179662 133425 (by decide) (by decide) (by decide)]

theorem row4_8000_primary_rank_77_2354 (w : I → K) :
    ∃ e : Fin sourceRank8000_2354 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow8000_2354 w cutoff8000 (e i) := by
  let : Fact (3 < bankDegree6977_2354) := ⟨by decide⟩
  let lift : LinearMap.ker (wordMap8000 agreement6977 bankDegree6977_2354 w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source8000 agreement6977 bankDegree6977_2354).subtype.comp (LinearMap.ker _).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; exact toRow.injective hab
  have hdim := (wordMap8000 agreement6977 bankDegree6977_2354 w).finrank_range_add_finrank_ker
  have hcols := finrank_source8000_6977_2354
  have hr := word_rank8000 agreement6977 bankDegree6977_2354 (by decide) w
  have hrc := rankCharge8000_le
  have hker : sourceRank8000_2354 ≤
      Module.finrank Geom (LinearMap.ker (wordMap8000 agreement6977 bankDegree6977_2354 w)) := by
    have hr2 : Module.finrank Geom (LinearMap.range (wordMap8000 agreement6977 bankDegree6977_2354 w)) ≤
        262144 * 53453207645810286 := hr.trans (Nat.mul_le_mul_left 262144 hrc)
    have hsum : sourceRank8000_2354 + 262144 * 53453207645810286 = 14147700920545956004753 := by
      unfold sourceRank8000_2354; rfl
    have htot : Module.finrank Geom (LinearMap.range (wordMap8000 agreement6977 bankDegree6977_2354 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap8000 agreement6977 bankDegree6977_2354 w)) = 14147700920545956004753 :=
      hdim.trans hcols
    have hle : Module.finrank Geom (LinearMap.range (wordMap8000 agreement6977 bankDegree6977_2354 w)) +
        sourceRank8000_2354 ≤
        Module.finrank Geom (LinearMap.range (wordMap8000 agreement6977 bankDegree6977_2354 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap8000 agreement6977 bankDegree6977_2354 w)) := by
      rw [htot, ← hsum, Nat.add_comm]
      exact Nat.add_le_add_left hr2 sourceRank8000_2354
    exact Nat.le_of_add_le_add_left hle
  refine map_independent_family (V := LinearMap.ker (wordMap8000 agreement6977 bankDegree6977_2354 w))
    (W := Row 4) (n := sourceRank8000_2354) lift hinj (BankRow8000_2354 w cutoff8000) ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds8000 Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel8000 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

private def bankSub8000_2354 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow8000_2354 w T P }
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, K1_13.indexDegree], by simp [shape]⟩,
      fun m hm => by simp at hm, fun m hm => by simp at hm,
      fun i S _ => by simp [atJet]⟩
  add_mem' := by
    intro P Q hP hQ
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · exact Finset.sup_le fun m hm =>
        (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
          (fun hp => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hp).trans hP.1.2.1)
          (fun hq => (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) hq).trans hQ.1.2.1)
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro m hm
      change (P.coeff m + Q.coeff m).natDegree + _ ≤ T
      have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
      have hdeg := Polynomial.natDegree_add_le (P.coeff m) (Q.coeff m)
      have hP' : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) ≤ T := by
        by_cases hp : m ∈ P.support
        · exact hP.2.1 m hp
        · rw [MvPolynomial.notMem_support_iff.mp hp, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (hp h1).elim
          · exact (Nat.le_add_left _ _).trans (hQ.2.1 m h2)
      have hQ' : (Q.coeff m).natDegree + m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) ≤ T := by
        by_cases hq : m ∈ Q.support
        · exact hQ.2.1 m hq
        · rw [MvPolynomial.notMem_support_iff.mp hq, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (Nat.le_add_left _ _).trans (hP.2.1 m h1)
          · exact (hq h2).elim
      omega
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.2.2.1 m) (hQ.2.2.1 m)
    · intro i S hS; rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' := by
    intro c P hP
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_smul_le c P).trans hP.1.1
    · exact Finset.sup_le fun m hm =>
        (Finset.le_sup (f := fun m : JetExp => m.sum (fun i a => i.val * a)) (MvPolynomial.support_smul hm)).trans hP.1.2.1
    · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
        (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul hm)).trans hP.1.2.2
    · intro m hm
      have hmP : m ∈ P.support := MvPolynomial.support_smul hm
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans (hP.2.1 m hmP)
    · intro m hm; exact hP.2.2.1 m (MvPolynomial.support_smul hm)
    · intro i S hS
      have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
        ext m; simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]
      rw [atJet, hsmul, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private instance bankSub8000_2354_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub8000_2354 w T) := by
  let idx := (Fin 4 → Fin 10668) × Fin (T + 1)
  let phi : bankSub8000_2354 w T →ₗ[Geom] (idx → Geom) :=
    { toFun := fun P p => (P.val.coeff (Finsupp.equivFunOnFinite.symm (fun i => (p.1 i).val))).coeff p.2.val
      map_add' := fun P Q => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  apply Module.Finite.of_injective phi
  intro P Q hPQ
  have hz : phi (P - Q) = 0 := by
    ext p; have hp := congrFun hPQ p
    change ((P.val - Q.val).coeff _).coeff _ = 0
    rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]; exact hp
  apply Subtype.ext; apply sub_eq_zero.mp; apply MvPolynomial.ext; intro m
  change ((P - Q).val).coeff m = 0
  by_contra hnz
  have hm := MvPolynomial.mem_support_iff.mpr hnz
  have hT : (((P - Q).val).coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans ((P - Q).property.2.1 m hm)
  let u : Fin 4 → Fin 10668 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder8000_2354 (T : ℕ) : ℕ := (cutoff8000 - T) / layerWidth8000_2354 + 1

private theorem order_of_contact_8000_2354 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff8000)
    (hw : TrueWeightLE8000 bankDegree6977_2354 P T) (hc : Contact8000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977_2354)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder8000_2354 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6977 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 8000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff8000 - T) / layerWidth8000_2354 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff8000 - T) layerWidth8000_2354
  rw [Nat.mul_comm _ layerWidth8000_2354] at hq
  have hjle : T + layerWidth8000_2354 * j ≤ cutoff8000 := by
    calc T + layerWidth8000_2354 * j ≤ T + layerWidth8000_2354 * ((cutoff8000 - T) / layerWidth8000_2354) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth8000_2354 hj') T
      _ ≤ T + (cutoff8000 - T) := Nat.add_le_add_left hq T
      _ = cutoff8000 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth8000_2354 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) + layerWidth8000_2354 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) + layerWidth8000_2354 * k := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro k; by_cases hk : k = 0
          · subst hk; simp
          · simp [Polynomial.coeff_one, hk]
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (e r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ e).coeff r).natDegree ≤
                (bankDegree6977_2354 - a.val) * e + layerWidth8000_2354 * r := by
            intro e
            induction e with
            | zero =>
              intro r; by_cases hr : r = 0
              · subst hr; simp
              · simp [Polynomial.coeff_one, hr]
            | succ e ihe =>
              intro r
              set base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6977_2354 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6977 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (e + 1) =
                  base ^ e * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ e * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihe r; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihe r'
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977_2354 - a.val) + layerWidth8000_2354 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth8000_2354 agreement6977 bankDegree6977_2354; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977_2354 - a.val) * m a + layerWidth8000_2354 * p.1) +
                ((∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) + layerWidth8000_2354 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977_2354 - a.val) * m a + ∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) +
                layerWidth8000_2354 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977_2354 - i.val) * m i =
          m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 8000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 8000 hcontact j hdegree

private theorem symbol_families_8000_2354 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank8000_2354 ≤ ∑ T ∈ Finset.range (cutoff8000 + 1), r T ∧
      ∀ T ≤ cutoff8000, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow8000_2354 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub8000_2354 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub8000_2354 w T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (m : JetExp) : linF ∣ P.coeff m := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff m) h0
    choose q hq using hdvd
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (q m), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [hq m]
      · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn); simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp hm).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      BankRow8000_2354 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow8000_2354 w T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape K1_13.indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun m hm => hj m ((hsupp P).symm ▸ hm), ?_⟩
      · intro m hm
        have h := hw m ((hsupp P).symm ▸ hm)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm), hlinDeg] at h
        omega
      · intro i S hS
        have hci := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at hci
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 8000) linF := by
          apply IsCoprime.pow_left
          have hne : x - embed (node i) ≠ 0 := sub_ne_zero.mpr (hx i)
          refine ⟨Polynomial.C (x - embed (node i))⁻¹, -Polynomial.C (x - embed (node i))⁻¹, ?_⟩
          have h1 : (Polynomial.X - Polynomial.C (embed (node i))) - linF =
              Polynomial.C (x - embed (node i)) := by dsimp [linF]; rw [map_sub]; ring
          calc Polynomial.C (x - embed (node i))⁻¹ * (Polynomial.X - Polynomial.C (embed (node i))) +
                -Polynomial.C (x - embed (node i))⁻¹ * linF
              = Polynomial.C (x - embed (node i))⁻¹ * ((Polynomial.X - Polynomial.C (embed (node i))) - linF) := by ring
            _ = Polynomial.C (x - embed (node i))⁻¹ * Polynomial.C (x - embed (node i)) := by rw [h1]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hci
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun m hm => hj m ((hsupp P) ▸ hm), ?_⟩
      · intro m hm
        have hm' : m ∈ P.support := (hsupp P) ▸ hm
        have h := hw m hm'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp hm'), hlinDeg]
        omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]
        exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hP
    obtain ⟨Q, hQ⟩ := hdiv P.val hP
    apply Subtype.ext; change P.val = 0; rw [← hQ]
    suffices Q = 0 by simp [this]
    apply MvPolynomial.ext; intro m; by_contra hnz
    have hm : m ∈ P.val.support := by rw [← hQ, hsupp]; exact MvPolynomial.mem_support_iff.mpr hnz
    have h := P.property.2.1 m hm
    rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe hnz, hlinDeg] at h; omega
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (bankSub8000_2354 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub8000_2354 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub8000_2354 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub8000_2354 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩, hker_mem P⟩
        map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
        map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
    have hL : Function.Bijective L := by
      have hnz : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
      constructor
      · intro P Q h; apply Subtype.ext
        have heq := congrArg (fun V : LinearMap.ker (bankEval (T + 1)) => V.val.val) h
        change MvPolynomial.C linF * P.val = MvPolynomial.C linF * Q.val at heq
        exact mul_left_cancel₀ hnz heq
      · intro P
        obtain ⟨Q, hQ⟩ := hdiv P.val.val (LinearMap.mem_ker.mp P.property)
        have hmem : BankRow8000_2354 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub8000_2354 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub8000_2354 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub8000_2354 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_8000_primary_rank_77_2354 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub8000_2354 w cutoff8000)) :=
      LinearIndependent.of_comp (bankSub8000_2354 w cutoff8000).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

/-- `m_p = 8000` `Row 4` Generic-Field layer filtration at `69.77` with `h ≤ 2354` (`D = 133,425`). -/
theorem row4_8000_generic_layers_77_2354 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6977_2354) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      layerNeed8000_2354 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000_2354, d r ∧
      (∀ r, d r ≤ symCount8000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder8000_2354,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns8000) ∧
        ∀ P ∈ U r, P ≠ 0 →
          ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
            (∃ c : Polynomial Geom, c ≠ 0 ∧
              MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q =
                MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
            (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h =>
    hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_8000_2354 w x hx'
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [phi]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩⟩
      have : (N - T) / W ≤ N / W := Nat.div_le_div_right (by omega); omega
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hmod : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hdiv : (N - T1) / W = (N - T2) / W := by
        have := congrArg Prod.snd heq; dsimp only [phi] at this; omega
      have h1' := Nat.div_add_mod (N - T1) W
      have h2' := Nat.div_add_mod (N - T2) W
      rw [hdiv, hmod] at h1'; omega
    have hval_phi (T : ℕ) (hT : T ∈ Finset.range (N + 1)) : valG (phi T).1 (phi T).2 = rT T := by
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      dsimp only [valG, phi]
      have hdm : ((N - T) / W) * W + (N - T) % W = N - T := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (N - T) W
      have hsub1 : (N - T) / W + 1 - 1 = (N - T) / W := rfl
      have hle' : N - T ≤ N := Nat.sub_le N T
      rw [hsub1, hdm]; simp only [hle', ite_true]; congr 1; omega
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 :=
            Finset.sum_congr rfl fun T hT => (hval_phi T hT).symm
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := cutoff8000 - ((r - 1) * layerWidth8000_2354 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth8000_2354 + u ≤ cutoff8000 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff8000 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth8000_2354, ∑ r ∈ Finset.Icc 1 maxOrder8000_2354, val u r :=
    hpart_gen cutoff8000 layerWidth8000_2354 maxOrder8000_2354 (by decide) (by decide)
  have hex_u : ∃ u ∈ Finset.range layerWidth8000_2354,
      layerNeed8000_2354 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000_2354, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth8000_2354, ∑ r ∈ Finset.Icc 1 maxOrder8000_2354, val u r ≤
        layerWidth8000_2354 * (layerNeed8000_2354 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth8000_2354, (layerNeed8000_2354 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth8000_2354 * (layerNeed8000_2354 - 1) := by simp
    have hgt : layerWidth8000_2354 * (layerNeed8000_2354 - 1) < sourceRank8000_2354 := by decide
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth8000_2354 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder8000_2354 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000_2354)
      (hle : (r - 1) * layerWidth8000_2354 + u₀ ≤ cutoff8000) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder8000_2354 then
      if hle : (r - 1) * layerWidth8000_2354 + u₀ ≤ cutoff8000 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000_2354) (i : Fin (d r)) :
      BankRow8000_2354 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth8000_2354 + u₀ ≤ cutoff8000 := by
    have hle : (r - 1) * layerWidth8000_2354 + u₀ ≤ cutoff8000 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000_2354) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth8000_2354 + u₀ ≤ cutoff8000
    · apply linearIndependent_generic_of_symbolAt8000 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder8000_2354) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns8000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents8000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  refine ⟨d, U, ?_, ?_, ?_⟩
  · refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder8000_2354
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns8000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns8000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns8000_card] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      exact hdim ▸ hfin
    · dsimp only [d]; simp only [hr, ite_false]; exact Nat.zero_le _
  · intro r hr
    refine ⟨by rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin], hsupp_gen r hr, ?_⟩
    intro P hP hPne
    rw [Submodule.mem_span_range_iff_exists_fun] at hP
    obtain ⟨c, hc⟩ := hP
    have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        c i = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
      exact ⟨num, den, h.symm⟩
    choose num den hden using hex_frac
    let D : Polynomial Geom := ∏ i : Fin (d r), (den i).1
    have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
    let p (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have hp_eq (i : Fin (d r)) : algebraMap (Polynomial Geom) GenericField (p i) =
        algebraMap (Polynomial Geom) GenericField D * c i := by
      rw [hden i]
      have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
          (nonZeroDivisors.ne_zero (den i).2)
      apply mul_right_cancel₀ hden_ne
      calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
          = algebraMap (Polynomial Geom) GenericField (num i) *
              (algebraMap (Polynomial Geom) GenericField (den i).1 *
                algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
            simp only [p, map_mul]; ring
        _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
            rw [← map_mul, ← hD_split]
        _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
              IsLocalization.mk' GenericField (num i) (den i)) := by
            rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
        _ = _ := by ring
    let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (p i) * rowGen r i
    have hQmap : toG Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * P := by
      simp only [Q, toG, map_sum, map_mul, MvPolynomial.map_C]
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    have hDgen_ne : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    have hQne : Q ≠ 0 := by
      intro h0; dsimp only [toG] at hQmap; rw [h0, map_zero] at hQmap
      exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hDgen_ne) hPne hQmap.symm
    have hQsupp : Q.support = P.support := by
      ext m
      have hinj := IsFractionRing.injective (Polynomial Geom) GenericField
      simp only [MvPolynomial.mem_support_iff, ne_eq]
      have hc' := congrArg (fun R => R.coeff m) hQmap
      simp only [toG, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hc'
      constructor
      · intro hqm hpm; apply hqm
        have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [hc', hpm, mul_zero]
        exact hinj (this.trans (map_zero _).symm)
      · intro hpm hqm; apply hpm
        rw [hqm, map_zero] at hc'
        exact (mul_eq_zero.mp hc'.symm).resolve_left hDgen_ne
    refine ⟨Q, hQne, hQsupp, ⟨D, hDne, hQmap⟩, ?_⟩
    intro γ hγ
    apply orderAt_sum8000
    intro i _
    apply orderAt_C_mul8000
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977_2354 :=
      Polynomial.natDegree_map_le.trans (hdeg γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_8000_2354 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder8000_2354 (Tof u₀ r) = r := by
      unfold RequiredOrder8000_2354; dsimp only [Tof]
      have hsub : cutoff8000 - (cutoff8000 - ((r - 1) * layerWidth8000_2354 + u₀)) =
          (r - 1) * layerWidth8000_2354 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth8000_2354 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < layerWidth8000_2354), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

end

end Koala6978.Jet4.Row4Bank8000

end

-- merged module: Jet4_Subcase2bCertBase
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Pure-`ℕ`/`ℤ` Certificate Base & Soundness Engine for `m_p = 8000` `Subcase 2b` (`Jet4_Subcase2bCertBase`)

Provides all pure-`ℕ`/`ℤ` executable certificate primitives and their kernel-checked soundness theorems
for Operation Mog-6977 (`A = 179,662`, `D = 133,441`, locked `Jet4_PrimaryRow4_8000` primary bank):
1. **Section 1 (`CapTable8000`):** Exact closed-form piecewise-linear superadditive `capW8000`
   (`capW8000 560 = 27300` in units of `CAP_UNIT = 10^13`, i.e., `273.00 × 10^15`), monotonicity,
   superadditivity, and `capInv8000`.
2. **Section 2 (`AmbientCounting8000`):** Exact `O(1)` 8-block Riemann lower/upper bounds
   `ambCount8000_lb` / `ambCount8000_ub` on `|jetColumns8000 ∩ Box₄(B, J, T)|` and full soundness proofs.
3. **Section 3 (`CopositivityAndSubcones`):** Pure-`ℤ` 3×3 copositivity checker `checkCopos3` +
   27-subcone simplicial decomposition of `{(b, j, t) : 3*t ≤ j ∧ j - t ≤ 2*b}`.
4. **Section 4 (`BilinearBA8000`):** Chamber shape lifting `chShape`, `g0Box`, and exact `B_A` wrappers.
-/

namespace Koala6978.Jet4.Subcase2bCertBase

open Finset
open K1_13 (Shape InBox)
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp gradeWeight oldWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns capped_card mem_cappedColumns)
open Koala6978.Jet4.Row4Bank8000 (cap8000 cap8000_antitone jetExponents8000 jetExponents8000_finite
  jetColumns8000 jetColumns8000_card symCount8000 layerNeed8000)
open Koala6978.Jet4.Subcase2bCore (B_A B_A_symm B_A_mono B_A_mono_left B_A_mono_right
  B_A_add_left B_A_add_right ambientMixZ ambientMix_eq_toNat ambientMixZ_nonneg
  bentGraph77 bentLift77 linWeight)
open scoped BigOperators

/-! ## Section 1: Exact Superadditive Integer Induction Cap `capW8000` -/

abbrev CAP_UNIT : ℕ := 10000000000000
abbrev W_MAX : ℕ := 559
abbrev CW_KILL : ℕ := 560
abbrev SCALE_A : ℕ := 1000000000
abbrev EX_DEN : ℕ := 10000
abbrev S4_8000 : ℕ := 23913097986534
abbrev NEED_8000 : ℕ := 2873793114165312
abbrev B_MAX8000 : ℕ := 10667
abbrev J_MAX8000 : ℕ := 4667
abbrev T_MAX8000 : ℕ := 1390
abbrev Q0_8000 : ℕ := 9200

/-- Exact dual-optimal superadditive cap function (`v6`, O(log 560) = 9-comparison BST,
units of `10^13`, `capW8000 560 = 27440`, `mv = 0`, `sv = 0`, `0` Type-A fails on `W ≤ 270`, `0` Pers fails). -/
private def capW_blk0 (w : ℕ) : ℕ := (if w ≤ 15 then (if w ≤ 7 then (if w ≤ 3 then (if w ≤ 1 then (if w ≤ 0 then 0 else 1) else (if w ≤ 2 then 2 else 3)) else (if w ≤ 5 then (if w ≤ 4 then 4 else 5) else (if w ≤ 6 then 6 else 7))) else (if w ≤ 11 then (if w ≤ 9 then (if w ≤ 8 then 8 else 9) else (if w ≤ 10 then 10 else 11)) else (if w ≤ 13 then (if w ≤ 12 then 12 else 13) else (if w ≤ 14 then 14 else 15)))) else (if w ≤ 23 then (if w ≤ 19 then (if w ≤ 17 then (if w ≤ 16 then 16 else 17) else (if w ≤ 18 then 18 else 19)) else (if w ≤ 21 then (if w ≤ 20 then 20 else 21) else (if w ≤ 22 then 22 else 23))) else (if w ≤ 27 then (if w ≤ 25 then (if w ≤ 24 then 24 else 25) else (if w ≤ 26 then 26 else 27)) else (if w ≤ 29 then (if w ≤ 28 then 28 else 29) else (if w ≤ 30 then 30 else 31)))))
private def capW_blk1 (w : ℕ) : ℕ := (if w ≤ 47 then (if w ≤ 39 then (if w ≤ 35 then (if w ≤ 33 then (if w ≤ 32 then 32 else 33) else (if w ≤ 34 then 34 else 35)) else (if w ≤ 37 then (if w ≤ 36 then 36 else 37) else (if w ≤ 38 then 38 else 39))) else (if w ≤ 43 then (if w ≤ 41 then (if w ≤ 40 then 40 else 41) else (if w ≤ 42 then 42 else 43)) else (if w ≤ 45 then (if w ≤ 44 then 44 else 45) else (if w ≤ 46 then 46 else 47)))) else (if w ≤ 55 then (if w ≤ 51 then (if w ≤ 49 then (if w ≤ 48 then 48 else 49) else (if w ≤ 50 then 50 else 51)) else (if w ≤ 53 then (if w ≤ 52 then 52 else 53) else (if w ≤ 54 then 54 else 55))) else (if w ≤ 59 then (if w ≤ 57 then (if w ≤ 56 then 56 else 57) else (if w ≤ 58 then 58 else 59)) else (if w ≤ 61 then (if w ≤ 60 then 60 else 140) else (if w ≤ 62 then 220 else 300)))))
private def capW_blk2 (w : ℕ) : ℕ := (if w ≤ 79 then (if w ≤ 71 then (if w ≤ 67 then (if w ≤ 65 then (if w ≤ 64 then 380 else 460) else (if w ≤ 66 then 540 else 620)) else (if w ≤ 69 then (if w ≤ 68 then 700 else 780) else (if w ≤ 70 then 860 else 940))) else (if w ≤ 75 then (if w ≤ 73 then (if w ≤ 72 then 1020 else 1100) else (if w ≤ 74 then 1180 else 1260)) else (if w ≤ 77 then (if w ≤ 76 then 1340 else 1420) else (if w ≤ 78 then 1500 else 1580)))) else (if w ≤ 87 then (if w ≤ 83 then (if w ≤ 81 then (if w ≤ 80 then 1660 else 1740) else (if w ≤ 82 then 1820 else 1900)) else (if w ≤ 85 then (if w ≤ 84 then 1980 else 2060) else (if w ≤ 86 then 2140 else 2178))) else (if w ≤ 91 then (if w ≤ 89 then (if w ≤ 88 then 2216 else 2254) else (if w ≤ 90 then 2292 else 2293)) else (if w ≤ 93 then (if w ≤ 92 then 2294 else 2295) else (if w ≤ 94 then 2296 else 2297)))))
private def capW_blk3 (w : ℕ) : ℕ := (if w ≤ 111 then (if w ≤ 103 then (if w ≤ 99 then (if w ≤ 97 then (if w ≤ 96 then 2298 else 2299) else (if w ≤ 98 then 2300 else 2301)) else (if w ≤ 101 then (if w ≤ 100 then 2302 else 2303) else (if w ≤ 102 then 2304 else 2305))) else (if w ≤ 107 then (if w ≤ 105 then (if w ≤ 104 then 2306 else 2307) else (if w ≤ 106 then 2308 else 2309)) else (if w ≤ 109 then (if w ≤ 108 then 2310 else 2311) else (if w ≤ 110 then 2312 else 2313)))) else (if w ≤ 119 then (if w ≤ 115 then (if w ≤ 113 then (if w ≤ 112 then 2314 else 2315) else (if w ≤ 114 then 2316 else 2317)) else (if w ≤ 117 then (if w ≤ 116 then 2318 else 2319) else (if w ≤ 118 then 2320 else 2321))) else (if w ≤ 123 then (if w ≤ 121 then (if w ≤ 120 then 2322 else 2323) else (if w ≤ 122 then 2324 else 2325)) else (if w ≤ 125 then (if w ≤ 124 then 2326 else 2327) else (if w ≤ 126 then 2328 else 2329)))))
private def capW_blk4 (w : ℕ) : ℕ := (if w ≤ 143 then (if w ≤ 135 then (if w ≤ 131 then (if w ≤ 129 then (if w ≤ 128 then 2330 else 2331) else (if w ≤ 130 then 2332 else 2333)) else (if w ≤ 133 then (if w ≤ 132 then 2334 else 2335) else (if w ≤ 134 then 2336 else 2337))) else (if w ≤ 139 then (if w ≤ 137 then (if w ≤ 136 then 2338 else 2339) else (if w ≤ 138 then 2340 else 2341)) else (if w ≤ 141 then (if w ≤ 140 then 2342 else 2343) else (if w ≤ 142 then 2344 else 2345)))) else (if w ≤ 151 then (if w ≤ 147 then (if w ≤ 145 then (if w ≤ 144 then 2346 else 2347) else (if w ≤ 146 then 2348 else 2349)) else (if w ≤ 149 then (if w ≤ 148 then 2360 else 2440) else (if w ≤ 150 then 2520 else 2600))) else (if w ≤ 155 then (if w ≤ 153 then (if w ≤ 152 then 2680 else 2760) else (if w ≤ 154 then 2840 else 2920)) else (if w ≤ 157 then (if w ≤ 156 then 3000 else 3080) else (if w ≤ 158 then 3160 else 3240)))))
private def capW_blk5 (w : ℕ) : ℕ := (if w ≤ 175 then (if w ≤ 167 then (if w ≤ 163 then (if w ≤ 161 then (if w ≤ 160 then 3320 else 3400) else (if w ≤ 162 then 3480 else 3560)) else (if w ≤ 165 then (if w ≤ 164 then 3640 else 3720) else (if w ≤ 166 then 3800 else 3880))) else (if w ≤ 171 then (if w ≤ 169 then (if w ≤ 168 then 3960 else 4040) else (if w ≤ 170 then 4120 else 4200)) else (if w ≤ 173 then (if w ≤ 172 then 4280 else 4318) else (if w ≤ 174 then 4356 else 4394)))) else (if w ≤ 183 then (if w ≤ 179 then (if w ≤ 177 then (if w ≤ 176 then 4432 else 4470) else (if w ≤ 178 then 4508 else 4546)) else (if w ≤ 181 then (if w ≤ 180 then 4584 else 4585) else (if w ≤ 182 then 4586 else 4587))) else (if w ≤ 187 then (if w ≤ 185 then (if w ≤ 184 then 4588 else 4589) else (if w ≤ 186 then 4590 else 4591)) else (if w ≤ 189 then (if w ≤ 188 then 4592 else 4593) else (if w ≤ 190 then 4594 else 4595)))))
private def capW_blk6 (w : ℕ) : ℕ := (if w ≤ 207 then (if w ≤ 199 then (if w ≤ 195 then (if w ≤ 193 then (if w ≤ 192 then 4596 else 4597) else (if w ≤ 194 then 4598 else 4599)) else (if w ≤ 197 then (if w ≤ 196 then 4600 else 4601) else (if w ≤ 198 then 4602 else 4603))) else (if w ≤ 203 then (if w ≤ 201 then (if w ≤ 200 then 4604 else 4605) else (if w ≤ 202 then 4606 else 4607)) else (if w ≤ 205 then (if w ≤ 204 then 4608 else 4609) else (if w ≤ 206 then 4610 else 4630)))) else (if w ≤ 215 then (if w ≤ 211 then (if w ≤ 209 then (if w ≤ 208 then 4700 else 4767) else (if w ≤ 210 then 4833 else 4902)) else (if w ≤ 213 then (if w ≤ 212 then 4969 else 5037) else (if w ≤ 214 then 5108 else 5183))) else (if w ≤ 219 then (if w ≤ 217 then (if w ≤ 216 then 5257 else 5330) else (if w ≤ 218 then 5403 else 5476)) else (if w ≤ 221 then (if w ≤ 220 then 5548 else 5622) else (if w ≤ 222 then 5696 else 5777)))))
private def capW_blk7 (w : ℕ) : ℕ := (if w ≤ 239 then (if w ≤ 231 then (if w ≤ 227 then (if w ≤ 225 then (if w ≤ 224 then 5858 else 5937) else (if w ≤ 226 then 6017 else 6096)) else (if w ≤ 229 then (if w ≤ 228 then 6175 else 6254) else (if w ≤ 230 then 6334 else 6420))) else (if w ≤ 235 then (if w ≤ 233 then (if w ≤ 232 then 6505 else 6591) else (if w ≤ 234 then 6677 else 6764)) else (if w ≤ 237 then (if w ≤ 236 then 6849 else 6933) else (if w ≤ 238 then 7018 else 7109)))) else (if w ≤ 247 then (if w ≤ 243 then (if w ≤ 241 then (if w ≤ 240 then 7200 else 7292) else (if w ≤ 242 then 7388 else 7479)) else (if w ≤ 245 then (if w ≤ 244 then 7571 else 7663) else (if w ≤ 246 then 7754 else 7849))) else (if w ≤ 251 then (if w ≤ 249 then (if w ≤ 248 then 7949 else 8046) else (if w ≤ 250 then 8145 else 8243)) else (if w ≤ 253 then (if w ≤ 252 then 8342 else 8437) else (if w ≤ 254 then 8533 else 8632)))))
private def capW_blk8 (w : ℕ) : ℕ := (if w ≤ 271 then (if w ≤ 263 then (if w ≤ 259 then (if w ≤ 257 then (if w ≤ 256 then 8738 else 8841) else (if w ≤ 258 then 8945 else 9047)) else (if w ≤ 261 then (if w ≤ 260 then 9150 else 9253) else (if w ≤ 262 then 9358 else 9457))) else (if w ≤ 267 then (if w ≤ 265 then (if w ≤ 264 then 9570 else 9684) else (if w ≤ 266 then 9794 else 9904)) else (if w ≤ 269 then (if w ≤ 268 then 10016 else 10124) else (if w ≤ 270 then 10235 else 10343)))) else (if w ≤ 279 then (if w ≤ 275 then (if w ≤ 273 then (if w ≤ 272 then 10457 else 10577) else (if w ≤ 274 then 10697 else 10816)) else (if w ≤ 277 then (if w ≤ 276 then 10936 else 11056) else (if w ≤ 278 then 11173 else 11286))) else (if w ≤ 283 then (if w ≤ 281 then (if w ≤ 280 then 11409 else 12410) else (if w ≤ 282 then 12459 else 12460)) else (if w ≤ 285 then (if w ≤ 284 then 12510 else 12559) else (if w ≤ 286 then 12560 else 12609)))))
private def capW_blk9 (w : ℕ) : ℕ := (if w ≤ 303 then (if w ≤ 295 then (if w ≤ 291 then (if w ≤ 289 then (if w ≤ 288 then 12610 else 12659) else (if w ≤ 290 then 12660 else 12710)) else (if w ≤ 293 then (if w ≤ 292 then 12760 else 12809) else (if w ≤ 294 then 12810 else 12859))) else (if w ≤ 299 then (if w ≤ 297 then (if w ≤ 296 then 12860 else 12910) else (if w ≤ 298 then 12959 else 12960)) else (if w ≤ 301 then (if w ≤ 300 then 13010 else 13060) else (if w ≤ 302 then 13109 else 13110)))) else (if w ≤ 311 then (if w ≤ 307 then (if w ≤ 305 then (if w ≤ 304 then 13160 else 13210) else (if w ≤ 306 then 13258 else 13259)) else (if w ≤ 309 then (if w ≤ 308 then 13260 else 13310) else (if w ≤ 310 then 13360 else 13409))) else (if w ≤ 315 then (if w ≤ 313 then (if w ≤ 312 then 13410 else 13460) else (if w ≤ 314 then 13510 else 13559)) else (if w ≤ 317 then (if w ≤ 316 then 13560 else 13609) else (if w ≤ 318 then 13610 else 13660)))))
private def capW_blk10 (w : ℕ) : ℕ := (if w ≤ 335 then (if w ≤ 327 then (if w ≤ 323 then (if w ≤ 321 then (if w ≤ 320 then 13709 else 13710) else (if w ≤ 322 then 13760 else 13810)) else (if w ≤ 325 then (if w ≤ 324 then 13860 else 13909) else (if w ≤ 326 then 13910 else 13960))) else (if w ≤ 331 then (if w ≤ 329 then (if w ≤ 328 then 14010 else 14059) else (if w ≤ 330 then 14060 else 14110)) else (if w ≤ 333 then (if w ≤ 332 then 14158 else 14159) else (if w ≤ 334 then 14160 else 14210)))) else (if w ≤ 343 then (if w ≤ 339 then (if w ≤ 337 then (if w ≤ 336 then 14260 else 14310) else (if w ≤ 338 then 14360 else 14409)) else (if w ≤ 341 then (if w ≤ 340 then 14410 else 17459) else (if w ≤ 342 then 17460 else 17510))) else (if w ≤ 347 then (if w ≤ 345 then (if w ≤ 344 then 17559 else 17560) else (if w ≤ 346 then 17610 else 17659)) else (if w ≤ 349 then (if w ≤ 348 then 17660 else 17710) else (if w ≤ 350 then 17759 else 17760)))))
private def capW_blk11 (w : ℕ) : ℕ := (if w ≤ 367 then (if w ≤ 359 then (if w ≤ 355 then (if w ≤ 353 then (if w ≤ 352 then 17809 else 17810) else (if w ≤ 354 then 17859 else 17860)) else (if w ≤ 357 then (if w ≤ 356 then 17909 else 17910) else (if w ≤ 358 then 17959 else 17960))) else (if w ≤ 363 then (if w ≤ 361 then (if w ≤ 360 then 18009 else 18010) else (if w ≤ 362 then 18060 else 18109)) else (if w ≤ 365 then (if w ≤ 364 then 18110 else 18159) else (if w ≤ 366 then 18160 else 18209)))) else (if w ≤ 375 then (if w ≤ 371 then (if w ≤ 369 then (if w ≤ 368 then 18210 else 18260) else (if w ≤ 370 then 18310 else 18359)) else (if w ≤ 373 then (if w ≤ 372 then 18360 else 18409) else (if w ≤ 374 then 18410 else 20759))) else (if w ≤ 379 then (if w ≤ 377 then (if w ≤ 376 then 20760 else 20810) else (if w ≤ 378 then 20859 else 20860)) else (if w ≤ 381 then (if w ≤ 380 then 20907 else 20908) else (if w ≤ 382 then 20909 else 20910)))))
private def capW_blk12 (w : ℕ) : ℕ := (if w ≤ 399 then (if w ≤ 391 then (if w ≤ 387 then (if w ≤ 385 then (if w ≤ 384 then 20959 else 20960) else (if w ≤ 386 then 21009 else 21010)) else (if w ≤ 389 then (if w ≤ 388 then 21060 else 21109) else (if w ≤ 390 then 21110 else 21157))) else (if w ≤ 395 then (if w ≤ 393 then (if w ≤ 392 then 21158 else 21159) else (if w ≤ 394 then 21160 else 21210)) else (if w ≤ 397 then (if w ≤ 396 then 21260 else 21309) else (if w ≤ 398 then 21310 else 21360)))) else (if w ≤ 407 then (if w ≤ 403 then (if w ≤ 401 then (if w ≤ 400 then 21409 else 21410) else (if w ≤ 402 then 23059 else 23060)) else (if w ≤ 405 then (if w ≤ 404 then 23108 else 23109) else (if w ≤ 406 then 23110 else 23158))) else (if w ≤ 411 then (if w ≤ 409 then (if w ≤ 408 then 23159 else 23160) else (if w ≤ 410 then 23208 else 23209)) else (if w ≤ 413 then (if w ≤ 412 then 23210 else 24107) else (if w ≤ 414 then 24108 else 24109)))))
private def capW_blk13 (w : ℕ) : ℕ := (if w ≤ 431 then (if w ≤ 423 then (if w ≤ 419 then (if w ≤ 417 then (if w ≤ 416 then 24110 else 24157) else (if w ≤ 418 then 24158 else 24159)) else (if w ≤ 421 then (if w ≤ 420 then 24160 else 24208) else (if w ≤ 422 then 24209 else 24210))) else (if w ≤ 427 then (if w ≤ 425 then (if w ≤ 424 then 24258 else 24259) else (if w ≤ 426 then 24260 else 24308)) else (if w ≤ 429 then (if w ≤ 428 then 24309 else 24310) else (if w ≤ 430 then 24358 else 24359)))) else (if w ≤ 439 then (if w ≤ 435 then (if w ≤ 433 then (if w ≤ 432 then 24360 else 24407) else (if w ≤ 434 then 24408 else 24409)) else (if w ≤ 437 then (if w ≤ 436 then 24410 else 24950) else (if w ≤ 438 then 24956 else 24962))) else (if w ≤ 443 then (if w ≤ 441 then (if w ≤ 440 then 24968 else 24974) else (if w ≤ 442 then 24980 else 24986)) else (if w ≤ 445 then (if w ≤ 444 then 24992 else 24998) else (if w ≤ 446 then 25004 else 25010)))))
private def capW_blk14 (w : ℕ) : ℕ := (if w ≤ 463 then (if w ≤ 455 then (if w ≤ 451 then (if w ≤ 449 then (if w ≤ 448 then 25016 else 25022) else (if w ≤ 450 then 25028 else 25034)) else (if w ≤ 453 then (if w ≤ 452 then 25040 else 25046) else (if w ≤ 454 then 25052 else 25058))) else (if w ≤ 459 then (if w ≤ 457 then (if w ≤ 456 then 25064 else 25070) else (if w ≤ 458 then 25076 else 25082)) else (if w ≤ 461 then (if w ≤ 460 then 25088 else 25094) else (if w ≤ 462 then 25100 else 25106)))) else (if w ≤ 471 then (if w ≤ 467 then (if w ≤ 465 then (if w ≤ 464 then 25112 else 25118) else (if w ≤ 466 then 25124 else 25130)) else (if w ≤ 469 then (if w ≤ 468 then 25136 else 25142) else (if w ≤ 470 then 25148 else 25186))) else (if w ≤ 475 then (if w ≤ 473 then (if w ≤ 472 then 25224 else 25262) else (if w ≤ 474 then 25300 else 25380)) else (if w ≤ 477 then (if w ≤ 476 then 25460 else 25540) else (if w ≤ 478 then 25620 else 25700)))))
private def capW_blk15 (w : ℕ) : ℕ := (if w ≤ 495 then (if w ≤ 487 then (if w ≤ 483 then (if w ≤ 481 then (if w ≤ 480 then 25780 else 25860) else (if w ≤ 482 then 25940 else 26020)) else (if w ≤ 485 then (if w ≤ 484 then 26100 else 26180) else (if w ≤ 486 then 26260 else 26340))) else (if w ≤ 491 then (if w ≤ 489 then (if w ≤ 488 then 26420 else 26500) else (if w ≤ 490 then 26580 else 26660)) else (if w ≤ 493 then (if w ≤ 492 then 26740 else 26820) else (if w ≤ 494 then 26900 else 26940)))) else (if w ≤ 503 then (if w ≤ 499 then (if w ≤ 497 then (if w ≤ 496 then 26968 else 26996) else (if w ≤ 498 then 27024 else 27052)) else (if w ≤ 501 then (if w ≤ 500 then 27080 else 27086) else (if w ≤ 502 then 27092 else 27098))) else (if w ≤ 507 then (if w ≤ 505 then (if w ≤ 504 then 27104 else 27110) else (if w ≤ 506 then 27116 else 27122)) else (if w ≤ 509 then (if w ≤ 508 then 27128 else 27134) else (if w ≤ 510 then 27140 else 27146)))))
private def capW_blk16 (w : ℕ) : ℕ := (if w ≤ 527 then (if w ≤ 519 then (if w ≤ 515 then (if w ≤ 513 then (if w ≤ 512 then 27152 else 27158) else (if w ≤ 514 then 27164 else 27170)) else (if w ≤ 517 then (if w ≤ 516 then 27176 else 27182) else (if w ≤ 518 then 27188 else 27194))) else (if w ≤ 523 then (if w ≤ 521 then (if w ≤ 520 then 27200 else 27206) else (if w ≤ 522 then 27212 else 27218)) else (if w ≤ 525 then (if w ≤ 524 then 27224 else 27230) else (if w ≤ 526 then 27236 else 27242)))) else (if w ≤ 535 then (if w ≤ 531 then (if w ≤ 529 then (if w ≤ 528 then 27248 else 27254) else (if w ≤ 530 then 27260 else 27266)) else (if w ≤ 533 then (if w ≤ 532 then 27272 else 27278) else (if w ≤ 534 then 27284 else 27290))) else (if w ≤ 539 then (if w ≤ 537 then (if w ≤ 536 then 27296 else 27302) else (if w ≤ 538 then 27308 else 27314)) else (if w ≤ 541 then (if w ≤ 540 then 27320 else 27326) else (if w ≤ 542 then 27332 else 27338)))))
private def capW_blk17 (w : ℕ) : ℕ := (if w ≤ 551 then (if w ≤ 547 then (if w ≤ 545 then (if w ≤ 544 then 27344 else 27350) else (if w ≤ 546 then 27356 else 27362)) else (if w ≤ 549 then (if w ≤ 548 then 27368 else 27374) else (if w ≤ 550 then 27380 else 27386))) else (if w ≤ 555 then (if w ≤ 553 then (if w ≤ 552 then 27392 else 27398) else (if w ≤ 554 then 27404 else 27410)) else (if w ≤ 557 then (if w ≤ 556 then 27416 else 27422) else (if w ≤ 558 then 27428 else 27434))))

def capW8000 (w : ℕ) : ℕ :=
  if w ≤ 559 then (if w ≤ 287 then (if w ≤ 159 then (if w ≤ 95 then (if w ≤ 63 then (if w ≤ 31 then capW_blk0 w else capW_blk1 w) else capW_blk2 w) else (if w ≤ 127 then capW_blk3 w else capW_blk4 w)) else (if w ≤ 223 then (if w ≤ 191 then capW_blk5 w else capW_blk6 w) else (if w ≤ 255 then capW_blk7 w else capW_blk8 w))) else (if w ≤ 447 then (if w ≤ 383 then (if w ≤ 351 then (if w ≤ 319 then capW_blk9 w else capW_blk10 w) else capW_blk11 w) else (if w ≤ 415 then capW_blk12 w else capW_blk13 w)) else (if w ≤ 511 then (if w ≤ 479 then capW_blk14 w else capW_blk15 w) else (if w ≤ 543 then capW_blk16 w else capW_blk17 w)))) else 27440

theorem capW8000_zero : capW8000 0 = 0 := rfl

theorem capW8000_560 : capW8000 560 = 27440 := rfl

private theorem capW8000_step_chk :
    ((List.range 560).all fun w => capW8000 w <= capW8000 (w + 1)) = true := by decide +kernel

private theorem capW8000_pos1 : 0 < capW8000 1 := by decide +kernel

theorem capW8000_mono : Monotone capW8000 := by
  intro a b hab
  by_cases ha : 560 ≤ a
  · have hb : 560 ≤ b := le_trans ha hab
    simp [capW8000, show ¬ a ≤ 559 by omega, show ¬ b ≤ 559 by omega]
  · have hstep : ∀ w < 560, capW8000 w ≤ capW8000 (w + 1) := by
      intro w hw
      have h := List.all_eq_true.mp capW8000_step_chk w (List.mem_range.mpr hw)
      exact Nat.le_of_ble_eq_true h
    have hle_b : ∀ d : ℕ, a + d ≤ 560 → capW8000 a ≤ capW8000 (a + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (by simpa only [Nat.add_assoc] using hstep (a + d) (by omega))
    by_cases hb : b ≤ 560
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact hle_b d hb
    · have h560 : capW8000 a ≤ capW8000 560 := by
        have := hle_b (560 - a) (by omega)
        rwa [show a + (560 - a) = 560 by omega] at this
      have hb_eq : capW8000 b = 27440 := by simp [capW8000, show ¬ b ≤ 559 by omega]
      rw [hb_eq]; simpa [capW8000_560] using h560

theorem capW8000_pos {w : ℕ} (hw : 1 ≤ w) : 0 < capW8000 w :=
  lt_of_lt_of_le capW8000_pos1 (capW8000_mono hw)

theorem capW8000_le_27440 (w : ℕ) : capW8000 w ≤ 27440 := by
  by_cases hw : w ≤ 560
  · exact (capW8000_mono hw).trans (by rw [capW8000_560])
  · simp [capW8000, show ¬ w ≤ 559 by omega]

private theorem capW8000_sup_c0 :
    ((List.range 28).all fun i =>
      let a := 0 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c1 :
    ((List.range 28).all fun i =>
      let a := 28 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c2 :
    ((List.range 28).all fun i =>
      let a := 56 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c3 :
    ((List.range 28).all fun i =>
      let a := 84 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c4 :
    ((List.range 28).all fun i =>
      let a := 112 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c5 :
    ((List.range 28).all fun i =>
      let a := 140 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c6 :
    ((List.range 28).all fun i =>
      let a := 168 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c7 :
    ((List.range 28).all fun i =>
      let a := 196 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c8 :
    ((List.range 28).all fun i =>
      let a := 224 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel
private theorem capW8000_sup_c9 :
    ((List.range 29).all fun i =>
      let a := 252 + i
      (List.range (561 - 2 * a)).all fun d =>
        capW8000 a + capW8000 (a + d) <= capW8000 (2 * a + d)) = true := by decide +kernel

theorem capW8000_superadd (a b : ℕ) (hab : a + b ≤ 560) :
    capW8000 a + capW8000 b ≤ capW8000 (a + b) := by
  have hsym : ∀ x y : ℕ, x ≤ y → x + y ≤ 560 → capW8000 x + capW8000 y ≤ capW8000 (x + y) := by
    intro x y hxy hsum
    exact if h0 : x < 28 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c0 (x - 0) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 0 + (x - 0) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h1 : x < 56 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c1 (x - 28) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 28 + (x - 28) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h2 : x < 84 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c2 (x - 56) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 56 + (x - 56) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h3 : x < 112 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c3 (x - 84) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 84 + (x - 84) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h4 : x < 140 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c4 (x - 112) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 112 + (x - 112) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h5 : x < 168 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c5 (x - 140) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 140 + (x - 140) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h6 : x < 196 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c6 (x - 168) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 168 + (x - 168) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h7 : x < 224 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c7 (x - 196) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 196 + (x - 196) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    if h8 : x < 252 then by
      have h1 := List.all_eq_true.mp capW8000_sup_c8 (x - 224) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 224 + (x - 224) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
    else
    by
      have h1 := List.all_eq_true.mp capW8000_sup_c9 (x - 252) (List.mem_range.mpr (by omega))
      dsimp only at h1; rw [show 252 + (x - 252) = x by omega] at h1
      have h2 := List.all_eq_true.mp h1 (y - x) (List.mem_range.mpr (by omega))
      have h3 := Nat.le_of_ble_eq_true h2
      rwa [show x + (y - x) = y by omega, show 2 * x + (y - x) = x + y by omega] at h3
  by_cases h : a ≤ b
  · exact hsym a b h hab
  · rw [Nat.add_comm a b, Nat.add_comm (capW8000 a) (capW8000 b)]
    exact hsym b a (by omega) (by omega)
/-- Binary search for least `w ≤ 561` with `v ≤ capW8000 w`. -/
def capInvGo (v lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let m := (lo + hi) / 2
      if v ≤ capW8000 m then capInvGo v lo m fuel
      else capInvGo v (m + 1) hi fuel

def capInv8000 (v : ℕ) : ℕ :=
  if 27440 < v then 561 else capInvGo v 0 561 12

private theorem capInvGo_le_hi (v lo hi fuel : ℕ) (hlh : lo ≤ hi) : capInvGo v lo hi fuel ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => exact le_rfl
  | succ f ih =>
    simp only [capInvGo]
    split_ifs
    · omega
    · exact (ih lo _ (by omega)).trans (by omega)
    · exact ih _ hi (by omega)

private theorem capInvGo_le (v lo hi fuel : ℕ) (w : ℕ) (hlo : lo ≤ w) (hw : v ≤ capW8000 w)
    (hhi : v ≤ capW8000 hi) (hinv : hi - lo < 2 ^ fuel) :
    capInvGo v lo hi fuel ≤ w := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hinv
    simp only [capInvGo]; omega
  | succ fuel ih =>
    simp only [capInvGo]
    split_ifs with h1 h2
    · omega
    · by_cases hwm : w ≤ (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) hlo h2 (by rw [Nat.pow_succ] at hinv; omega)
      · have hle := capInvGo_le_hi v lo ((lo + hi) / 2) fuel (by omega)
        omega
    · have hlt : (lo + hi) / 2 < w := by
        by_contra hge
        have hmw : capW8000 w ≤ capW8000 ((lo + hi) / 2) := capW8000_mono (by omega)
        omega
      exact ih ((lo + hi) / 2 + 1) hi (by omega) hhi (by rw [Nat.pow_succ] at hinv; omega)

theorem capInv8000_le (v w : ℕ) (hw : v ≤ capW8000 w) : capInv8000 v ≤ w := by
  unfold capInv8000
  have hle : v ≤ 27440 := hw.trans (capW8000_le_27440 w)
  rw [ite_eq_right (by omega)]
  have h561 : v ≤ capW8000 561 := by
    have : capW8000 561 = 27440 := rfl
    omega
  exact capInvGo_le v 0 561 12 w (Nat.zero_le w) hw h561 (by decide)
/-! ## Section 2: `O(1)` 8-Block Riemann Ambient Box Bounds & Soundness -/

noncomputable def fitsBox8000 (B J T : ℕ) (m : JetExp) : Bool :=
  decide (m.weight gradeWeight ≤ B ∧ m.weight oldWeight ≤ J ∧ m 3 ≤ T)

noncomputable def ambCount8000 (B J T : ℕ) : ℕ :=
  (jetColumns8000.filter (fun m => fitsBox8000 B J T m)).card

theorem ambCount8000_mono {B₁ B₂ J₁ J₂ T₁ T₂ : ℕ}
    (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂) (hT : T₁ ≤ T₂) :
    ambCount8000 B₁ J₁ T₁ ≤ ambCount8000 B₂ J₂ T₂ := by
  unfold ambCount8000
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, fitsBox8000, decide_eq_true_eq] at hm ⊢
  exact ⟨hm.1, hm.2.1.trans hB, hm.2.2.1.trans hJ, hm.2.2.2.trans hT⟩

theorem ambCount8000_le_S4 (B J T : ℕ) : ambCount8000 B J T ≤ S4_8000 := by
  unfold ambCount8000
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq jetColumns8000_card)

theorem ambCount8000_clamp (B J T : ℕ) :
    ambCount8000 B J T = ambCount8000 (min B 10667) (min J 4667) (min T 1390) := by
  unfold ambCount8000
  congr 1; ext m
  simp only [Finset.mem_filter, fitsBox8000, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, h1, h2, h3⟩
    have hex := jetExponents8000_finite.mem_toFinset.mp hm
    exact ⟨hm, le_min h1 hex.1, le_min h2 hex.2.1, le_min h3 hex.2.2.1⟩
  · rintro ⟨hm, h1, h2, h3⟩
    exact ⟨hm, h1.trans (min_le_left _ _), h2.trans (min_le_left _ _), h3.trans (min_le_left _ _)⟩

/-- Monotonicity of `cappedCount d u cap` in the grade `d` (`0 ≤ d₁ ≤ d₂`). -/
theorem cappedCount_mono_d {d₁ d₂ u cap : ℤ} (_hd1 : 0 ≤ d₁) (h12 : d₁ ≤ d₂) :
    cappedCount d₁ u cap ≤ cappedCount d₂ u cap := by
  rw [← capped_card K1_13_2_2_2.proof, ← capped_card K1_13_2_2_2.proof]
  norm_cast
  let shift : JetExp → JetExp := fun e => e + Finsupp.single (0 : Fin 4) (d₂ - d₁).toNat
  have hinj : Function.Injective shift := fun a b hab => add_right_cancel hab
  refine Finset.card_le_card_of_injOn shift ?_ (fun a _ b _ h => hinj h)
  intro e he
  rw [Finset.mem_coe, mem_cappedColumns, mem_cumulativeColumns] at he ⊢
  obtain ⟨⟨hge, hoe⟩, ht3e⟩ := he
  have hsub : ((d₂ - d₁).toNat : ℤ) = d₂ - d₁ := Int.toNat_of_nonneg (by omega)
  have hgw : ((shift e).weight gradeWeight : ℤ) = (e.weight gradeWeight : ℤ) + (d₂ - d₁) := by
    simp only [shift, map_add, Finsupp.weight_single, gradeWeight, smul_eq_mul, mul_one,
      Nat.cast_add, hsub]
  have how : ((shift e).weight oldWeight : ℤ) = (e.weight oldWeight : ℤ) := by
    have h0 : oldWeight (0 : Fin 4) = 0 := rfl
    simp only [shift, map_add, Finsupp.weight_single, h0, smul_eq_mul, mul_zero, add_zero]
  have ht3 : (shift e) 3 = e 3 := by
    simp only [shift, Finsupp.add_apply]
    rw [Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), add_zero]
  exact ⟨⟨by omega, by omega⟩, by rw [ht3]; exact ht3e⟩

/-- Exact slice decomposition `ambCount8000 B J T = ∑ q ≤ B, cappedCount (min q (cap8000 q)) J T`. -/
theorem ambCount8000_eq_sum (B J T : ℕ) (hB : B ≤ 10667) (hJ : J ≤ 4667) (hT : T ≤ 1390) :
    (ambCount8000 B J T : ℤ) =
      ∑ q ∈ Finset.range (B + 1), cappedCount ((min q (cap8000 q) : ℕ) : ℤ) (J : ℤ) (T : ℤ) := by
  let S := jetColumns8000.filter (fun m => fitsBox8000 B J T m)
  let Tuples : Finset (Σ _ : ℕ, JetExp) :=
    (Finset.range (B + 1)).sigma fun q => cappedColumns ((min q (cap8000 q) : ℕ) : ℤ) (J : ℤ) (T : ℤ)
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  let mkExp (a0 a1 a2 a3 : ℕ) : JetExp := Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
  have hmk0 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 0 = a0 := rfl
  have hmk1 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 1 = a1 := rfl
  have hmk2 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 2 = a2 := rfl
  have hmk3 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 3 = a3 := rfl
  let trim (q : ℕ) (m : JetExp) : JetExp := mkExp (min q (cap8000 q) - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
  let fill (q : ℕ) (m : JetExp) : JetExp := mkExp (q - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
  have hcard : S.card = Tuples.card := by
    refine Finset.card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
      (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [S, Finset.mem_filter, fitsBox8000, decide_eq_true_eq] at hm
      have hex := jetExponents8000_finite.mem_toFinset.mp hm.1
      have hq : m.weight gradeWeight < B + 1 := Nat.lt_succ_of_le hm.2.1
      have hdiff : m 1 + m 2 + m 3 ≤ min (m.weight gradeWeight) (cap8000 (m.weight gradeWeight)) := by
        have h1 : m 1 + m 2 + m 3 ≤ m.weight gradeWeight := by rw [hsumG]; omega
        exact le_min h1 hex.2.2.2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
      rw [mem_cappedColumns, mem_cumulativeColumns]
      have htG : (trim (m.weight gradeWeight) m).weight gradeWeight =
          min (m.weight gradeWeight) (cap8000 (m.weight gradeWeight)) := by
        rw [hsumG]; simp only [trim, hmk0, hmk1, hmk2, hmk3]; omega
      have htO : (trim (m.weight gradeWeight) m).weight oldWeight = m.weight oldWeight := by
        rw [hsumO, hsumO]; simp only [trim, hmk1, hmk2, hmk3]
      have ht3 : (trim (m.weight gradeWeight) m) 3 = m 3 := hmk3 _ _ _ _
      exact ⟨⟨by exact_mod_cast htG, by rw [htO]; exact_mod_cast hm.2.2.1⟩,
        by rw [ht3]; exact_mod_cast hm.2.2.2⟩
    · rintro ⟨q, m⟩ hu
      have hq : q < B + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hu).1
      have hm := (Finset.mem_sigma.mp hu).2
      rw [mem_cappedColumns, mem_cumulativeColumns] at hm
      have hmG : m.weight gradeWeight = min q (cap8000 q) := by exact_mod_cast hm.1.1
      have hmO : m.weight oldWeight ≤ J := by exact_mod_cast hm.1.2
      have hm3 : m 3 ≤ T := by exact_mod_cast hm.2
      have hdiff : m 1 + m 2 + m 3 ≤ min q (cap8000 q) := by rw [← hmG, hsumG]; omega
      have hfG : (fill q m).weight gradeWeight = q := by
        rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
      have hfO : (fill q m).weight oldWeight = m.weight oldWeight := by
        rw [hsumO, hsumO]; simp only [fill, hmk1, hmk2, hmk3]
      have hf3 : (fill q m) 3 = m 3 := hmk3 _ _ _ _
      have hfD : (fill q m) 1 + (fill q m) 2 + (fill q m) 3 = m 1 + m 2 + m 3 := by
        simp only [fill, hmk1, hmk2, hmk3]
      simp only [S, Finset.mem_filter, fitsBox8000, decide_eq_true_eq]
      refine ⟨jetExponents8000_finite.mem_toFinset.mpr ?_, by omega, by omega, by omega⟩
      exact ⟨by omega, by omega, by omega, by rw [hfG, hfD]; exact hdiff.trans (min_le_right _ _)⟩
    · intro m hm
      simp only [S, Finset.mem_filter] at hm
      ext i
      fin_cases i
      · change (fill (m.weight gradeWeight) (trim (m.weight gradeWeight) m)) 0 = m 0
        simp only [fill, trim, hmk0, hmk1, hmk2, hmk3]; rw [hsumG]; omega
      · exact hmk1 _ _ _ _
      · exact hmk2 _ _ _ _
      · exact hmk3 _ _ _ _
    · rintro ⟨q, m⟩ hu
      have hm := (Finset.mem_sigma.mp hu).2
      rw [mem_cappedColumns, mem_cumulativeColumns] at hm
      have hmG : m.weight gradeWeight = min q (cap8000 q) := by exact_mod_cast hm.1.1
      have hdiff : m 1 + m 2 + m 3 ≤ min q (cap8000 q) := by rw [← hmG, hsumG]; omega
      have hfG : (fill q m).weight gradeWeight = q := by
        rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
      refine Sigma.ext hfG ?_
      apply heq_of_eq
      rw [hfG]
      ext i
      fin_cases i
      · change (trim q (fill q m)) 0 = m 0
        simp only [trim, fill, hmk0, hmk1, hmk2, hmk3]; rw [hsumG] at hmG; omega
      · exact hmk1 _ _ _ _
      · exact hmk2 _ _ _ _
      · exact hmk3 _ _ _ _
  change (S.card : ℤ) = _
  rw [hcard, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q _ => capped_card K1_13_2_2_2.proof _ _ _

/-- Pure `O(1)` exact 4D monomial count for flat untapered box `Box₄(b, j, t)` (`j ≤ b`). -/
def exact4dO1_8000 (b j t : ℕ) : ℕ :=
  let K := min (min t b) (j / 3) + 1
  let d1 := K * (K - 1) / 2
  let d2 := K * (K - 1) * (2 * K - 1) / 6
  let d3 := d1 * d1
  let C := j + 2
  let C2 := C * C
  let bb2 := 2 * b + 2
  let pos := bb2 * C2 * K + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * d3
  let neg := j * C2 * K + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2
  let jpar := j % 2
  let k0 := 1 - jpar
  let cntOdd := (K + jpar) / 2
  let sumK := cntOdd * (k0 + cntOdd - 1)
  let oddCorr := (bb2 - j) * cntOdd + sumK
  (pos - neg - oddCorr) / 8

/-- Exact `O(1)` identity for `exact4dO1_8000 b j t = ambCount8000 b j t` in the flat untapered region (`j ≤ b`, `∀ q ≤ b, j ≤ cap8000 q`). -/
theorem exact4dO1Raw_eq_ambCount8000 (b j t : ℕ)
    (hb : b ≤ 10667) (hj : j ≤ 4667) (ht : t ≤ 1390)
    (hjb : j ≤ b) (hcap : ∀ q ≤ b, j ≤ cap8000 q) :
    exact4dO1_8000 b j t = ambCount8000 b j t := by
  let K := min (min t b) (j / 3) + 1
  let fib (k : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.range ((j - 3 * k) / 2 + 1)).sigma fun m2 =>
      (Finset.range (j - 3 * k - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (b - k - m2 - m1 + 1)
  let dom : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range K).sigma fib
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  have hcard : ambCount8000 b j t = dom.card := by
    unfold ambCount8000
    refine Finset.card_bij (fun m _ => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, fitsBox8000, decide_eq_true_eq] at hm
      have hG := hm.2.1; rw [hsumG] at hG
      have hO := hm.2.2.1; rw [hsumO] at hO
      have h3 := hm.2.2.2
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro m₁ _ m₂ _ heq
      ext i
      fin_cases i
      · exact congrArg (fun x => x.2.2.2) heq
      · exact congrArg (fun x => x.2.2.1) heq
      · exact congrArg (fun x => x.2.1) heq
      · exact congrArg (fun x => x.1) heq
    · rintro ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩ hmem
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range] at hmem
      obtain ⟨hm3, hm2, hm1, hm0⟩ := hmem
      let m : JetExp := Finsupp.equivFunOnFinite.symm ![m0, m1, m2, m3]
      have h0 : m 0 = m0 := rfl
      have h1 : m 1 = m1 := rfl
      have h2 : m 2 = m2 := rfl
      have h3 : m 3 = m3 := rfl
      have hmG : m.weight gradeWeight = m0 + m1 + m2 + m3 := by rw [hsumG, h0, h1, h2, h3]
      have hmO : m.weight oldWeight = m1 + 2 * m2 + 3 * m3 := by rw [hsumO, h1, h2, h3]
      have hq : m0 + m1 + m2 + m3 ≤ b := by omega
      have hcapm : m1 + m2 + m3 ≤ cap8000 (m0 + m1 + m2 + m3) := by
        have h1' : m1 + m2 + m3 ≤ j := by omega
        exact h1'.trans (hcap _ hq)
      refine ⟨m, ?_, by simp only [h0, h1, h2, h3]⟩
      simp only [Finset.mem_filter, fitsBox8000, decide_eq_true_eq]
      refine ⟨jetExponents8000_finite.mem_toFinset.mpr ⟨by omega, by omega, by rw [h3]; omega, ?_⟩,
        by omega, by omega, by rw [h3]; omega⟩
      rw [hmG, h1, h2, h3]; exact hcapm
  have hstrip : ∀ k ∈ Finset.range K,
      8 * ((fib k).card : ℤ) =
        (2 * ((b - k : ℕ) : ℤ) - ((j - 3 * k : ℕ) : ℤ) + 2) *
          ((((j - 3 * k : ℕ) : ℤ) + 2) ^ 2 - (((j - 3 * k) % 2 : ℕ) : ℤ)) := by
    intro k hk
    have hk' : k < K := Finset.mem_range.mp hk
    have hjbk : j - 3 * k ≤ b - k := by omega
    have h1 : (fib k).card =
        ∑ m2 ∈ Finset.range ((j - 3 * k) / 2 + 1),
          ∑ m1 ∈ Finset.range (j - 3 * k - 2 * m2 + 1), (b - k - m2 - m1 + 1) := by
      simp [fib, Finset.card_sigma, Finset.card_range]
    set B' := b - k
    set J' := j - 3 * k
    rw [h1]
    have hinner (m2 : ℕ) (hm2 : m2 ∈ Finset.range (J' / 2 + 1)) :
        2 * ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1), (B' - m2 - m1 + 1) =
          (J' - 2 * m2 + 1) * (2 * B' - J' + 2) := by
      have hm2' : 2 * m2 ≤ J' := by have := Finset.mem_range.mp hm2; omega
      set R := J' - 2 * m2
      have hsum : ∑ m1 ∈ Finset.range (R + 1), (B' - m2 - m1 + 1) =
          ∑ u ∈ Finset.range (R + 1), ((B' - m2 - R + 1) + u) := by
        refine Finset.sum_bij (fun m1 _ => R - m1) ?_ ?_ ?_ ?_
        · intro m1 hm1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm1; omega)
        · intro x hx y hy hxy; have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy; omega
        · intro u hu; exact ⟨R - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
            by have := Finset.mem_range.mp hu; omega⟩
        · intro m1 hm1; have := Finset.mem_range.mp hm1; omega
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_range_id]
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (R + 1)).two_dvd
      simp only [Nat.add_sub_cancel] at hc
      have hdiv : (R + 1) * R / 2 = c := by
        rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
      rw [show R + 1 - 1 = R from rfl, hdiv]
      have h2 : 2 * ((R + 1) * (B' - m2 - R + 1) + c) = (R + 1) * (2 * (B' - m2 - R + 1) + R) := by
        calc _ = 2 * ((R + 1) * (B' - m2 - R + 1)) + 2 * c := by ring
          _ = 2 * ((R + 1) * (B' - m2 - R + 1)) + (R + 1) * R := by rw [← hc]
          _ = _ := by ring
      rw [h2]; congr 1; omega
    have h2sum : 2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) =
        (∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl hinner
    have hodd_sum : 4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) + J' % 2 = (J' + 2) ^ 2 := by
      have hex : ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) =
          (J' / 2 + 1) * (J' + 1 - J' / 2) := by
        have hstep : ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) +
            2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), m2 =
            ∑ _ ∈ Finset.range (J' / 2 + 1), (J' + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m2 hm2 => by have := Finset.mem_range.mp hm2; omega
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id] at hstep
        obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (J' / 2 + 1)).two_dvd
        simp only [Nat.add_sub_cancel] at hc
        have hdiv : (J' / 2 + 1) * (J' / 2) / 2 = c := by
          rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
        rw [show J' / 2 + 1 - 1 = J' / 2 from rfl, hdiv] at hstep
        have hmul : (J' / 2 + 1) * (J' + 1) = (J' / 2 + 1) * (J' + 1 - J' / 2) + (J' / 2 + 1) * (J' / 2) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      rw [hex]
      set q := J' / 2
      have hqdef : 2 * q + J' % 2 = J' := Nat.div_add_mod J' 2
      rcases (show J' % 2 = 0 ∨ J' % 2 = 1 by omega) with h | h
      · have hJ' : J' = 2 * q := by omega
        have h1' : J' + 1 - q = q + 1 := by omega
        rw [h1', h]; have : (J' + 2) ^ 2 = 4 * ((q + 1) * (q + 1)) := by rw [hJ']; ring
        omega
      · have hJ' : J' = 2 * q + 1 := by omega
        have h1' : J' + 1 - q = q + 2 := by omega
        rw [h1', h]; have : (J' + 2) ^ 2 = 4 * ((q + 1) * (q + 2)) + 1 := by rw [hJ']; ring
        omega
    have h8eq : 8 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) =
        (4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
      calc _ = 4 * (2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
              (B' - m2 - m1 + 1)) := by ring
        _ = (4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
              rw [h2sum]; ring
    have h4z : ((4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) : ℕ) : ℤ) =
        (((J' + 2) ^ 2 : ℕ) : ℤ) - ((J' % 2 : ℕ) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hodd_sum; rw [Nat.cast_add] at this; linarith
    have hcast : (((2 * B' - J' + 2) : ℕ) : ℤ) = 2 * (B' : ℤ) - (J' : ℤ) + 2 := by omega
    have h8z : ((8 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) : ℕ) : ℤ) =
        (((2 * B' - J' + 2 : ℕ) : ℤ)) * (((J' + 2) ^ 2 : ℕ) - (J' % 2 : ℕ)) := by
      rw [h8eq, Nat.cast_mul, h4z]; ring
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, hcast] using h8z
  have hKpos : 0 < K := Nat.succ_pos _
  have hs1 : (∑ k ∈ Finset.range K, (k : ℤ)) = ((K * (K - 1) / 2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  have hs2 : 6 * (∑ k ∈ Finset.range K, (k : ℤ) ^ 2) = (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) := by
    clear hcard hstrip hKpos
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hs3 : 4 * (∑ k ∈ Finset.range K, (k : ℤ) ^ 3) = ((K : ℤ) * ((K : ℤ) - 1)) ^ 2 := by
    clear hcard hstrip hKpos
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hodd : ∑ k ∈ Finset.range K, ((2 * b + 2 - j + k) * ((j + k) % 2)) =
      (2 * b + 2 - j) * ((K + j % 2) / 2) +
        ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1) := by
    clear hcard hstrip hKpos hs1 hs2 hs3
    induction K with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases (show (j + n) % 2 = 0 ∨ (j + n) % 2 = 1 by omega) with hev | hodd'
      · have hc : (n + 1 + j % 2) / 2 = (n + j % 2) / 2 := by omega
        rw [hev, hc]; simp
      · set c := (n + j % 2) / 2
        set r := 1 - j % 2
        have hc1 : (n + 1 + j % 2) / 2 = c + 1 := by omega
        have hneq : n = 2 * c + r := by omega
        rw [hodd', hc1, mul_one]
        have hstep : (c + 1) * (r + (c + 1) - 1) = c * (r + c - 1) + n := by
          rcases Nat.eq_zero_or_pos c with hc0 | hcpos
          · rw [hc0] at hneq ⊢
            have e0 : r + (0 + 1) - 1 = r := by omega
            rw [e0]; omega
          · obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
            rw [hc'] at hneq ⊢
            have e1 : r + (c' + 1 + 1) - 1 = r + c' + 1 := by omega
            have e2 : r + (c' + 1) - 1 = r + c' := by omega
            rw [e1, e2, hneq]; ring
        rw [hstep, Nat.mul_add, mul_one]; omega
  have h8dom : 8 * (dom.card : ℤ) =
      ∑ k ∈ Finset.range K,
        ((2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) -
          (((2 * b + 2 - j + k) * ((j + k) % 2) : ℕ) : ℤ)) := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    rw [hstrip k hk]
    have h1 : ((b - k : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by omega
    have h2 : ((j - 3 * k : ℕ) : ℤ) = (j : ℤ) - 3 * (k : ℤ) := by omega
    have h3 : (j - 3 * k) % 2 = (j + k) % 2 := by omega
    have h4 : ((2 * b + 2 - j + k : ℕ) : ℤ) = 2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ) := by omega
    rw [h1, h2, h3, Nat.cast_mul, h4]; ring
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hodd] at h8dom
  have hd2z : ((K * (K - 1) * (2 * K - 1) / 6 : ℕ) : ℤ) = ∑ k ∈ Finset.range K, (k : ℤ) ^ 2 := by
    have hKcast : ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) = (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hKpos, Nat.cast_sub (by omega : 1 ≤ 2 * K),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h6 : 6 ∣ K * (K - 1) * (2 * K - 1) := by
      have h6z : (6 : ℤ) ∣ ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) :=
        ⟨∑ k ∈ Finset.range K, (k : ℤ) ^ 2, by linarith⟩
      exact Int.ofNat_dvd.mp h6z
    obtain ⟨c, hc⟩ := h6
    have hdiv : K * (K - 1) * (2 * K - 1) / 6 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 6)]
    rw [hdiv]
    have hcz : (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) = 6 * (c : ℤ) := by
      have : ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) = 6 * (c : ℤ) := by exact_mod_cast hc
      linarith
    linarith
  have hd3z : (((K * (K - 1) / 2) * (K * (K - 1) / 2) : ℕ) : ℤ) = ∑ k ∈ Finset.range K, (k : ℤ) ^ 3 := by
    have hsq : 4 * (((K * (K - 1) / 2 : ℕ) : ℤ) ^ 2) = ((K : ℤ) * ((K : ℤ) - 1)) ^ 2 := by
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self K).two_dvd
      have hdiv : K * (K - 1) / 2 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
      rw [hdiv]
      have hcz : (K : ℤ) * ((K : ℤ) - 1) = 2 * (c : ℤ) := by
        have : ((K * (K - 1) : ℕ) : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
        rw [Nat.cast_mul, Nat.cast_sub hKpos, Nat.cast_one] at this; exact this
      rw [hcz]; ring
    rw [Nat.cast_mul, ← sq]; linarith
  have hpoly : ∑ k ∈ Finset.range K,
      (2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) =
      (((2 * b + 2) * ((j + 2) * (j + 2)) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (K * (K - 1) / 2) +
        9 * (2 * b + 2) * (K * (K - 1) * (2 * K - 1) / 6) + 9 * ((K * (K - 1) / 2) * (K * (K - 1) / 2)) : ℕ) : ℤ) -
      (((j * ((j + 2) * (j + 2)) * K + 6 * (2 * b + 2) * (j + 2) * (K * (K - 1) / 2) +
        (9 * j + 6 * (j + 2)) * (K * (K - 1) * (2 * K - 1) / 6) : ℕ) : ℤ)) := by
    have hexp : ∀ k ∈ Finset.range K,
        (2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) =
        ((2 * (b : ℤ) + 2) * ((j : ℤ) + 2) ^ 2 - (j : ℤ) * ((j : ℤ) + 2) ^ 2) +
        (((j : ℤ) + 2) ^ 2 + 6 * (j : ℤ) * ((j : ℤ) + 2) - 6 * (2 * (b : ℤ) + 2) * ((j : ℤ) + 2)) * (k : ℤ) +
        (9 * (2 * (b : ℤ) + 2) - (9 * (j : ℤ) + 6 * ((j : ℤ) + 2))) * (k : ℤ) ^ 2 +
        9 * (k : ℤ) ^ 3 := fun k _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hs1, ← hd2z, ← hd3z]
    push_cast; ring
  rw [hpoly] at h8dom
  rw [hcard]
  unfold exact4dO1_8000
  dsimp only
  change (((2 * b + 2) * ((j + 2) * (j + 2)) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (K * (K - 1) / 2) +
      9 * (2 * b + 2) * (K * (K - 1) * (2 * K - 1) / 6) + 9 * ((K * (K - 1) / 2) * (K * (K - 1) / 2))) -
    (j * ((j + 2) * (j + 2)) * K + 6 * (2 * b + 2) * (j + 2) * (K * (K - 1) / 2) +
      (9 * j + 6 * (j + 2)) * (K * (K - 1) * (2 * K - 1) / 6)) -
    ((2 * b + 2 - j) * ((K + j % 2) / 2) +
      ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1))) / 8 = dom.card
  omega

/-- Pure-`ℕ` `O(1)` denominator count (matches `K1_13_2.denominator` with zero `ℤ` division!). -/
def denomNat (u : ℕ) : ℕ :=
  let q := u / 6
  let r := u % 6
  let qm1 := q - 1
  let qm2 := q - 2
  1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * qm1 / 2) + 6 * q * qm1 * qm2

def denomSub (v sub : ℕ) : ℕ :=
  if v < sub then 0 else denomNat (v - sub)

/-- Pure-`ℕ` `O(1)` cumulative count (matches `K1_13_2.cumulative` with zero `ℤ` division!). -/
def cumulNatPure (d u : ℕ) : ℕ :=
  let v := min u (3 * d)
  let pos := denomNat v + denomSub v (2 * d + 3) + denomSub v (2 * d + 4) + denomSub v (2 * d + 5)
  let neg := denomSub v (d + 1) + denomSub v (d + 2) + denomSub v (d + 3) + denomSub v (3 * d + 6)
  pos - neg

/-- Pure-`ℕ` `O(1)` capped count (matches `(K1_13_2.cappedCount d u cap).toNat` with zero `ℤ` division!). -/
def cappedNatPure (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPure d u
  let s := 3 * (cap + 1)
  if d < cap + 1 || u < s then c1
  else c1 - cumulNatPure (d - cap - 1) (u - s)

private theorem cappedCount_nonneg (d u cap : ℕ) :
    0 ≤ cappedCount (d : ℤ) (u : ℤ) (cap : ℤ) := by
  rw [← capped_card K1_13_2_2_2.proof]; exact Nat.cast_nonneg _

private theorem denomNat_cast (u : ℕ) :
    (denomNat u : ℤ) = K1_13_2.denominator (u : ℤ) := by
  unfold denomNat K1_13_2.denominator
  rw [if_neg (by omega : ¬ ((u : ℤ) < 0))]
  set q := u / 6
  set r := u % 6
  have hq : (u : ℤ) / 6 = (q : ℤ) := by exact_mod_cast rfl
  have hr : (u : ℤ) % 6 = (r : ℤ) := by exact_mod_cast rfl
  rw [hq, hr]
  have hrr1 : ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) / 2 := by
    obtain ⟨c, hc⟩ := (Nat.even_mul_succ_self r).two_dvd
    have h1 : r * (r + 1) / 2 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
    rw [h1]
    have h2 : (r : ℤ) * ((r : ℤ) + 1) = 2 * (c : ℤ) := by exact_mod_cast hc
    rw [h2]; omega
  have hrr2 : ((r * (r - 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) / 2 := by
    cases r with
    | zero => simp
    | succ r' =>
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (r' + 1)).two_dvd
      have h1 : (r' + 1) * r' / 2 = c := by
        simpa using (show (r' + 1) * (r' + 1 - 1) / 2 = c by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)])
      simp only [Nat.add_sub_cancel, h1]
      have h2 : ((r' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1) = 2 * (c : ℤ) := by
        have : (r' + 1) * r' = 2 * c := by simpa using hc
        have hc' : (((r' + 1) * r' : ℕ) : ℤ) = ((2 * c : ℕ) : ℤ) := congrArg Nat.cast this
        push_cast at hc' ⊢; linarith
      rw [h2]; omega
  have hqq1 : ((q * (q - 1) / 2 : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) / 2 := by
    cases q with
    | zero => simp
    | succ q' =>
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (q' + 1)).two_dvd
      have h1 : (q' + 1) * q' / 2 = c := by
        simpa using (show (q' + 1) * (q' + 1 - 1) / 2 = c by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)])
      simp only [Nat.add_sub_cancel, h1]
      have h2 : ((q' + 1 : ℕ) : ℤ) * (((q' + 1 : ℕ) : ℤ) - 1) = 2 * (c : ℤ) := by
        have : (q' + 1) * q' = 2 * c := by simpa using hc
        have hc' : (((q' + 1) * q' : ℕ) : ℤ) = ((2 * c : ℕ) : ℤ) := congrArg Nat.cast this
        push_cast at hc' ⊢; linarith
      rw [h2]; omega
  have hqq2 : ((6 * q * (q - 1) * (q - 2) : ℕ) : ℤ) = 6 * (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
    rcases q with _ | _ | q'
    · simp
    · simp
    · push_cast; ring
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hrr1, hrr2, hqq1]
  have hqq2' : 6 * (q : ℤ) * ((q - 1 : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ) = 6 * (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hqq2
  rw [hqq2']

private theorem denomSub_cast (v sub : ℕ) :
    (denomSub v sub : ℤ) = K1_13_2.denominator ((v : ℤ) - (sub : ℤ)) := by
  unfold denomSub
  split_ifs with hlt
  · unfold K1_13_2.denominator; rw [if_pos (by omega)]; rfl
  · rw [denomNat_cast, Nat.cast_sub (by omega)]

private theorem cumulative_nonneg (d u : ℕ) :
    0 ≤ K1_13_2.cumulative (d : ℤ) (u : ℤ) := by
  have h := cappedCount_nonneg d u d
  unfold cappedCount at h
  rw [if_neg (by omega : ¬ ((d : ℤ) < 0))] at h
  have h0 : K1_13_2.cumulative ((d : ℤ) - (d : ℤ) - 1) ((u : ℤ) - 3 * ((d : ℤ) + 1)) = 0 := by
    unfold K1_13_2.cumulative; rw [if_pos (by simp)]
  rw [h0, sub_zero] at h
  exact h

theorem cumulNatPure_cast (d u : ℕ) :
    (cumulNatPure d u : ℤ) = K1_13_2.cumulative (d : ℤ) (u : ℤ) := by
  have hnn := cumulative_nonneg d u
  unfold cumulNatPure
  dsimp only
  set v := min u (3 * d)
  have hcum : K1_13_2.cumulative (d : ℤ) (u : ℤ) =
      (((denomNat v + denomSub v (2 * d + 3) + denomSub v (2 * d + 4) + denomSub v (2 * d + 5) : ℕ) : ℤ)) -
      (((denomSub v (d + 1) + denomSub v (d + 2) + denomSub v (d + 3) + denomSub v (3 * d + 6) : ℕ) : ℤ)) := by
    unfold K1_13_2.cumulative
    rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)]
    have hv : min (u : ℤ) (3 * (d : ℤ)) = (v : ℤ) := by dsimp [v]; push_cast; rfl
    rw [hv]
    simp only [Nat.cast_add, denomNat_cast, denomSub_cast]
    push_cast
    have e1 : (v : ℤ) - (d : ℤ) - 1 = (v : ℤ) - ((d : ℤ) + 1) := by ring
    have e2 : (v : ℤ) - (d : ℤ) - 2 = (v : ℤ) - ((d : ℤ) + 2) := by ring
    have e3 : (v : ℤ) - (d : ℤ) - 3 = (v : ℤ) - ((d : ℤ) + 3) := by ring
    have e4 : (v : ℤ) - 2 * (d : ℤ) - 3 = (v : ℤ) - (2 * (d : ℤ) + 3) := by ring
    have e5 : (v : ℤ) - 2 * (d : ℤ) - 4 = (v : ℤ) - (2 * (d : ℤ) + 4) := by ring
    have e6 : (v : ℤ) - 2 * (d : ℤ) - 5 = (v : ℤ) - (2 * (d : ℤ) + 5) := by ring
    have e7 : (v : ℤ) - 3 * (d : ℤ) - 6 = (v : ℤ) - (3 * (d : ℤ) + 6) := by ring
    rw [e1, e2, e3, e4, e5, e6, e7]; ring
  rw [hcum] at hnn ⊢
  omega

theorem cappedNatPure_eq (d u cap : ℕ) :
    cappedNatPure d u cap = (cappedCount (d : ℤ) (u : ℤ) (cap : ℤ)).toNat := by
  have hnn := cappedCount_nonneg d u cap
  suffices hcast : (cappedNatPure d u cap : ℤ) = cappedCount (d : ℤ) (u : ℤ) (cap : ℤ) by
    omega
  unfold cappedNatPure cappedCount
  rw [if_neg (by omega : ¬ ((cap : ℤ) < 0))]
  dsimp only
  split_ifs with hlt
  · rw [cumulNatPure_cast]
    have h0 : K1_13_2.cumulative ((d : ℤ) - (cap : ℤ) - 1) ((u : ℤ) - 3 * ((cap : ℤ) + 1)) = 0 := by
      unfold K1_13_2.cumulative
      rw [if_pos]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt ⊢
      omega
    rw [h0, sub_zero]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlt
    have h1 := cumulNatPure_cast d u
    have h2 := cumulNatPure_cast (d - cap - 1) (u - 3 * (cap + 1))
    have hd : ((d - cap - 1 : ℕ) : ℤ) = (d : ℤ) - (cap : ℤ) - 1 := by omega
    have hu : ((u - 3 * (cap + 1) : ℕ) : ℤ) = (u : ℤ) - 3 * ((cap : ℤ) + 1) := by omega
    rw [hd, hu] at h2
    have hle : cumulNatPure (d - cap - 1) (u - 3 * (cap + 1)) ≤ cumulNatPure d u := by
      unfold cappedCount at hnn; rw [if_neg (by omega : ¬ ((cap : ℤ) < 0))] at hnn; omega
    rw [Nat.cast_sub hle, h1, h2]

/-- Pure `O(1)` 8-block Riemann upper sum on `[q2 + 1 .. B]` for antitone `cap8000`. -/
def taperSumUB (q2 B J T : ℕ) : ℕ :=
  if B ≤ q2 then 0
  else
    let rem := B - q2
    let nblk := min rem 8
    (List.range nblk).foldl (fun acc i =>
      let prev := q2 + (rem * i) / nblk
      let cur := q2 + (rem * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure (cap8000 (prev + 1)) J T) 0

/-- Pure `O(1)` 8-block Riemann lower sum on `[q2 + 1 .. B]` for antitone `cap8000`. -/
def taperSumLB (q2 B J T : ℕ) : ℕ :=
  if B ≤ q2 then 0
  else
    let rem := B - q2
    let nblk := min rem 8
    (List.range nblk).foldl (fun acc i =>
      let prev := q2 + (rem * i) / nblk
      let cur := q2 + (rem * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure (cap8000 cur) J T) 0

/-- Pure `O(1)` 8-block Riemann upper sum on `[0 .. B]` when `B < J` (`cap8000 q = 4667 ≥ q`). -/
def flatSmallUB (B J T : ℕ) : ℕ :=
  let c0 := cappedNatPure 0 J T
  if B == 0 then c0
  else
    let nblk := min B 8
    (List.range nblk).foldl (fun acc i =>
      let prev := (B * i) / nblk
      let cur := (B * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure cur J T) c0

/-- Pure `O(1)` 8-block Riemann UPPER bound on `ambCount8000 B J T`. -/
def ambCount8000_ub (B J T : ℕ) : ℕ :=
  let Bb := min B 10667
  let Jj := min J 4667
  let Tt := min T 1390
  if Bb < Jj then
    min (flatSmallUB Bb Jj Tt) S4_8000
  else
    let qFlat := max 9199 ((350050 - 25 * Jj) / 26)
    let q2 := min Bb qFlat
    min (exact4dO1_8000 q2 Jj Tt + taperSumUB q2 Bb Jj Tt) S4_8000

/-- Pure `O(1)` 8-block Riemann LOWER bound on `ambCount8000 B J T`. -/
def ambCount8000_lb (B J T : ℕ) : ℕ :=
  let Bb := min B 10667
  let Jj := min (min J 4667) Bb
  let Tt := min T 1390
  let qFlat := max 9199 ((350050 - 25 * Jj) / 26)
  let q2 := min Bb qFlat
  exact4dO1_8000 q2 Jj Tt + taperSumLB q2 Bb Jj Tt

private theorem riemann_blocks_sum_antitone (f : ℕ → ℕ) (hf : Antitone f) (q2 B nblk : ℕ)
    (hn : 0 < nblk) (hB : q2 ≤ B) :
    (∑ q ∈ Finset.Ioc q2 B, f q) ≤
      (List.range nblk).foldl (fun acc i =>
        let prev := q2 + ((B - q2) * i) / nblk
        let cur := q2 + ((B - q2) * (i + 1)) / nblk
        acc + (cur - prev) * f (prev + 1)) 0 := by
  have hfold : ∀ k ≤ nblk,
      (∑ q ∈ Finset.Ioc q2 (q2 + ((B - q2) * k) / nblk), f q) ≤
        (List.range k).foldl (fun acc i =>
          let prev := q2 + ((B - q2) * i) / nblk
          let cur := q2 + ((B - q2) * (i + 1)) / nblk
          acc + (cur - prev) * f (prev + 1)) 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := q2 + ((B - q2) * k) / nblk
      set cur := q2 + ((B - q2) * (k + 1)) / nblk
      have hpc : prev ≤ cur := by
        dsimp only [prev, cur]
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))) _
      have hqp : q2 ≤ prev := Nat.le_add_right _ _
      have hsplit : Finset.Ioc q2 cur = Finset.Ioc q2 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc q2 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc ∑ q ∈ Finset.Ioc prev cur, f q
          ≤ ∑ _ ∈ Finset.Ioc prev cur, f (prev + 1) :=
            Finset.sum_le_sum fun q hq => hf (by have := (Finset.mem_Ioc.mp hq).1; omega)
        _ = (cur - prev) * f (prev + 1) := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn, Nat.add_sub_of_le hB] at h

private theorem riemann_blocks_sum_antitone_lb (f : ℕ → ℕ) (hf : Antitone f) (q2 B nblk : ℕ)
    (hn : 0 < nblk) (hB : q2 ≤ B) :
    (List.range nblk).foldl (fun acc i =>
        let prev := q2 + ((B - q2) * i) / nblk
        let cur := q2 + ((B - q2) * (i + 1)) / nblk
        acc + (cur - prev) * f cur) 0 ≤
      ∑ q ∈ Finset.Ioc q2 B, f q := by
  have hfold : ∀ k ≤ nblk,
      (List.range k).foldl (fun acc i =>
          let prev := q2 + ((B - q2) * i) / nblk
          let cur := q2 + ((B - q2) * (i + 1)) / nblk
          acc + (cur - prev) * f cur) 0 ≤
        ∑ q ∈ Finset.Ioc q2 (q2 + ((B - q2) * k) / nblk), f q := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := q2 + ((B - q2) * k) / nblk
      set cur := q2 + ((B - q2) * (k + 1)) / nblk
      have hpc : prev ≤ cur := by
        dsimp only [prev, cur]
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))) _
      have hqp : q2 ≤ prev := Nat.le_add_right _ _
      have hsplit : Finset.Ioc q2 cur = Finset.Ioc q2 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc q2 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc (cur - prev) * f cur
          = ∑ _ ∈ Finset.Ioc prev cur, f cur := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ioc prev cur, f q :=
            Finset.sum_le_sum fun q hq => hf (Finset.mem_Ioc.mp hq).2
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn, Nat.add_sub_of_le hB] at h

private theorem riemann_blocks_sum_monotone_ub (f : ℕ → ℕ) (hf : Monotone f) (B nblk : ℕ)
    (hn : 0 < nblk) :
    (∑ q ∈ Finset.Ioc 0 B, f q) ≤
      (List.range nblk).foldl (fun acc i =>
        let prev := (B * i) / nblk
        let cur := (B * (i + 1)) / nblk
        acc + (cur - prev) * f cur) 0 := by
  have hfold : ∀ k ≤ nblk,
      (∑ q ∈ Finset.Ioc 0 ((B * k) / nblk), f q) ≤
        (List.range k).foldl (fun acc i =>
          let prev := (B * i) / nblk
          let cur := (B * (i + 1)) / nblk
          acc + (cur - prev) * f cur) 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (B * k) / nblk
      set cur := (B * (k + 1)) / nblk
      have hpc : prev ≤ cur := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))
      have hsplit : Finset.Ioc 0 cur = Finset.Ioc 0 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => if h : x ≤ prev then Or.inl ⟨h1, h⟩ else Or.inr ⟨Nat.lt_of_not_le h, h2⟩,
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.trans hpc⟩) (fun ⟨h1, h2⟩ => ⟨lt_of_le_of_lt (Nat.zero_le _) h1, h2⟩)⟩
      have hdisj : Disjoint (Finset.Ioc 0 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc ∑ q ∈ Finset.Ioc prev cur, f q
          ≤ ∑ _ ∈ Finset.Ioc prev cur, f cur :=
            Finset.sum_le_sum fun q hq => hf (Finset.mem_Ioc.mp hq).2
        _ = (cur - prev) * f cur := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn] at h

private theorem foldl_add_shift {α : Type*} (l : List α) (g : α → ℕ) (a : ℕ) :
    l.foldl (fun acc i => acc + g i) a = a + l.foldl (fun acc i => acc + g i) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + g x), ih (g x), Nat.add_assoc]

private theorem qFlat_cap_ge (Jj q : ℕ) (hJ : Jj ≤ 4667)
    (hq : q ≤ max 9199 ((350050 - 25 * Jj) / 26)) : Jj ≤ cap8000 q := by
  unfold cap8000
  split_ifs with hlt
  · exact hJ
  · omega

theorem ambCount8000_ub_ge (B J T : ℕ) : ambCount8000 B J T ≤ ambCount8000_ub B J T := by
  rw [ambCount8000_clamp]
  unfold ambCount8000_ub
  set Bb := min B 10667
  set Jj := min J 4667
  set Tt := min T 1390
  have hB : Bb ≤ 10667 := min_le_right _ _
  have hJ : Jj ≤ 4667 := min_le_right _ _
  have hT : Tt ≤ 1390 := min_le_right _ _
  have hS4 : ambCount8000 Bb Jj Tt ≤ S4_8000 := ambCount8000_le_S4 Bb Jj Tt
  dsimp only
  split_ifs with hlt
  · refine le_min ?_ hS4
    have hsum := ambCount8000_eq_sum Bb Jj Tt hB hJ hT
    have hcap_flat : ∀ q ∈ Finset.range (Bb + 1), min q (cap8000 q) = q := by
      intro q hq
      have hq' : q ≤ Bb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hq9200 : q < 9200 := by omega
      have hc : cap8000 q = 4667 := by unfold cap8000; rw [ite_eq_left hq9200]
      rw [hc]; omega
    have hnat : ambCount8000 Bb Jj Tt =
        ∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : (ambCount8000 Bb Jj Tt : ℤ) =
          ((∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hsum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hcap_flat q hq, Int.toNat_of_nonneg (cappedCount_nonneg q Jj Tt)]
      exact_mod_cast h1
    rw [hnat]
    unfold flatSmallUB
    simp only [cappedNatPure_eq]
    by_cases hB0 : Bb = 0
    · rw [hB0]; simp
    · simp only [beq_iff_eq, hB0, ite_false]
      rw [foldl_add_shift]
      have hsplit : Finset.range (Bb + 1) = insert 0 (Finset.Ioc 0 Bb) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      refine Nat.add_le_add_left ?_ _
      have hmono : Monotone (fun q : ℕ => (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
        Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg a) (by exact_mod_cast hab))
      exact riemann_blocks_sum_monotone_ub _ hmono Bb (min Bb 8) (by omega)
  · refine le_min ?_ hS4
    set qFlat := max 9199 ((350050 - 25 * Jj) / 26)
    set q2 := min Bb qFlat
    have hq2B : q2 ≤ Bb := min_le_left _ _
    have hJq2 : Jj ≤ q2 := by dsimp only [q2, qFlat]; omega
    have hflat : exact4dO1_8000 q2 Jj Tt = ambCount8000 q2 Jj Tt :=
      exact4dO1Raw_eq_ambCount8000 q2 Jj Tt (hq2B.trans hB) hJ hT hJq2
        (fun q hq => qFlat_cap_ge Jj q hJ (hq.trans (min_le_right _ _)))
    rw [hflat]
    by_cases hBq2 : Bb ≤ q2
    · have heq : Bb = q2 := le_antisymm hBq2 hq2B
      rw [heq]; exact Nat.le_add_right _ _
    · have hsumB := ambCount8000_eq_sum Bb Jj Tt hB hJ hT
      have hsum2 := ambCount8000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
      have hsplit : Finset.range (Bb + 1) = Finset.range (q2 + 1) ∪ Finset.Ioc q2 Bb := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 Bb) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
      have htail_nat : ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt =
          ∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
        have h1 : ((ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt : ℕ) : ℤ) =
            ((∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
          have hle : ambCount8000 q2 Jj Tt ≤ ambCount8000 Bb Jj Tt := ambCount8000_mono hq2B le_rfl le_rfl
          rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqgt : q2 < q := (Finset.mem_Ioc.mp hq).1
          have hq9200 : 9200 ≤ q := by dsimp only [q2, qFlat] at hqgt; omega
          have hcap_le : cap8000 q ≤ q := by unfold cap8000; rw [ite_eq_right (by omega)]; omega
          rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
        exact_mod_cast h1
      have hanti : Antitone (fun q => (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
        Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap8000_antitone hab))
      have hle_tail : ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt ≤ taperSumUB q2 Bb Jj Tt := by
        rw [htail_nat]; unfold taperSumUB; rw [ite_eq_right hBq2]
        simp only [cappedNatPure_eq]
        exact riemann_blocks_sum_antitone _ hanti q2 Bb (min (Bb - q2) 8) (by omega) hq2B
      omega

theorem ambCount8000_lb_le (B J T : ℕ) : ambCount8000_lb B J T ≤ ambCount8000 B J T := by
  rw [ambCount8000_clamp]
  unfold ambCount8000_lb
  set Bb := min B 10667
  set Jj := min (min J 4667) Bb
  set Tt := min T 1390
  have hmonoJ : ambCount8000 Bb Jj Tt ≤ ambCount8000 Bb (min J 4667) Tt :=
    ambCount8000_mono le_rfl (min_le_left _ _) le_rfl
  refine le_trans ?_ hmonoJ
  have hB : Bb ≤ 10667 := min_le_right _ _
  have hJ : Jj ≤ 4667 := (min_le_left _ _).trans (min_le_right _ _)
  have hJB : Jj ≤ Bb := min_le_right _ _
  have hT : Tt ≤ 1390 := min_le_right _ _
  set qFlat := max 9199 ((350050 - 25 * Jj) / 26)
  set q2 := min Bb qFlat
  have hq2B : q2 ≤ Bb := min_le_left _ _
  have hJq2 : Jj ≤ q2 := by dsimp only [q2, qFlat]; omega
  have hflat : exact4dO1_8000 q2 Jj Tt = ambCount8000 q2 Jj Tt :=
    exact4dO1Raw_eq_ambCount8000 q2 Jj Tt (hq2B.trans hB) hJ hT hJq2
      (fun q hq => qFlat_cap_ge Jj q hJ (hq.trans (min_le_right _ _)))
  dsimp only; rw [hflat]
  by_cases hBq2 : Bb ≤ q2
  · unfold taperSumLB; rw [ite_eq_left hBq2, add_zero]
    exact ambCount8000_mono hq2B le_rfl le_rfl
  · have hsumB := ambCount8000_eq_sum Bb Jj Tt hB hJ hT
    have hsum2 := ambCount8000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (q2 + 1) ∪ Finset.Ioc q2 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
    have htail_nat : ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt =
        ∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt : ℕ) : ℤ) =
          ((∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        have hle : ambCount8000 q2 Jj Tt ≤ ambCount8000 Bb Jj Tt := ambCount8000_mono hq2B le_rfl le_rfl
        rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqgt : q2 < q := (Finset.mem_Ioc.mp hq).1
        have hq9200 : 9200 ≤ q := by dsimp only [q2, qFlat] at hqgt; omega
        have hcap_le : cap8000 q ≤ q := by unfold cap8000; rw [ite_eq_right (by omega)]; omega
        rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
      Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap8000_antitone hab))
    have hge_tail : taperSumLB q2 Bb Jj Tt ≤ ambCount8000 Bb Jj Tt - ambCount8000 q2 Jj Tt := by
      rw [htail_nat]; unfold taperSumLB; rw [ite_eq_right hBq2]
      simp only [cappedNatPure_eq]
      exact riemann_blocks_sum_antitone_lb _ hanti q2 Bb (min (Bb - q2) 8) (by omega) hq2B
    have hle : ambCount8000 q2 Jj Tt ≤ ambCount8000 Bb Jj Tt := ambCount8000_mono hq2B le_rfl le_rfl
    change ambCount8000 q2 Jj Tt + taperSumLB q2 Bb Jj Tt ≤ ambCount8000 Bb Jj Tt
    omega

/-- Pure `O(1)` 32-block Riemann LOWER bound on `ambCount8000 B J T` (matches C `ambCount_lb32`). -/
def taperSumLB32 (B J T : ℕ) : ℕ :=
  let rem := B - 9199
  (List.range 32).foldl (fun acc i =>
    let prev := 9199 + (rem * i) / 32
    let cur := 9199 + (rem * (i + 1)) / 32
    acc + (cur - prev) * cappedNatPure (cap8000 cur) J T) 0

def ambCount8000_lb32 (B J T : ℕ) : ℕ :=
  let Bb := min B 10667
  let Jj := min (min J 4667) Bb
  let Tt := min T 1390
  if Bb < 9200 then exact4dO1_8000 Bb Jj Tt
  else exact4dO1_8000 9199 Jj Tt + taperSumLB32 Bb Jj Tt

theorem ambCount8000_lb32_le (B J T : ℕ) : ambCount8000_lb32 B J T ≤ ambCount8000 B J T := by
  rw [ambCount8000_clamp]
  unfold ambCount8000_lb32
  set Bb := min B 10667
  set Jj := min (min J 4667) Bb
  set Tt := min T 1390
  have hmonoJ : ambCount8000 Bb Jj Tt ≤ ambCount8000 Bb (min J 4667) Tt :=
    ambCount8000_mono le_rfl (min_le_left _ _) le_rfl
  refine le_trans ?_ hmonoJ
  have hB : Bb ≤ 10667 := min_le_right _ _
  have hJ : Jj ≤ 4667 := (min_le_left _ _).trans (min_le_right _ _)
  have hJB : Jj ≤ Bb := min_le_right _ _
  have hT : Tt ≤ 1390 := min_le_right _ _
  dsimp only
  split_ifs with hlt
  · rw [exact4dO1Raw_eq_ambCount8000 Bb Jj Tt hB hJ hT hJB (fun q hq => by
      unfold cap8000; rw [ite_eq_left (by omega)]; exact hJ)]
  · have h9199B : 9199 ≤ Bb := by omega
    have hflat : exact4dO1_8000 9199 Jj Tt = ambCount8000 9199 Jj Tt :=
      exact4dO1Raw_eq_ambCount8000 9199 Jj Tt (by omega) hJ hT (by omega) (fun q hq => by
        unfold cap8000; rw [ite_eq_left (by omega)]; exact hJ)
    rw [hflat]
    have hsumB := ambCount8000_eq_sum Bb Jj Tt hB hJ hT
    have hsum2 := ambCount8000_eq_sum 9199 Jj Tt (by omega) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (9199 + 1) ∪ Finset.Ioc 9199 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (9199 + 1)) (Finset.Ioc 9199 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
    have htail_nat : ambCount8000 Bb Jj Tt - ambCount8000 9199 Jj Tt =
        ∑ q ∈ Finset.Ioc 9199 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((ambCount8000 Bb Jj Tt - ambCount8000 9199 Jj Tt : ℕ) : ℤ) =
          ((∑ q ∈ Finset.Ioc 9199 Bb, (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        have hle : ambCount8000 9199 Jj Tt ≤ ambCount8000 Bb Jj Tt := ambCount8000_mono h9199B le_rfl le_rfl
        rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqgt : 9199 < q := (Finset.mem_Ioc.mp hq).1
        have hcap_le : cap8000 q ≤ q := by unfold cap8000; rw [ite_eq_right (by omega)]; omega
        rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (cap8000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
      Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap8000_antitone hab))
    have hge_tail : taperSumLB32 Bb Jj Tt ≤ ambCount8000 Bb Jj Tt - ambCount8000 9199 Jj Tt := by
      rw [htail_nat]; unfold taperSumLB32
      simp only [cappedNatPure_eq]
      exact riemann_blocks_sum_antitone_lb _ hanti 9199 Bb 32 (by decide) h9199B
    have hle : ambCount8000 9199 Jj Tt ≤ ambCount8000 Bb Jj Tt := ambCount8000_mono h9199B le_rfl le_rfl
    change ambCount8000 9199 Jj Tt + taperSumLB32 Bb Jj Tt ≤ ambCount8000 Bb Jj Tt
    omega

/-- Convex-hull linear cap `1759 * q + 1468 * u ≤ 23032197 - 1759 * shift` merged with `cap8000`. -/
def capLinShift (q shift : ℕ) : ℕ :=
  max (min 4667 ((23032197 - 1759 * shift - 1759 * q) / 1468)) (cap8000 q)

theorem capLinShift_antitone (shift : ℕ) : Antitone (fun q => capLinShift q shift) := by
  intro a b hab
  unfold capLinShift
  exact max_le_max (min_le_min_left 4667 (Nat.div_le_div_right (by omega))) (cap8000_antitone hab)

theorem jetExponents8000_linear_hull {m : JetExp} (hm : m ∈ jetExponents8000) :
    1759 * m.weight gradeWeight + 1468 * (m 1 + m 2 + m 3) ≤ 23032197 := by
  rcases hm with ⟨hq, hj, ht, hcap⟩
  have hsumO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  have hu : m 1 + m 2 + m 3 ≤ 4667 := by omega
  unfold cap8000 at hcap
  split_ifs at hcap with hlt
  · omega
  · have hq9200 : 9200 ≤ m.weight gradeWeight := by omega
    have hmul : 25 * (m 1 + m 2 + m 3) ≤ 350050 - 26 * m.weight gradeWeight := by omega
    have hqle : m.weight gradeWeight ≤ 10667 := hq
    -- Exact integer check over q ∈ [9200..10667]: 1759*q + 1468*((350050 - 26*q)/25) ≤ 23032197!
    have hlin : ∀ q ∈ Finset.Icc 9200 10667, 1759 * q + 1468 * ((350050 - 26 * q) / 25) ≤ 23032197 := by
      decide
    have hqmem := hlin (m.weight gradeWeight) (Finset.mem_Icc.mpr ⟨hq9200, hqle⟩)
    omega

theorem capLinShift_eq_cap8000_of_ge194 {q shift : ℕ} (hq : 9200 ≤ q) (hs : 194 ≤ shift) :
    capLinShift q shift = cap8000 q := by
  unfold capLinShift cap8000
  rw [ite_eq_right (by omega)]
  have : (23032197 - 1759 * shift - 1759 * q) / 1468 ≤ (350050 - 26 * q) / 25 := by omega
  omega

/-- Shifted ambient exponent set `(jetExponents8000 ∪ {1759*q + 1468*u ≤ 23032197 - 1759*shift}) ∩ Box₄(B, J, T)`. -/
def jetExponentsShift (B J T shift : ℕ) : Set JetExp :=
  { m | m.weight gradeWeight ≤ min B 10667 ∧ m.weight oldWeight ≤ min J 4667 ∧ m 3 ≤ min T 1390 ∧
        m 1 + m 2 + m 3 ≤ capLinShift (m.weight gradeWeight) shift }

theorem jetExponentsShift_finite (B J T shift : ℕ) : (jetExponentsShift B J T shift).Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) (min B 10667)).subset
    (fun _ h => h.1)

/-- Pure `O(1)` 8-block Riemann UPPER bound on `|(jetExponentsShift rb rj rt shift).toFinset|`
(matches C `ambCount_ub_shift` bit-for-bit!). -/
def ambCount8000_ub_shift (rb rj rt shift : ℕ) : ℕ :=
  let Bb := min rb 10667
  let Jj := min rj 4667
  let Tt := min rt 1390
  if Bb < 9200 || 194 ≤ shift then ambCount8000_ub Bb Jj Tt
  else
    let rem := Bb - 9199
    let tail := (List.range 8).foldl (fun acc k =>
      let prev := 9199 + (rem * k) / 8
      let cur := 9199 + (rem * (k + 1)) / 8
      acc + (cur - prev) * cappedNatPure (capLinShift (prev + 1) shift) Jj Tt) 0
    exact4dO1_8000 9199 Jj Tt + tail

theorem ambCount8000_ub_shift_ge (rb rj rt shift : ℕ) :
    (jetExponentsShift_finite rb rj rt shift).toFinset.card ≤ ambCount8000_ub_shift rb rj rt shift := by
  set Bb := min rb 10667
  set Jj := min rj 4667
  set Tt := min rt 1390
  have hB : Bb ≤ 10667 := min_le_right _ _
  have hJ : Jj ≤ 4667 := min_le_right _ _
  have hT : Tt ≤ 1390 := min_le_right _ _
  -- Fiber decomposition by grade q = m.weight gradeWeight ∈ [0..Bb] (exact same trim/fill bijection as ambCount8000_eq_sum!)
  have hcard_eq : ((jetExponentsShift_finite rb rj rt shift).toFinset.card : ℤ) =
      ∑ q ∈ Finset.range (Bb + 1),
        cappedCount (min q (capLinShift q shift) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    let S := (jetExponentsShift_finite rb rj rt shift).toFinset
    let Tset := (Finset.range (Bb + 1)).sigma fun q =>
      cappedColumns (min q (capLinShift q shift)) Jj Tt
    let mk4 (a0 a1 a2 a3 : ℕ) : JetExp :=
      Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
    have hmk0 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 0 = a0 := fun _ _ _ _ => rfl
    have hmk1 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 1 = a1 := fun _ _ _ _ => rfl
    have hmk2 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 2 = a2 := fun _ _ _ _ => rfl
    have hmk3 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 3 = a3 := fun _ _ _ _ => rfl
    have hsumG : ∀ m : JetExp, m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
      intro m; simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have hsumO : ∀ m : JetExp, m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
      intro m; simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    let trim (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (min q (capLinShift q shift) - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    let fill (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (q - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    have hbij : S.card = Tset.card := by
      refine Finset.card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
        (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Set.Finite.mem_toFinset] at hm
        rcases hm with ⟨hmB, hmJ, hmT, hmC⟩
        have hq : m.weight gradeWeight < Bb + 1 := Nat.lt_succ_of_le hmB
        have hdiff : m 1 + m 2 + m 3 ≤ min (m.weight gradeWeight) (capLinShift (m.weight gradeWeight) shift) := by
          have h1 : m 1 + m 2 + m 3 ≤ m.weight gradeWeight := by rw [hsumG]; omega
          exact le_min h1 hmC
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
        rw [mem_cappedColumns, mem_cumulativeColumns]
        have htG : (trim (m.weight gradeWeight) m).weight gradeWeight =
            min (m.weight gradeWeight) (capLinShift (m.weight gradeWeight) shift) := by
          rw [hsumG]; simp only [trim, hmk0, hmk1, hmk2, hmk3]; omega
        have htO : (trim (m.weight gradeWeight) m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [trim, hmk1, hmk2, hmk3]
        have ht3 : (trim (m.weight gradeWeight) m) 3 = m 3 := hmk3 _ _ _ _
        exact ⟨⟨by exact_mod_cast htG, by rw [htO]; exact_mod_cast hmJ⟩,
          by rw [ht3]; exact_mod_cast hmT⟩
      · rintro ⟨q, m⟩ hu
        have hq : q < Bb + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hu).1
        have hm := (Finset.mem_sigma.mp hu).2
        rw [mem_cappedColumns, mem_cumulativeColumns] at hm
        have hmG : m.weight gradeWeight = min q (capLinShift q shift) := by exact_mod_cast hm.1.1
        have hmO : m.weight oldWeight ≤ Jj := by exact_mod_cast hm.1.2
        have hm3 : m 3 ≤ Tt := by exact_mod_cast hm.2
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift q shift) := by rw [← hmG, hsumG]; omega
        have hfG : (fill q m).weight gradeWeight = q := by
          rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
        have hfO : (fill q m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [fill, hmk1, hmk2, hmk3]
        have hf3 : (fill q m) 3 = m 3 := hmk3 _ _ _ _
        have hfD : (fill q m) 1 + (fill q m) 2 + (fill q m) 3 = m 1 + m 2 + m 3 := by
          simp only [fill, hmk1, hmk2, hmk3]
        rw [Set.Finite.mem_toFinset]
        dsimp only
        exact ⟨by omega, by omega, by omega, by rw [hfG, hfD]; exact hdiff.trans (min_le_right _ _)⟩
      · intro m _
        ext i; fin_cases i
        · change (fill (m.weight gradeWeight) (trim (m.weight gradeWeight) m)) 0 = m 0
          simp only [fill, trim, hmk0, hmk1, hmk2, hmk3]; rw [hsumG]; omega
        · exact hmk1 _ _ _ _
        · exact hmk2 _ _ _ _
        · exact hmk3 _ _ _ _
      · rintro ⟨q, m⟩ hu
        have hm := (Finset.mem_sigma.mp hu).2
        rw [mem_cappedColumns, mem_cumulativeColumns] at hm
        have hmG : m.weight gradeWeight = min q (capLinShift q shift) := by exact_mod_cast hm.1.1
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift q shift) := by rw [← hmG, hsumG]; omega
        have hfG : (fill q m).weight gradeWeight = q := by
          rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
        refine Sigma.ext hfG ?_
        apply heq_of_eq; rw [hfG]
        ext i; fin_cases i
        · change (trim q (fill q m)) 0 = m 0
          simp only [trim, fill, hmk0, hmk1, hmk2, hmk3]; rw [hsumG] at hmG; omega
        · exact hmk1 _ _ _ _
        · exact hmk2 _ _ _ _
        · exact hmk3 _ _ _ _
    change (S.card : ℤ) = _
    rw [hbij, Finset.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ => by
      simpa only [Nat.cast_min] using capped_card K1_13_2_2_2.proof (min q (capLinShift q shift)) Jj Tt
  unfold ambCount8000_ub_shift
  dsimp only
  split_ifs with hcond
  · have hsub : (jetExponentsShift_finite rb rj rt shift).toFinset.card ≤ ambCount8000 Bb Jj Tt := by
      have hsub_set : (jetExponentsShift_finite rb rj rt shift).toFinset ⊆
          jetColumns8000.filter (fun m => fitsBox8000 Bb Jj Tt m) := by
        intro m hm
        rw [Set.Finite.mem_toFinset] at hm
        rcases hm with ⟨hmB, hmJ, hmT, hmC⟩
        rw [Finset.mem_filter, jetColumns8000, Set.Finite.mem_toFinset]
        refine ⟨⟨hmB.trans hB, hmJ.trans hJ, hmT.trans hT, ?_⟩, ?_⟩
        · rcases Bool.or_eq_true_iff.mp hcond with hlt | hs194
          · have hq9200 : m.weight gradeWeight < 9200 := by
              have : Bb < 9200 := of_decide_eq_true hlt; omega
            unfold cap8000; rw [ite_eq_left hq9200]
            have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
            omega
          · have hs : 194 ≤ shift := of_decide_eq_true hs194
            by_cases hq9200 : m.weight gradeWeight < 9200
            · unfold cap8000; rw [ite_eq_left hq9200]
              have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
                simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
              omega
            · rwa [capLinShift_eq_cap8000_of_ge194 (by omega) hs] at hmC
        · simp only [fitsBox8000, decide_eq_true_eq]; exact ⟨hmB, hmJ, hmT⟩
      exact Finset.card_le_card hsub_set
    exact hsub.trans (ambCount8000_ub_ge Bb Jj Tt)
  · have h9199B : 9199 ≤ Bb := by
      have : ¬ (Bb < 9200) := fun h => hcond (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
      omega
    have hflat : exact4dO1_8000 9199 Jj Tt = ambCount8000 9199 Jj Tt :=
      exact4dO1Raw_eq_ambCount8000 9199 Jj Tt (by omega) hJ hT (by omega) (fun q hq => by
        unfold cap8000; rw [ite_eq_left (by omega)]; exact hJ)
    rw [hflat]
    have hsum2 := ambCount8000_eq_sum 9199 Jj Tt (by omega) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (9199 + 1) ∪ Finset.Ioc 9199 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (9199 + 1)) (Finset.Ioc 9199 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    have hle_sum : (jetExponentsShift_finite rb rj rt shift).toFinset.card ≤
        ambCount8000 9199 Jj Tt +
          ∑ q ∈ Finset.Ioc 9199 Bb, (cappedCount (capLinShift q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((jetExponentsShift_finite rb rj rt shift).toFinset.card : ℤ) ≤
          (ambCount8000 9199 Jj Tt : ℤ) +
            ((∑ q ∈ Finset.Ioc 9199 Bb, (cappedCount (capLinShift q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hcard_eq, hsplit, Finset.sum_union hdisj, hsum2, Nat.cast_sum]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun q hq => ?_
          have hq9200 : q < 9200 := by have := Finset.mem_range.mp hq; omega
          have hc1 : cap8000 q = 4667 := by unfold cap8000; rw [ite_eq_left hq9200]
          have hc2 : capLinShift q shift = 4667 := by
            unfold capLinShift; rw [hc1]; omega
          rw [hc1, hc2, ← Nat.cast_min]
        · refine Finset.sum_le_sum fun q hq => ?_
          have hqgt : 9199 < q := (Finset.mem_Ioc.mp hq).1
          have hle_c : capLinShift q shift ≤ q := by
            unfold capLinShift cap8000; rw [ite_eq_right (by omega)]; omega
          rw [← Nat.cast_min, min_eq_right hle_c, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (capLinShift q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) :=
      fun a b hab => Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast capLinShift_antitone shift hab))
    simpa only [cappedNatPure_eq] using
      hle_sum.trans (Nat.add_le_add_left (riemann_blocks_sum_antitone _ hanti 9199 Bb 8 (by decide) h9199B) _)

/-! ## Section 3: Exact `ℤ` 3×3 Copositivity & 27-Subcone Simplicial Decomposition -/

private def checkCopos3One (d0 d1 d2 b01 b02 b12 : ℤ) : Bool :=
  if d0 == 0 then
    decide (0 ≤ b01 ∧ 0 ≤ b02 ∧ (0 ≤ b12 ∨ b12 * b12 ≤ d1 * d2))
  else
    let n01 := min b01 0
    let n02 := min b02 0
    let c11 := d0 * d1 - n01 * n01
    let c22 := d0 * d2 - n02 * n02
    let c12 := d0 * b12 - n01 * n02
    decide (0 ≤ c11 ∧ 0 ≤ c22 ∧ (0 ≤ c12 ∨ c12 * c12 ≤ c11 * c22))

/-- Pure-`ℤ` sufficient check for 3×3 copositivity (`Q(x, y, z) ≥ 0` on `x, y, z ≥ 0`). -/
def checkCopos3 (a00 a11 a22 a01 a02 a12 : ℤ) : Bool :=
  if a00 < 0 || a11 < 0 || a22 < 0 then false
  else
    checkCopos3One a00 a11 a22 a01 a02 a12 ||
    checkCopos3One a11 a22 a00 a12 a01 a02 ||
    checkCopos3One a22 a00 a11 a02 a12 a01

private theorem quad2_nonneg {c11 c22 c12 y z : ℤ} (h11 : 0 ≤ c11) (h22 : 0 ≤ c22)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hdet : 0 ≤ c12 ∨ c12 * c12 ≤ c11 * c22) :
    0 ≤ c11 * y * y + 2 * c12 * y * z + c22 * z * z := by
  rcases hdet with hpos | hsq
  · have h1 : 0 ≤ c11 * y * y := mul_nonneg (mul_nonneg h11 hy) hy
    have h2 : 0 ≤ 2 * c12 * y * z := mul_nonneg (mul_nonneg (by linarith) hy) hz
    have h3 : 0 ≤ c22 * z * z := mul_nonneg (mul_nonneg h22 hz) hz
    linarith
  · by_cases h0 : c11 = 0
    · subst h0
      have hc12 : c12 = 0 := by nlinarith
      subst hc12
      have h3 : 0 ≤ c22 * z * z := mul_nonneg (mul_nonneg h22 hz) hz
      linarith
    · have hpos11 : 0 < c11 := lt_of_le_of_ne h11 (Ne.symm h0)
      have hmul : 0 ≤ c11 * (c11 * y * y + 2 * c12 * y * z + c22 * z * z) := by
        have hid : c11 * (c11 * y * y + 2 * c12 * y * z + c22 * z * z) =
            (c11 * y + c12 * z) ^ 2 + (c11 * c22 - c12 * c12) * z ^ 2 := by ring
        rw [hid]; nlinarith [sq_nonneg (c11 * y + c12 * z), sq_nonneg z]
      nlinarith

private theorem checkCopos3One_sound {d0 d1 d2 b01 b02 b12 x y z : ℤ}
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hchk : checkCopos3One d0 d1 d2 b01 b02 b12 = true) :
    0 ≤ d0 * x * x + d1 * y * y + d2 * z * z + 2 * b01 * x * y + 2 * b02 * x * z + 2 * b12 * y * z := by
  unfold checkCopos3One at hchk
  split_ifs at hchk with hz0
  · have h0 : d0 = 0 := beq_iff_eq.mp hz0
    subst h0
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨h01, h02, hdet⟩ := hchk
    have hq2 := quad2_nonneg hd1 hd2 hy hz hdet
    have hxy : 0 ≤ 2 * b01 * x * y := mul_nonneg (mul_nonneg (by linarith) hx) hy
    have hxz : 0 ≤ 2 * b02 * x * z := mul_nonneg (mul_nonneg (by linarith) hx) hz
    linarith
  · have hne0 : d0 ≠ 0 := by intro h; exact hz0 (beq_iff_eq.mpr h)
    have hpos : 0 < d0 := lt_of_le_of_ne hd0 (Ne.symm hne0)
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨hc11, hc22, hdet⟩ := hchk
    set n01 := min b01 0
    set n02 := min b02 0
    have hn01 : n01 ≤ b01 := min_le_left _ _
    have hn02 : n02 ≤ b02 := min_le_left _ _
    have hq2 := quad2_nonneg hc11 hc22 hy hz hdet
    have hmul : 0 ≤ d0 * (d0 * x * x + d1 * y * y + d2 * z * z +
        2 * n01 * x * y + 2 * n02 * x * z + 2 * b12 * y * z) := by
      have hid : d0 * (d0 * x * x + d1 * y * y + d2 * z * z +
          2 * n01 * x * y + 2 * n02 * x * z + 2 * b12 * y * z) =
          (d0 * x + n01 * y + n02 * z) ^ 2 +
            ((d0 * d1 - n01 * n01) * y * y + 2 * (d0 * b12 - n01 * n02) * y * z +
              (d0 * d2 - n02 * n02) * z * z) := by ring
      rw [hid]; nlinarith [sq_nonneg (d0 * x + n01 * y + n02 * z)]
    have hq0 : 0 ≤ d0 * x * x + d1 * y * y + d2 * z * z +
        2 * n01 * x * y + 2 * n02 * x * z + 2 * b12 * y * z := by nlinarith
    have hxy : 0 ≤ 2 * (b01 - n01) * x * y := mul_nonneg (mul_nonneg (by linarith) hx) hy
    have hxz : 0 ≤ 2 * (b02 - n02) * x * z := mul_nonneg (mul_nonneg (by linarith) hx) hz
    linarith

theorem checkCopos3_sound {a00 a11 a22 a01 a02 a12 x y z : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hchk : checkCopos3 a00 a11 a22 a01 a02 a12 = true) :
    0 ≤ a00 * x * x + a11 * y * y + a22 * z * z +
      2 * a01 * x * y + 2 * a02 * x * z + 2 * a12 * y * z := by
  unfold checkCopos3 at hchk
  by_cases hneg : (a00 < 0 || a11 < 0 || a22 < 0) = true
  · rw [ite_eq_left hneg] at hchk; simp at hchk
  · rw [ite_eq_right hneg] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hneg hchk
    obtain ⟨⟨h00, h11⟩, h22⟩ := hneg
    rcases hchk with (h1 | h2) | h3
    · exact checkCopos3One_sound h00 h11 h22 hx hy hz h1
    · have h := checkCopos3One_sound h11 h22 h00 hy hz hx h2
      linarith
    · have h := checkCopos3One_sound h22 h00 h11 hz hx hy h3
      linarith

/-- The 27 exact simplicial subcones `(mainConeIdx, v0, v1, v2)` partitioning `{3*t ≤ j, j - t ≤ 2*b}`. -/
def subcones27 : Array (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := #[
  (0, (7, 6, 2), (7, 7, 2), (9, 9, 3)),
  (0, (5, 4, 1), (7, 6, 2), (7, 7, 2)),
  (0, (5, 4, 1), (5, 5, 1), (7, 7, 2)),
  (0, (3, 2, 0), (5, 4, 1), (5, 5, 1)),
  (0, (3, 2, 0), (3, 3, 0), (5, 5, 1)),
  (0, (5, 3, 1), (5, 4, 1), (7, 6, 2)),
  (0, (3, 1, 0), (5, 3, 1), (5, 4, 1)),
  (0, (3, 1, 0), (3, 2, 0), (5, 4, 1)),
  (0, (3, 0, 0), (3, 1, 0), (5, 3, 1)),
  (1, (3, 8, 2), (3, 7, 2), (3, 9, 3)),
  (1, (3, 6, 1), (3, 8, 2), (3, 7, 2)),
  (1, (3, 6, 1), (3, 5, 1), (3, 7, 2)),
  (1, (3, 4, 0), (3, 6, 1), (3, 5, 1)),
  (1, (3, 4, 0), (3, 3, 0), (3, 5, 1)),
  (1, (3, 7, 1), (3, 6, 1), (3, 8, 2)),
  (1, (3, 5, 0), (3, 7, 1), (3, 6, 1)),
  (1, (3, 5, 0), (3, 4, 0), (3, 6, 1)),
  (1, (3, 6, 0), (3, 5, 0), (3, 7, 1)),
  (2, (7, 7, 2), (7, 9, 3), (9, 9, 3)),
  (2, (5, 7, 2), (7, 7, 2), (7, 9, 3)),
  (2, (5, 7, 2), (5, 9, 3), (7, 9, 3)),
  (2, (3, 7, 2), (5, 7, 2), (5, 9, 3)),
  (2, (3, 7, 2), (3, 9, 3), (5, 9, 3)),
  (2, (5, 5, 1), (5, 7, 2), (7, 7, 2)),
  (2, (3, 5, 1), (5, 5, 1), (5, 7, 2)),
  (2, (3, 5, 1), (3, 7, 2), (5, 7, 2)),
  (2, (3, 3, 0), (3, 5, 1), (5, 5, 1))
]

private theorem barycentric_subdivide_3 (u v w : ℕ) (hs : 0 < u + v + w) :
    ∃ (i j k : ℕ) (x y z : ℕ), i + j + k = 2 ∧
      ((3 * u = x * (i + 1) + y * i + z * i ∧
        3 * v = x * j + y * (j + 1) + z * j ∧
        3 * w = x * k + y * k + z * (k + 1)) ∨
       (1 ≤ k ∧
        3 * u = x * (i + 1) + y * (i + 1) + z * i ∧
        3 * v = x * (j + 1) + y * j + z * (j + 1) ∧
        3 * w = x * (k - 1) + y * k + z * k)) := by
  set s := u + v + w
  set i := (3 * u) / s
  set j := (3 * v) / s
  set k := (3 * w) / s
  set ru := (3 * u) % s
  set rv := (3 * v) % s
  set rw_ := (3 * w) % s
  have hu : 3 * u = i * s + ru := by rw [mul_comm i s]; exact (Nat.div_add_mod (3 * u) s).symm
  have hv : 3 * v = j * s + rv := by rw [mul_comm j s]; exact (Nat.div_add_mod (3 * v) s).symm
  have hw : 3 * w = k * s + rw_ := by rw [mul_comm k s]; exact (Nat.div_add_mod (3 * w) s).symm
  have hru : ru < s := Nat.mod_lt _ hs
  have hrv : rv < s := Nat.mod_lt _ hs
  have hrw : rw_ < s := Nat.mod_lt _ hs
  have hsum : (i + j + k) * s + (ru + rv + rw_) = 3 * s := by
    have h1 : 3 * u + 3 * v + 3 * w = 3 * s := by dsimp [s]; ring
    have h2 : (i + j + k) * s = i * s + j * s + k * s := by ring
    omega
  have hijk_le : i + j + k ≤ 3 := by
    by_contra hgt
    have h4 : 4 * s ≤ (i + j + k) * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hijk_ge : 1 ≤ i + j + k := by
    by_contra h0
    have h0' : i + j + k = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul, zero_add] at hsum
    linarith
  rcases (show i + j + k = 3 ∨ i + j + k = 2 ∨ i + j + k = 1 by omega) with h3 | h2 | h1
  · have hrz : ru = 0 ∧ rv = 0 ∧ rw_ = 0 := by rw [h3] at hsum; omega
    rcases hrz with ⟨hru0, hrv0, hrw0⟩
    by_cases hi : 1 ≤ i
    · refine ⟨i - 1, j, k, s, 0, 0, by omega, Or.inl ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hi, hu, hru0, add_zero, mul_comm]; simp
      · rw [hv, hrv0, add_zero, mul_comm]; simp
      · rw [hw, hrw0, add_zero, mul_comm]; simp
    · by_cases hj : 1 ≤ j
      · refine ⟨i, j - 1, k, 0, s, 0, by omega, Or.inl ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hu, hru0, add_zero, mul_comm]; simp
        · rw [Nat.sub_add_cancel hj, hv, hrv0, add_zero, mul_comm]; simp
        · rw [hw, hrw0, add_zero, mul_comm]; simp
      · have hk : 1 ≤ k := by omega
        refine ⟨i, j, k - 1, 0, 0, s, by omega, Or.inl ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hu, hru0, add_zero, mul_comm]; simp
        · rw [hv, hrv0, add_zero, mul_comm]; simp
        · rw [Nat.sub_add_cancel hk, hw, hrw0, add_zero, mul_comm]; simp
  · have hrs : ru + rv + rw_ = s := by rw [h2] at hsum; omega
    refine ⟨i, j, k, ru, rv, rw_, h2, Or.inl ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · calc 3 * u = i * s + ru := hu
        _ = i * (ru + rv + rw_) + ru := by rw [← hrs]
        _ = ru * (i + 1) + rv * i + rw_ * i := by ring
    · calc 3 * v = j * s + rv := hv
        _ = j * (ru + rv + rw_) + rv := by rw [← hrs]
        _ = ru * j + rv * (j + 1) + rw_ * j := by ring
    · calc 3 * w = k * s + rw_ := hw
        _ = k * (ru + rv + rw_) + rw_ := by rw [← hrs]
        _ = ru * k + rv * k + rw_ * (k + 1) := by ring
  · have hrs : ru + rv + rw_ = 2 * s := by rw [h1] at hsum; omega
    refine ⟨i, j, k + 1, s - rw_, s - rv, s - ru, by omega, Or.inr ?_⟩
    have hx : (s - rw_) + (s - rv) + (s - ru) = s := by omega
    have hru_eq : ru = (s - rw_) + (s - rv) := by omega
    have hrv_eq : rv = (s - rw_) + (s - ru) := by omega
    have hrw_eq : rw_ = (s - rv) + (s - ru) := by omega
    refine ⟨Nat.succ_pos k, ?_, ?_, ?_⟩
    · calc 3 * u = i * s + ru := hu
        _ = s * i + ((s - rw_) + (s - rv)) := by rw [mul_comm i s, hru_eq]
        _ = ((s - rw_) + (s - rv) + (s - ru)) * i + (s - rw_) + (s - rv) := by rw [hx]; ring
        _ = (s - rw_) * (i + 1) + (s - rv) * (i + 1) + (s - ru) * i := by ring
    · calc 3 * v = j * s + rv := hv
        _ = s * j + ((s - rw_) + (s - ru)) := by rw [mul_comm j s, hrv_eq]
        _ = ((s - rw_) + (s - rv) + (s - ru)) * j + (s - rw_) + (s - ru) := by rw [hx]; ring
        _ = (s - rw_) * (j + 1) + (s - rv) * j + (s - ru) * (j + 1) := by ring
    · rw [Nat.add_sub_cancel]
      calc 3 * w = k * s + rw_ := hw
        _ = s * k + ((s - rv) + (s - ru)) := by rw [mul_comm k s, hrw_eq]
        _ = ((s - rw_) + (s - rv) + (s - ru)) * k + (s - rv) + (s - ru) := by rw [hx]; ring
        _ = (s - rw_) * k + (s - rv) * (k + 1) + (s - ru) * (k + 1) := by ring

/-- **Exact 27-Subcone Simplicial Decomposition:**
Every nonzero `(b, j, t)` with `3 * t ≤ j` and `j ≤ 2 * b + t` admits a subcone `c ∈ subcones27`
and nonnegative integer barycentric weights `(x, y, z)` such that `6 * (b, j, t) = x • v₀ + y • v₁ + z • v₂`
(with `b ≥ j` iff `c.1 = 0`, and `b ≤ j` iff `c.1 ≠ 0`, so `chShape` is strictly linear on every subcone!). -/
theorem cone_decomp_27 (b j t : ℕ) (h3t : 3 * t ≤ j) (h2b : j ≤ 2 * b + t) (hne : 0 < b + j + t) :
    ∃ idx : Fin 27, ∃ x y z : ℕ,
      let sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
      (sc.1 = 0 → j ≤ b) ∧ (sc.1 ≠ 0 → b ≤ j) ∧
      6 * b = x * sc.2.1.1 + y * sc.2.2.1.1 + z * sc.2.2.2.1 ∧
      6 * j = x * sc.2.1.2.1 + y * sc.2.2.1.2.1 + z * sc.2.2.2.2.1 ∧
      6 * t = x * sc.2.1.2.2 + y * sc.2.2.1.2.2 + z * sc.2.2.2.2.2 := by
  by_cases hjb : j ≤ b
  · obtain ⟨i, jj, k, x, y, z, hijk, hcase⟩ :=
      barycentric_subdivide_3 (2 * (b - j)) (2 * (j - 3 * t)) (2 * t) (by omega)
    have hle0 : (0 : ℕ) = 0 → j ≤ b := fun _ => hjb
    have hge0 : (0 : ℕ) ≠ 0 → b ≤ j := fun h => (h rfl).elim
    rcases (show (i = 0 ∧ jj = 0 ∧ k = 2) ∨ (i = 0 ∧ jj = 1 ∧ k = 1) ∨ (i = 0 ∧ jj = 2 ∧ k = 0) ∨
        (i = 1 ∧ jj = 0 ∧ k = 1) ∨ (i = 1 ∧ jj = 1 ∧ k = 0) ∨ (i = 2 ∧ jj = 0 ∧ k = 0) by omega) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
      · exact ⟨⟨0, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · exact ⟨⟨1, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
      · exact ⟨⟨2, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · exact ⟨⟨3, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
      · exact ⟨⟨4, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · omega
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
      · exact ⟨⟨5, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · exact ⟨⟨6, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
      · exact ⟨⟨7, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · omega
    · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
      · exact ⟨⟨8, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · omega
  · by_cases hbig : b + 2 * t ≤ j
    · obtain ⟨i, jj, k, x, y, z, hijk, hcase⟩ :=
        barycentric_subdivide_3 (2 * (j - b - 2 * t)) (2 * (2 * b + t - j)) (2 * t) (by omega)
      have hle0 : (1 : ℕ) = 0 → j ≤ b := fun h => by omega
      have hge0 : (1 : ℕ) ≠ 0 → b ≤ j := fun _ => by omega
      rcases (show (i = 0 ∧ jj = 0 ∧ k = 2) ∨ (i = 0 ∧ jj = 1 ∧ k = 1) ∨ (i = 0 ∧ jj = 2 ∧ k = 0) ∨
          (i = 1 ∧ jj = 0 ∧ k = 1) ∨ (i = 1 ∧ jj = 1 ∧ k = 0) ∨ (i = 2 ∧ jj = 0 ∧ k = 0) by omega) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨9, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨10, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨11, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨12, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨13, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨14, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨15, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨16, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨17, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega
    · obtain ⟨i, jj, k, x, y, z, hijk, hcase⟩ :=
        barycentric_subdivide_3 (2 * j - 6 * t) (j - b) (b + 2 * t - j) (by omega)
      have hle0 : (2 : ℕ) = 0 → j ≤ b := fun h => by omega
      have hge0 : (2 : ℕ) ≠ 0 → b ≤ j := fun _ => by omega
      rcases (show (i = 0 ∧ jj = 0 ∧ k = 2) ∨ (i = 0 ∧ jj = 1 ∧ k = 1) ∨ (i = 0 ∧ jj = 2 ∧ k = 0) ∨
          (i = 1 ∧ jj = 0 ∧ k = 1) ∨ (i = 1 ∧ jj = 1 ∧ k = 0) ∨ (i = 2 ∧ jj = 0 ∧ k = 0) by omega) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨18, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨19, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨20, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨21, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨22, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨_, hu, hv, hw⟩
        · exact ⟨⟨23, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · exact ⟨⟨24, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨25, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega
      · rcases hcase with ⟨hu, hv, hw⟩ | ⟨hk1, _, _, _⟩
        · exact ⟨⟨26, by decide⟩, x, y, z, hle0, hge0, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega, by dsimp [subcones27]; omega⟩
        · omega

/-! ## Section 4: Chamber Shapes & Exact `B_A` Bilinear Coefficients -/

/-- Lift any shape `p` to a Chamber-valid shape `chShape p = ⟨max p.b p.j, p.j, p.t⟩`. -/
def chShape (p : Shape) : Shape := ⟨max p.b p.j, p.j, p.t⟩

theorem inBox_chShape (p : Shape) : InBox p (chShape p) :=
  ⟨le_max_left _ _, le_rfl, le_rfl⟩

theorem chShape_chamber {p : Shape} (h3t : 3 * p.t ≤ p.j) :
    (chShape p).j ≤ (chShape p).b ∧ 3 * (chShape p).t ≤ (chShape p).j :=
  ⟨le_max_right _ _, h3t⟩

/-- Lift tile upper corner `(b_hi, j_hi, t_hi)` (`1 ≤ t_hi`) to a bent-Chamber-valid box `g0Box`. -/
def g0Box (b_hi j_hi t_hi : ℕ) : Shape :=
  let j' := max j_hi (3 * t_hi + 3)
  ⟨max b_hi j', j', t_hi⟩

theorem g0Box_chamber {b_hi j_hi t_hi : ℕ} (ht : 1 ≤ t_hi) :
    (g0Box b_hi j_hi t_hi).j ≤ (g0Box b_hi j_hi t_hi).b ∧
    1 ≤ (g0Box b_hi j_hi t_hi).t ∧
    3 * (g0Box b_hi j_hi t_hi).t + 3 ≤ (g0Box b_hi j_hi t_hi).j :=
  ⟨le_max_right _ _, ht, le_max_right _ _⟩

theorem inBox_g0Box {p : Shape} {b_hi j_hi t_hi : ℕ}
    (hb : p.b ≤ b_hi) (hj : p.j ≤ j_hi) (ht : p.t ≤ t_hi) :
    InBox p (g0Box b_hi j_hi t_hi) :=
  ⟨hb.trans (le_max_left _ _), hj.trans (le_max_left _ _), ht⟩

/-- Direct closed-form symmetric bilinear evaluation `baEval1920 g0 pb pj pt qb qj qt : ℕ`
matching `B_A g0 ⟨pb, pj, pt⟩ ⟨qb, qj, qt⟩` (in units of `1`, i.e., `1920 * mixedVolume`). -/
def baEval1920 (g0 : Shape) (pb pj pt qb qj qt : ℕ) : ℕ :=
  B_A g0 ⟨pb, pj, pt⟩ ⟨qb, qj, qt⟩


/-! ## Section 4B: Exact `O(1)` Chamber-Basis Gram Matrix for `B_A` -/

/-- Exact 6-entry symmetric Gram matrix of `B_A g0` on the 3 Chamber basis shapes
`E0 = ⟨1, 0, 0⟩`, `E1 = ⟨1, 1, 0⟩`, `E2 = ⟨3, 3, 1⟩`. -/
structure BAGram where
  g00 : ℕ
  g01 : ℕ
  g02 : ℕ
  g11 : ℕ
  g12 : ℕ
  g22 : ℕ

def mkBAGram (g0 : Shape) : BAGram :=
  { g00 := B_A g0 ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
    g01 := B_A g0 ⟨1, 0, 0⟩ ⟨1, 1, 0⟩
    g02 := B_A g0 ⟨1, 0, 0⟩ ⟨3, 3, 1⟩
    g11 := B_A g0 ⟨1, 1, 0⟩ ⟨1, 1, 0⟩
    g12 := B_A g0 ⟨1, 1, 0⟩ ⟨3, 3, 1⟩
    g22 := B_A g0 ⟨3, 3, 1⟩ ⟨3, 3, 1⟩ }

/-- `O(1)` pure-`ℕ` evaluation of `B_A g0 p q` for Chamber-valid `p, q` (`j ≤ b`, `3 * t ≤ j`). -/
def evalBAGram (G : BAGram) (pb pj pt qb qj qt : ℕ) : ℕ :=
  let up := pb - pj
  let vp := pj - 3 * pt
  let uq := qb - qj
  let vq := qj - 3 * qt
  up * (G.g00 * uq + G.g01 * vq + G.g02 * qt) +
  vp * (G.g01 * uq + G.g11 * vq + G.g12 * qt) +
  pt * (G.g02 * uq + G.g12 * vq + G.g22 * qt)

/-- Linear weights `(wb, wj, wt) : ℕ × ℕ × ℕ` such that for any Chamber-valid `p = ⟨pb, pj, pt⟩`,
`B_A g0 p ⟨qb, qj, qt⟩ = wb * pb + wj * pj + wt * pt` (exact, non-negative!). -/
def baLinWeights (G : BAGram) (qb qj qt : ℕ) : ℕ × ℕ × ℕ :=
  let qbb := max qb qj
  let qtt := min qt (qj / 3)
  let uq := qbb - qj
  let vq := qj - 3 * qtt
  let l0 := G.g00 * uq + G.g01 * vq + G.g02 * qtt
  let l1 := G.g01 * uq + G.g11 * vq + G.g12 * qtt
  let l2 := G.g02 * uq + G.g12 * vq + G.g22 * qtt
  (l0, l1 - l0, l2 - 3 * l1)

def evalBALin (w : ℕ × ℕ × ℕ) (b j t : ℕ) : ℕ :=
  w.1 * max b j + w.2.1 * j + w.2.2 * t

private theorem B_A_zero_left {g0 q : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) :
    B_A g0 ⟨0, 0, 0⟩ q = 0 := by
  have h := B_A_add_left (p₁ := ⟨0, 0, 0⟩) (p₂ := ⟨0, 0, 0⟩) hb ht hj hq
  have hz : (⟨0, 0, 0⟩ : Shape).plus ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := rfl
  rw [hz] at h
  omega

private theorem B_A_nsmul_left {g0 p q : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) (n : ℕ) :
    B_A g0 ⟨n * p.b, n * p.j, n * p.t⟩ q = n * B_A g0 p q := by
  induction n with
  | zero => simp [B_A_zero_left hb ht hj hq]
  | succ n ih =>
    have hplus : (⟨(n + 1) * p.b, (n + 1) * p.j, (n + 1) * p.t⟩ : Shape) =
        (⟨n * p.b, n * p.j, n * p.t⟩ : Shape).plus p := by
      simp only [Shape.plus]; congr 1 <;> ring
    rw [hplus, B_A_add_left hb ht hj hq, ih]; ring

private theorem B_A_nsmul_right {g0 p q : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j)
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (n : ℕ) :
    B_A g0 p ⟨n * q.b, n * q.j, n * q.t⟩ = n * B_A g0 p q := by
  rw [B_A_symm, B_A_nsmul_left hb ht hj hp, B_A_symm]

/-- **Exact Gram Identity:** `evalBAGram (mkBAGram g0) p.b p.j p.t q.b q.j q.t = B_A g0 p q`
for all Chamber-valid `g0, p, q`. -/
theorem evalBAGram_eq_B_A {g0 p q : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j)
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) :
    evalBAGram (mkBAGram g0) p.b p.j p.t q.b q.j q.t = B_A g0 p q := by
  have hp_dec : p = ((⟨(p.b - p.j) * 1, (p.b - p.j) * 0, (p.b - p.j) * 0⟩ : Shape).plus
      ⟨(p.j - 3 * p.t) * 1, (p.j - 3 * p.t) * 1, (p.j - 3 * p.t) * 0⟩).plus
      ⟨p.t * 3, p.t * 3, p.t * 1⟩ := by
    cases p; simp only [Shape.plus]; congr 1 <;> dsimp only at hp <;> omega
  have hq_dec : q = ((⟨(q.b - q.j) * 1, (q.b - q.j) * 0, (q.b - q.j) * 0⟩ : Shape).plus
      ⟨(q.j - 3 * q.t) * 1, (q.j - 3 * q.t) * 1, (q.j - 3 * q.t) * 0⟩).plus
      ⟨q.t * 3, q.t * 3, q.t * 1⟩ := by
    cases q; simp only [Shape.plus]; congr 1 <;> dsimp only at hq <;> omega
  have hE0 : (⟨1, 0, 0⟩ : Shape).j ≤ (⟨1, 0, 0⟩ : Shape).b ∧ 3 * (⟨1, 0, 0⟩ : Shape).t ≤ (⟨1, 0, 0⟩ : Shape).j := by decide
  have hE1 : (⟨1, 1, 0⟩ : Shape).j ≤ (⟨1, 1, 0⟩ : Shape).b ∧ 3 * (⟨1, 1, 0⟩ : Shape).t ≤ (⟨1, 1, 0⟩ : Shape).j := by decide
  have hE2 : (⟨3, 3, 1⟩ : Shape).j ≤ (⟨3, 3, 1⟩ : Shape).b ∧ 3 * (⟨3, 3, 1⟩ : Shape).t ≤ (⟨3, 3, 1⟩ : Shape).j := by decide
  have hexpand_right (e : Shape) (he : e.j ≤ e.b ∧ 3 * e.t ≤ e.j) :
      B_A g0 e q = (q.b - q.j) * B_A g0 e ⟨1, 0, 0⟩ + (q.j - 3 * q.t) * B_A g0 e ⟨1, 1, 0⟩ +
        q.t * B_A g0 e ⟨3, 3, 1⟩ := by
    conv_lhs => rw [hq_dec]
    rw [B_A_add_right hb ht hj he, B_A_add_right hb ht hj he,
      B_A_nsmul_right (q := ⟨1, 0, 0⟩) hb ht hj he (q.b - q.j),
      B_A_nsmul_right (q := ⟨1, 1, 0⟩) hb ht hj he (q.j - 3 * q.t),
      B_A_nsmul_right (q := ⟨3, 3, 1⟩) hb ht hj he q.t]
  conv_rhs => rw [hp_dec]
  rw [B_A_add_left hb ht hj hq, B_A_add_left hb ht hj hq,
    B_A_nsmul_left (p := ⟨1, 0, 0⟩) hb ht hj hq (p.b - p.j),
    B_A_nsmul_left (p := ⟨1, 1, 0⟩) hb ht hj hq (p.j - 3 * p.t),
    B_A_nsmul_left (p := ⟨3, 3, 1⟩) hb ht hj hq p.t,
    hexpand_right _ hE0, hexpand_right _ hE1, hexpand_right _ hE2]
  unfold evalBAGram mkBAGram
  rw [B_A_symm g0 ⟨1, 1, 0⟩ ⟨1, 0, 0⟩, B_A_symm g0 ⟨3, 3, 1⟩ ⟨1, 0, 0⟩, B_A_symm g0 ⟨3, 3, 1⟩ ⟨1, 1, 0⟩]
  ring

/-- **Exact Linear Evaluation Identity:** For any `p` with `3 * p.t ≤ p.j` and any box `(qb, qj, qt)`,
`B_A g0 (chShape p) ⟨max qb qj, qj, min qt (qj / 3)⟩ = evalBALin (baLinWeights (mkBAGram g0) qb qj qt) p.b p.j p.t`! -/
theorem evalBALin_eq_B_A {g0 p : Shape} {qb qj qt : ℕ}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j)
    (hp3t : 3 * p.t ≤ p.j) :
    evalBALin (baLinWeights (mkBAGram g0) qb qj qt) p.b p.j p.t =
      B_A g0 (chShape p) ⟨max qb qj, qj, min qt (qj / 3)⟩ := by
  set qC : Shape := ⟨max qb qj, qj, min qt (qj / 3)⟩
  have hqC : qC.j ≤ qC.b ∧ 3 * qC.t ≤ qC.j := ⟨le_max_right _ _, by dsimp [qC]; omega⟩
  have hpC : (chShape p).j ≤ (chShape p).b ∧ 3 * (chShape p).t ≤ (chShape p).j := chShape_chamber hp3t
  rw [← evalBAGram_eq_B_A hb ht hj hpC hqC]
  have hE0 : (⟨1, 0, 0⟩ : Shape).j ≤ (⟨1, 0, 0⟩ : Shape).b ∧ 3 * (⟨1, 0, 0⟩ : Shape).t ≤ (⟨1, 0, 0⟩ : Shape).j := by decide
  have hE1 : (⟨1, 1, 0⟩ : Shape).j ≤ (⟨1, 1, 0⟩ : Shape).b ∧ 3 * (⟨1, 1, 0⟩ : Shape).t ≤ (⟨1, 1, 0⟩ : Shape).j := by decide
  have hE2 : (⟨3, 3, 1⟩ : Shape).j ≤ (⟨3, 3, 1⟩ : Shape).b ∧ 3 * (⟨3, 3, 1⟩ : Shape).t ≤ (⟨3, 3, 1⟩ : Shape).j := by decide
  have hl0 : (mkBAGram g0).g00 * (qC.b - qC.j) + (mkBAGram g0).g01 * (qC.j - 3 * qC.t) + (mkBAGram g0).g02 * qC.t =
      B_A g0 ⟨1, 0, 0⟩ qC := by
    have h := evalBAGram_eq_B_A hb ht hj hE0 hqC
    simpa [evalBAGram] using h
  have hl1 : (mkBAGram g0).g01 * (qC.b - qC.j) + (mkBAGram g0).g11 * (qC.j - 3 * qC.t) + (mkBAGram g0).g12 * qC.t =
      B_A g0 ⟨1, 1, 0⟩ qC := by
    have h := evalBAGram_eq_B_A hb ht hj hE1 hqC
    simpa [evalBAGram] using h
  have hl2 : (mkBAGram g0).g02 * (qC.b - qC.j) + (mkBAGram g0).g12 * (qC.j - 3 * qC.t) + (mkBAGram g0).g22 * qC.t =
      B_A g0 ⟨3, 3, 1⟩ qC := by
    have h := evalBAGram_eq_B_A hb ht hj hE2 hqC
    simpa [evalBAGram] using h
  have hle01 : B_A g0 ⟨1, 0, 0⟩ qC ≤ B_A g0 ⟨1, 1, 0⟩ qC :=
    B_A_mono_left hb ht hj hqC ⟨le_rfl, Nat.zero_le 1, le_rfl⟩
  have hle12 : 3 * B_A g0 ⟨1, 1, 0⟩ qC ≤ B_A g0 ⟨3, 3, 1⟩ qC := by
    have h3 : 3 * B_A g0 ⟨1, 1, 0⟩ qC = B_A g0 ⟨3, 3, 0⟩ qC :=
      (B_A_nsmul_left (p := ⟨1, 1, 0⟩) hb ht hj hqC 3).symm
    rw [h3]
    exact B_A_mono_left hb ht hj hqC ⟨le_rfl, le_rfl, Nat.zero_le 1⟩
  unfold evalBALin baLinWeights evalBAGram chShape
  dsimp only [qC] at hl0 hl1 hl2 hle01 hle12 ⊢
  set L0 := (mkBAGram g0).g00 * (max qb qj - qj) + (mkBAGram g0).g01 * (qj - 3 * min qt (qj / 3)) +
      (mkBAGram g0).g02 * min qt (qj / 3)
  set L1 := (mkBAGram g0).g01 * (max qb qj - qj) + (mkBAGram g0).g11 * (qj - 3 * min qt (qj / 3)) +
      (mkBAGram g0).g12 * min qt (qj / 3)
  set L2 := (mkBAGram g0).g02 * (max qb qj - qj) + (mkBAGram g0).g12 * (qj - 3 * min qt (qj / 3)) +
      (mkBAGram g0).g22 * min qt (qj / 3)
  have h01 : L0 ≤ L1 := by rw [hl0, hl1]; exact hle01
  have h12 : 3 * L1 ≤ L2 := by rw [hl1, hl2]; exact hle12
  have hpbj : p.j ≤ max p.b p.j := le_max_right _ _
  have hlin : L0 * max p.b p.j + (L1 - L0) * p.j + (L2 - 3 * L1) * p.t =
      (max p.b p.j - p.j) * L0 + (p.j - 3 * p.t) * L1 + p.t * L2 := by
    zify [h01, h12, hpbj, hp3t]; ring
  exact hlin

/-! ## Section 5: Ultra-Fast Explicit-Witness Pure-`ℕ`/`ℤ` Tile Certificate Checkers (`v7`) -/

def BAGram.beq (G1 G2 : BAGram) : Bool :=
  G1.g00 == G2.g00 && G1.g01 == G2.g01 && G1.g02 == G2.g02 &&
  G1.g11 == G2.g11 && G1.g12 == G2.g12 && G1.g22 == G2.g22

theorem BAGram.beq_iff (G1 G2 : BAGram) : G1.beq G2 = true ↔ G1 = G2 := by
  cases G1; cases G2
  simp [BAGram.beq, and_assoc]

def slopeVal (k b j t : ℕ) : ℕ :=
  match k with
  | 0 => b + 5 * j + 9 * t
  | 1 => b + 10 * j + 18 * t
  | 2 => b + 20 * j + 35 * t
  | 3 => 2 * b + 5 * j + 10 * t
  | 4 => b + 3 * j + 18 * t
  | 5 => b + 8 * j + 5 * t
  | 6 => b + 5 * j
  | 7 => b + 10 * j
  | 8 => b + 16 * j
  | 9 => b + 25 * j
  | 10 => b + 40 * j
  | 11 => b + 70 * j
  | 12 => b + 2 * j
  | _ => b

theorem slopeVal_add (k b₁ j₁ t₁ b₂ j₂ t₂ : ℕ) :
    slopeVal k (b₁ + b₂) (j₁ + j₂) (t₁ + t₂) = slopeVal k b₁ j₁ t₁ + slopeVal k b₂ j₂ t₂ := by
  unfold slopeVal
  split <;> ring

theorem slopeVal_mul (k c b j t : ℕ) :
    slopeVal k (c * b) (c * j) (c * t) = c * slopeVal k b j t := by
  unfold slopeVal
  split <;> ring

theorem slopeVal_mono (k : ℕ) {b₁ b₂ j₁ j₂ t₁ t₂ : ℕ} (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) (ht : t₁ ≤ t₂) :
    slopeVal k b₁ j₁ t₁ ≤ slopeVal k b₂ j₂ t₂ := by
  unfold slopeVal
  split <;> omega

/-- Compact per-tile certificate record emitted into sharded Lean files. -/
structure TileCert where
  b_lo : ℕ
  b_hi : ℕ
  j_lo : ℕ
  j_hi : ℕ
  t_lo : ℕ
  t_hi : ℕ
  ex_num : ℕ
  gram : BAGram
  alpha_N : Array ℕ -- length 14, scaled by SCALE_A = 10^9
  isTypeA : Bool
  /-- For Type B: `(r, N_r, b2_idx, sub_idx, hstream)` breakpoints (`-1` = unused). -/
  bps : Array (ℕ × ℕ × ℤ × ℤ × List ℕ)

/-- 2D 64-wide table for `wSub` (`182 × 64` rows → >220× faster kernel lookup than 1D `Array`!). -/
abbrev WSubTable := Array (Array (ℕ × ℕ × ℕ × ℕ))

def wSubGet (wSub : WSubTable) (idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (wSub[idx >>> 6]!)[idx &&& 63]!

/-- Pure-`ℕ` `O(1)` sound upper bound on `dim(B₀ ∩ I^{(r)})` via pre-verified step-4 2D `wSub` table. -/
def wCapCountN (wSub : WSubTable) (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  let Dw := B_MAX8000 + 5 * J_MAX8000 + 9 * T_MAX8000
  if Dw < L then 0
  else
    let idx := min (L / 4) 11628
    let entry := wSubGet wSub idx
    if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then
      S4_8000 - entry.2.2.2
    else S4_8000

/-- Pure-`ℕ` 100%-sound verification of `ex_num` (R7 tail sum over `v = 2 .. (2*W_hi)/11` OR zero-`√` Cauchy–Schwarz). -/
def exR7Loop (W_hi t_lo MA_u : ℕ) (v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    let drop := if v ≤ t_lo + 1 then 25 * (v - 1) else 25
    let w1 := W_hi - drop
    let w2 := (2 * W_hi) / v
    let wu := min w1 w2
    exR7Loop W_hi t_lo MA_u (v + 1) fuel (acc + min (capW8000 wu) MA_u)

def checkExNumN (W_lo W_hi t_lo : ℕ) (g0 : Shape) (G : BAGram) (ex_num : ℕ) : Bool :=
  let MA_u := capW8000 W_lo
  let vmax := (2 * W_hi) / 11
  let r7sum := if vmax < 2 then 0 else exR7Loop W_hi t_lo MA_u 2 (vmax - 1) 0
  if EX_DEN * r7sum ≤ ex_num * MA_u then true
  else
    let Ms_u := if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0
    let Q_self := evalBAGram G g0.b g0.j g0.t g0.b g0.j g0.t
    decide (EX_DEN * EX_DEN * Ms_u * Q_self ≤
      1920 * CAP_UNIT * ex_num * MA_u * (ex_num * MA_u + EX_DEN * Ms_u))

/-- Pure-`ℤ` verification of `alpha_N[0..13]` over `globalOwnW[W_lo - 1]` (`W < W_lo`) + 27-subcone `checkCopos3` (`W ≥ W_lo`). -/
def checkAlphaAllN (W_lo : ℕ) (g0 : Shape) (G : BAGram)
    (gOwnRow : Array ℕ) (alpha_N : Array ℕ) : Bool :=
  if alpha_N.size != 14 || gOwnRow.size != 14 then false
  else
    let MA_u := capW8000 W_lo
    let MA1920 : ℤ := (1920 * MA_u * CAP_UNIT : ℕ)
    let U0 : ℤ := (W_lo : ℕ)
    let scA : ℤ := (SCALE_A : ℕ)
    (List.range 14).all fun k =>
      let aN := alpha_N[k]!
      let aZ : ℤ := (aN : ℕ)
      if aN == 0 || !(gOwnRow[k]! * 1000 ≤ aN * MA_u) then false
      else
        (List.range 27).all fun ci =>
          let sc := subcones27[ci]!
          let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
          let c0b := max v0.1 v0.2.1; let c1b := max v1.1 v1.2.1; let c2b := max v2.1 v2.2.1
          let S0 : ℤ := (slopeVal k v0.1 v0.2.1 v0.2.2 : ℕ)
          let S1 : ℤ := (slopeVal k v1.1 v1.2.1 v1.2.2 : ℕ)
          let S2 : ℤ := (slopeVal k v2.1 v2.2.1 v2.2.2 : ℕ)
          let L0 : ℤ := (evalBAGram G g0.b g0.j g0.t c0b v0.2.1 v0.2.2 : ℕ)
          let L1 : ℤ := (evalBAGram G g0.b g0.j g0.t c1b v1.2.1 v1.2.2 : ℕ)
          let L2 : ℤ := (evalBAGram G g0.b g0.j g0.t c2b v2.2.1 v2.2.2 : ℕ)
          if L0 * scA ≤ aZ * S0 * MA1920 && L1 * scA ≤ aZ * S1 * MA1920 && L2 * scA ≤ aZ * S2 * MA1920 then
            true
          else
            let W0 : ℤ := (v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ)
            let W1 : ℤ := (v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ)
            let W2 : ℤ := (v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ)
            let q00 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℕ)
            let q11 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℕ)
            let q22 : ℤ := (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℕ)
            let q01 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℕ)
            let q02 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℕ)
            let q12 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℕ)
            let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
              MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
              2 * U0 * scA * scA * Qim
            checkCopos3
              (mkM S0 S0 W0 W0 q00) (mkM S1 S1 W1 W1 q11) (mkM S2 S2 W2 W2 q22)
              (mkM S0 S1 W0 W1 q01) (mkM S0 S2 W0 W2 q02) (mkM S1 S2 W1 W2 q12)

/-- Pure-`ℕ` `tailCapU` for `j ∈ [1 .. min (2*J) r_max]`. -/
def tailCapU (MA_u B J T j : ℕ) : ℕ :=
  if 2 * J < j then 0
  else min (capW8000 ((2 * (B + 5 * J + 9 * T)) / j)) MA_u

/-- Allocation-free tail-recursive sum `∑_{j=1}^{n} tailCapU MA_u B J T j`. -/
def tailCapSumLoop (MA_u B J T : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, j, acc => tailCapSumLoop MA_u B J T fuel (j + 1) (acc + tailCapU MA_u B J T j)

def tailCapSum (MA_u B J T n : ℕ) : ℕ := tailCapSumLoop MA_u B J T n 1 0

/-- Allocation-free check `∀ k < 14, lhs ≤ rhs * alpha_N[k] * slopeVal k rb rj rt`. -/
def slopesCheckLoop (alpha_N : Array ℕ) (rb rj rt lhs rhs : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if lhs ≤ rhs * alpha_N[k]! * slopeVal k rb rj rt then
      slopesCheckLoop alpha_N rb rj rt lhs rhs k
    else false

/-- `O(1)` endpoint fast-reject for linear `slopeVal k` over `e0 ∈ [0 .. emax]`. -/
def slopesEndpointReject (alpha_N : Array ℕ) (b0 j0 t0 rem0 b1 j1 t1 rem1 : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let a := alpha_N[k]!
    if (4 * EX_DEN) * a * slopeVal k b0 j0 t0 < rem0 * SCALE_A &&
       (4 * EX_DEN) * a * slopeVal k b1 j1 t1 < rem1 * SCALE_A then
      true
    else
      slopesEndpointReject alpha_N b0 j0 t0 rem0 b1 j1 t1 rem1 k

/-- Allocation-free quarter-step `canFitN` `e0`-loop (`0 ≤ e0 ≤ emax`), fastest-first (`evalBALin → slopes → tailCapSum`). -/
def canFitE0Loop (b_lo j_lo t_lo MA_u MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e0 =>
    let rb := B - e0 * b_lo
    let rj := J - e0 * j_lo
    let rt := T - e0 * t_lo
    let sub := 4 * e0 * (EX_DEN + ex_num)
    let hit :=
      if s_lo * EX_DEN ≤ sub then true
      else if rj == 0 then false
      else
        let rem4E := s_lo * EX_DEN - sub
        if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
        else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
        else
          let r_rem := max 1 (r_max - e0)
          let ksum_r := tailCapSum MA_u rb rj rt (min (2 * rj) r_rem)
          !(4 * EX_DEN * ksum_r < rem4E * MA_u)
    if hit then true else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel (e0 + 1)

/-- Pure-`ℕ` quarter-step `canFitN` with `O(1)` convex/linear endpoint fast-reject (`s_lo = 4 * k_bar`). -/
def canFitN (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : Bool :=
  if s_lo == 0 then true
  else if J == 0 then false
  else
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
    let sub1 := 4 * emax * (EX_DEN + ex_num)
    if sub1 < s_lo * EX_DEN then
      let rem0 := s_lo * EX_DEN
      let rem1 := s_lo * EX_DEN - sub1
      let b1 := B - emax * b_lo
      let j1 := J - emax * j_lo
      let t1 := T - emax * t_lo
      if evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 &&
         evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 then
        false
      else if slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 then
        false
      else
        let ksum := tailCapSum MA_u B J T (min (2 * J) r_max)
        if 4 * ksum < s_lo * MA_u then false
        else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0
    else
      let ksum := tailCapSum MA_u B J T (min (2 * J) r_max)
      if 4 * ksum < s_lo * MA_u then false
      else canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0

/-- Allocation-free quarter-step `greedySq4M` (`4 * MA_u * sq`, mirrors C `greedySq4M` bit-for-bit!). -/
def greedySq4MLoop (MA_u B J T r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, lin => lin
  | fuel + 1, j, rem, lin =>
    if rem == 0 then lin
    else
      let cap4 := 4 * tailCapU MA_u B J T j
      let x := min cap4 rem
      greedySq4MLoop MA_u B J T r fuel (j + 1) (rem - x) (lin + (2 * (r - j) + 1) * x)

def greedySq4M (MA_u B J T r s_hi : ℕ) : ℕ :=
  let lin4M := greedySq4MLoop MA_u B J T r (min (2 * J) r) 1 (s_hi * MA_u) 0
  4 * r * r * MA_u - lin4M

/-- **Ultra-fast zero-search explicit-witness `HNode` stream verifier** (bit-exact to C `verify_hstream` in `v7`!).
Structural recursion on `fuel` ensures zero well-founded overhead in `decide +kernel`. -/
def checkHStream (b_lo j_lo t_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, w :: rest =>
    let tag := w &&& 63
    if tag == 0 then
      let sm := w >>> 6
      if sm == 0 then
        if s_lo == 0 && 1 < s_hi && hj_lo == 0 then
          match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 0 B2b 0 B2j 0 B2t fuel rest with
          | none => none
          | some rest1 =>
            checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi fuel rest1
        else if s_lo == 0 && 1 < s_hi then
          match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
          | none => none
          | some rest1 =>
            checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
        else none
      else if s_lo < sm && sm < s_hi then
        match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 1 then
      let bm := w >>> 6
      if hb_lo ≤ bm && bm < hb_hi then
        match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 2 then
      let jm := w >>> 6
      if hj_lo ≤ jm && jm < hj_hi then
        match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 3 then
      let tm := w >>> 6
      if ht_lo ≤ tm && tm < ht_hi then
        match checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm fuel rest with
        | none => none
        | some rest1 =>
          checkHStream b_lo j_lo t_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi fuel rest1
      else none
    else if tag == 10 then
      if hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then
        some rest
      else none
    else if tag == 11 then
      if 0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r) then
        some rest
      else none
    else
      let rb := B2b - hb_lo
      let rj := B2j - hj_lo
      let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount8000_ub_shift rb rj rt hb_lo
      if tag == 12 then
        if rc < dim2 then some rest else none
      else
        let rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
        if tag == 13 then
          let MA1920 := 1920 * MA_u * CAP_UNIT
          if 0 < rem_s && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * MA1920) then some rest else none
        else if 14 ≤ tag && tag < 28 then
          let k := tag - 14
          if 0 < rem_s && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A then some rest else none
        else
          let ts := (w >>> 6) &&& 2047
          let js := (w >>> 17) &&& 8191
          let bs := (w >>> 30) &&& 16383
          let m  := (w >>> 44) &&& 255
          if rb < bs || rj < js || rt < ts then none
          else if rc < dim2 then some rest
          else
            let need := rc - dim2 + 1
            if ambCount8000_lb bs js ts < need then none
            else if tag == 30 then
              let sq4M := if s_lo == 0 && hj_lo == 0 then
                            ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                          else greedySq4M MA_u hb_hi hj_hi ht_hi r s_hi
              let wB2 := baLinWeights G rb rj rt
              if evalBALin wB2 bs js ts < sq4M * (480 * CAP_UNIT) then some rest else none
            else if tag == 31 then
              if 0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r) then some rest else none
            else if tag == 32 then
              let Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
              if m == 255 then
                if bs + 5 * js + 9 * ts < W_r_need - Wh_hi then some rest else none
              else if m < r then
                let wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
                let wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
                let wt := min wt1 wt2
                if wt < MA_u then
                  let cw_tm := capInv8000 (MA_u - wt)
                  let r_tm := r - m
                  let Wf1 := if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2
                  if bs + 5 * js + 9 * ts < Wf1 then some rest else none
                else none
              else none
            else none

/-- Pure-`ℕ` Type A tile check (`SingleBox` + `alpha[k]`, zero `h`-tree leaves, bit-exact to C `try_type_A`!). -/
def typeAE0Find (b_lo j_lo t_lo MA1920 : ℕ) (ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, e0 =>
    if B_MAX8000 < e0 * b_lo || J_MAX8000 < e0 * j_lo || T_MAX8000 < e0 * t_lo then none
    else
      let rb := B_MAX8000 - e0 * b_lo
      let rj := J_MAX8000 - e0 * j_lo
      let rt := T_MAX8000 - e0 * t_lo
      let sub := e0 * (EX_DEN + ex_num)
      let ok :=
        if r * EX_DEN ≤ sub then true
        else if rj == 0 then false
        else
          let remE := r * EX_DEN - sub
          if evalBALin wG0 rb rj rt * EX_DEN < remE * MA1920 then false
          else slopesCheckLoop alpha_N rb rj rt (remE * SCALE_A) EX_DEN 14
      if ok then some e0
      else typeAE0Find b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel (e0 + 1)

/-- Tail-recursive Type A summation loop over `r = r0, r0+1, ...` until `wc == 0`, `typeAE0Find = none`, or `c == 0`.
Returns `(tot, stopped)` where `stopped = true` guarantees `dim(B₀ ∩ I^{(r)}) = 0` for all `r ≥ r_stop`. -/
def typeALoop (wSub : WSubTable) (tile : TileCert)
    (W_lo MA1920 : ℕ) (wG0 : ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN wSub r W_lo
    if wc == 0 then (tot, true)
    else
      match typeAE0Find tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r (r + 1) 0 with
      | none => (tot, true)
      | some e0 =>
        let c0 := if e0 == 0 then S4_8000
                  else min S4_8000 (ambCount8000_ub_shift (B_MAX8000 - e0 * tile.b_lo)
                    (J_MAX8000 - e0 * tile.j_lo) (T_MAX8000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        let c := min wc c0
        if c == 0 then (tot, true)
        else typeALoop wSub tile W_lo MA1920 wG0 fuel (r + 1) (tot + c)

def checkTypeAN (wSub : WSubTable) (tile : TileCert)
    (W_lo MA_u : ℕ) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let MA1920 := 1920 * MA_u * CAP_UNIT
  let (tot, stopped) := typeALoop wSub tile W_lo MA1920 wG0 1600 1 0
  stopped && (tot < NEED_8000)

/-- Lookup the tightest breakpoint cap at order `r` from `bps`. -/
def bpsMinAt (r : ℕ) : List (ℕ × ℕ × ℤ × ℤ × List ℕ) → ℕ → ℕ
  | [], cur => cur
  | bp :: rest, cur => bpsMinAt r rest (if bp.1 == r then min cur bp.2.1 else cur)

/-- Tail-recursive Type B summation loop over `r = r0, r0+1, ...` until `wc == 0` or `cur == 0`.
Returns `(tot, stopped)` where `stopped = true` guarantees `dim(B₀ ∩ I^{(r)}) = 0` for all `r ≥ r_stop`. -/
def typeBLoop (wSub : WSubTable) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (W_lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, cur, tot => (tot, cur == 0)
  | fuel + 1, r, cur, tot =>
    let wc := wCapCountN wSub r W_lo
    let cur' := bpsMinAt r bps cur
    let c := min cur' wc
    if c == 0 then (tot, true)
    else typeBLoop wSub bps W_lo fuel (r + 1) cur' (tot + c)

/-- Pure-`ℕ` Type B tile check (`bps` + explicit-witness `checkHStream`). -/
def checkTypeBN (wSub : WSubTable) (b2Tab : Array (ℕ × ℕ × ℕ × ℕ))
    (tile : TileCert) (W_lo MA_u : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let bpsOk := tile.bps.toList.all fun bp =>
    let r := bp.1
    let Nr := bp.2.1
    let b2i := bp.2.2.1
    let subi := bp.2.2.2.1
    let ws := bp.2.2.2.2
    (1 ≤ r) &&
    if 0 ≤ b2i then
      let box := b2Tab[b2i.toNat]!
      let dim2 := box.2.2.2 + Nr - S4_8000
      let W_r_need := if r == 1 then W_lo else (r * W_lo + 1) / 2
      (b2i.toNat < b2Tab.size) &&
      (S4_8000 + 2 ≤ box.2.2.2 + Nr) &&
      match checkHStream tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num G wG0 tile.alpha_N
        r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
        0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
      | some [] => true
      | _ => false
    else if 0 ≤ subi then
      let box := b2Tab[subi.toNat]!
      (subi.toNat < b2Tab.size) &&
      (S4_8000 - box.2.2.2 ≤ Nr) &&
      !(canFitN tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG0 tile.alpha_N
        box.1 box.2.1 box.2.2.1 (4 * r) r)
    else if Nr == 0 then
      !(canFitN tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG0 tile.alpha_N
        B_MAX8000 J_MAX8000 T_MAX8000 (4 * r) r)
    else
      wCapCountN wSub r W_lo ≤ Nr
  if !bpsOk then false
  else
    let (tot, stopped) := typeBLoop wSub tile.bps.toList W_lo 400 1 S4_8000 0
    stopped && (tot < NEED_8000)

/-- Complete pure-`ℕ`/`ℤ` single-tile certificate verifier (checks `tile.gram` ONCE!). -/
def checkTileCert (wSub : WSubTable) (b2Tab : Array (ℕ × ℕ × ℕ × ℕ))
    (gOwnRow : Array ℕ) (tile : TileCert) : Bool :=
  if tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
     tile.t_lo == 0 || tile.t_hi > 22 then
    false
  else
    let W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX
    let W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
    let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
    let G := tile.gram
    if !((mkBAGram g0).beq G) then false
    else
      let wG0 := baLinWeights G g0.b g0.j g0.t
      let MA_u := capW8000 W_lo
      checkExNumN W_lo W_hi tile.t_lo g0 G tile.ex_num &&
      checkAlphaAllN W_lo g0 G gOwnRow tile.alpha_N &&
      (if tile.isTypeA then checkTypeAN wSub tile W_lo MA_u wG0
       else checkTypeBN wSub b2Tab tile W_lo MA_u G wG0)


/-- Closed-form O(1) Chamber bilinear form matching `B_A g0 p q` (zero `List.sublists`, 50× faster in kernel!). -/
private def s3Pers (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

private def chamberMixZPers (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

def baFast (g0 p q : Shape) : ℕ :=
  let c2 := bentGraph77 g0
  let c3 := bentLift77 (K1_13.taylorLength - 4) g0
  let c4 := bentLift77 (K1_13.taylorLength - 3) g0
  (chamberMixZPers p.b p.j p.t q.b q.j q.t
    ((c2.1.b : ℤ) - c2.1.j) ((c2.1.j : ℤ) - 3 * c2.1.t) ((c2.1.t : ℤ) - 2 * c2.2) c2.2
    ((c3.1.b : ℤ) - c3.1.j) ((c3.1.j : ℤ) - 3 * c3.1.t) ((c3.1.t : ℤ) - 2 * c3.2) c3.2
    ((c4.1.b : ℤ) - c4.1.j) ((c4.1.j : ℤ) - 3 * c4.1.t) ((c4.1.t : ℤ) - 2 * c4.2) c4.2).toNat

private def dStepPers (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStepPers_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStepPers b1 j1 t1 h1 (dStepPers b2 j2 t2 h2 f) = dStepPers b2 j2 t2 h2 (dStepPers b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStepPers
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem ambientMixZ_eq_d5Pers (c0 c1 c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStepPers c0.1.b c0.1.j c0.1.t c0.2
        (dStepPers c1.1.b c1.1.j c1.1.t c1.2
          (dStepPers c2.1.b c2.1.j c2.1.t c2.2
            (dStepPers c3.1.b c3.1.j c3.1.t c3.2
              (dStepPers c4.1.b c4.1.j c4.1.t c4.2 Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Low48Price.addBent, K1_13.Shape.plus, dStepPers,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

theorem baFast_eq_B_A (g0 p q : Shape) : baFast g0 p q = B_A g0 p q := by
  unfold baFast B_A
  rw [ambientMix_eq_toNat]
  congr 1
  set c2 := bentGraph77 g0
  set c3 := bentLift77 (K1_13.taylorLength - 4) g0
  set c4 := bentLift77 (K1_13.taylorLength - 3) g0
  symm
  rw [ambientMixZ_eq_d5Pers]
  -- Commute (p, q) past (c2, c3, c4) so (p, q) are innermost!
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStepPers pb pj pt 0
        (dStepPers qb qj qt 0
          (dStepPers b2 j2 t2 h2
            (dStepPers b3 j3 t3 h3
              (dStepPers b4 j4 t4 h4 Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZPers pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    have hcomm :
        dStepPers pb pj pt 0 (dStepPers qb qj qt 0 (dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 Low48Price.bentIntegral)))) =
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Low48Price.bentIntegral)))) := by
      rw [dStepPers_comm qb qj qt 0 b2 j2 t2 h2, dStepPers_comm qb qj qt 0 b3 j3 t3 h3, dStepPers_comm qb qj qt 0 b4 j4 t4 h4]
      rw [dStepPers_comm pb pj pt 0 b2 j2 t2 h2, dStepPers_comm pb pj pt 0 b3 j3 t3 h3, dStepPers_comm pb pj pt 0 b4 j4 t4 h4]
    rw [hcomm]
    have h2step : ∀ b j t h : ℤ,
        dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        ((2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt -
          240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt +
          480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt +
          840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj +
          2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 +
          1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 +
          960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt -
          720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj -
          3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb +
          840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt +
          1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb -
          240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 +
          480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt +
          480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj -
          1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt +
          960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt) * h +
         (-1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 -
          2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj -
          1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 +
          960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj +
          960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb -
          1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt +
          960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj) * h ^ 2 +
         (6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 + 8640 * pt * qb * qt -
          2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj + 4320 * pt ^ 2 * qb -
          3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 - 2880 * pj * qb * qt +
          960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj - 2880 * pj * pt * qb +
          1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb + 4320 * pb * qt ^ 2 -
          2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt - 2880 * pb * pt * qj -
          2880 * pb * pj * qt + 960 * pb * pj * qj) * t * h +
         (-3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 - 2880 * pt * qb * qt +
          960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj - 1440 * pt ^ 2 * qb +
          1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt + 3360 * pj * pt * qt -
          1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt - 1440 * pb * qt ^ 2 +
          960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj + 960 * pb * pj * qt) * j * h +
         (4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 + 4320 * pt ^ 2 * qt -
          1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt - 2880 * pj * pt * qt +
          960 * pj * pt * qj + 480 * pj ^ 2 * qt) * b * h) := by
      intro b j t h; unfold dStepPers Low48Price.bentIntegral; ring
    have hfun : dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Low48Price.bentIntegral) = _ :=
      funext fun b => funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₂)) 0 0 0 0 := by
      simp only [dStepPers]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₁)) 0 0 0 0 := by
      simp only [dStepPers]; ring
    have hd3_rem (ch chh cth cjh cbh : ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by
      simp only [dStepPers]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero,
      hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) +
      7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
        (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by
      simp only [dStepPers, s3Pers]; ring
    have hp2 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h +
          480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by
      simp only [dStepPers]; ring
    have hp3 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h -
          960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) +
        10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) +
        7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by
      simp only [dStepPers, s3Pers]; ring
    have hp4 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h -
          720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) +
      3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by
      simp only [dStepPers, s3Pers]; ring
    have hp5 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h +
          1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) +
          3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
            (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by
      simp only [dStepPers, s3Pers]; ring
    rw [hp1, hp2, hp3, hp4, hp5]
    unfold chamberMixZPers
    ring
  dsimp only
  apply congrArg Int.toNat
  simpa only [Nat.cast_zero] using hgen p.b p.j p.t q.b q.j q.t
    c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2


end Koala6978.Jet4.Subcase2bCertBase

end
