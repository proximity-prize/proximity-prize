import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Plateau
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Rank
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Rem
import ProximityPrize.SubmissionLower.Jet4_Step3Descent

set_option Elab.async true
-- merged module: Jet4_PrimaryRow4_24000
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# `m_p = 24000` 4-Pivot Tapered `Row 4` Primary Bank — Frozen Export (`Jet4_PrimaryRow4_24000`)

Target: Operation Mog-6977 (`A = 179,662`, `D = 133,441`, `W₄ = A - D + 3 = 46,224`).

Combines the verified modules:
- `Jet4_PrimaryRow4_24000_Rank` (`dim = 3,385,093,199,535,198,459,445,912`, `symCount24000 = 1,911,342,284,634,230`)
- `Jet4_PrimaryRow4_24000_Plateau` (4-pivot plateau `q ∈ [13920, 28800)`: `≤ 4,730,750,546,123,225,544`)
- `Jet4_PrimaryRow4_24000_Rem` (`HEAD ≤ 8,017,320,592,809,188,341`, `TAIL ≤ 41,689,695,081,882,450`)

to certify:
- Per-node rank `rankCharge24000 ≤ 12,789,760,834,014,296,335`
- Global source kernel dimension `sourceRank24000 ≥ 32,334,135,463,354,761,003,672`
- `layerNeed24000 = 699,449,443,392,357,312` (`L_4 = 365.946722` layers, `W_kill = 552`, `-8` points below `m_p = 8k`)
- Exports `row4_24000_generic_layers_77` with the exact same `generic_layers` interface as
  `pr714_generic_layers_77` in `Jet4_Step3Descent.lean`.
-/

namespace Koala6978.Jet4.Row4Bank24000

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

abbrev symCount24000 : ℕ := 1911342284634230
abbrev cutoff24000 : ℕ := 24000 * agreement6977 - 1
abbrev layerWidth24000 : ℕ := agreement6977 - bankDegree6977 + 3
abbrev maxOrder24000 : ℕ := 93283
abbrev layerNeed24000 : ℕ := 699449443392357312

def primaryBox24000 : Shape := ⟨32160, 13920, 4320⟩

def TrueWeightLE24000 (D : ℕ) (P : Row 4) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

def JetsBounded24000 (P : Row 4) : Prop := ∀ m ∈ P.support, m ∈ jetExponents24000

def Contact24000 (w : I → K) (P : Row 4) : Prop :=
  ∀ i : I, ∀ S : Polynomial Geom,
    S.eval (embed (node i)) = embed (w i) →
      (Polynomial.X - Polynomial.C (embed (node i))) ^ 24000 ∣ atJet P S

/-- Downward closure of `jetExponents24000` under monomial subtraction (`x + y ∈ box → y ∈ box`). -/
theorem jetExponents24000_downward {x y : JetExp} (h : x + y ∈ jetExponents24000) :
    y ∈ jetExponents24000 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  change (x + y).weight gradeWeight ≤ 32160 at h1
  change (x + y).weight oldWeight ≤ 13920 at h2
  change (x + y) 3 ≤ 4320 at h3
  change (x + y) 1 + (x + y) 2 + (x + y) 3 ≤ cap24000 ((x + y).weight gradeWeight) at h4
  rw [map_add] at h1 h2 h4
  simp only [Finsupp.add_apply] at h3 h4
  have hanti : cap24000 (x.weight gradeWeight + y.weight gradeWeight) ≤ cap24000 (y.weight gradeWeight) :=
    cap24000_antitone (Nat.le_add_left _ _)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Global Rank Budget & Primary Kernel Family -/

@[irreducible] noncomputable def rankCharge24000 : ℕ := ∑ i : BlockIndex24000, debit24000 i

theorem rankCharge24000_eq : rankCharge24000 = ∑ i : BlockIndex24000, debit24000 i := by
  unfold rankCharge24000; rfl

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

theorem rankCharge24000_le : rankCharge24000 ≤ 12789760834014296335 := by
  rw [rankCharge24000_eq]
  refine sum_three_part_le debit24000 _ _ _ _ _ _ _ (fun i => ?_)
    Rem.head_sum_le24000 Plateau.plateau_sum_le24000 Rem.tail_sum_le24000 (by decide)
  by_cases h1 : i.1.val < 13920
  · have h2 : ¬ plateau24000 i := by unfold plateau24000; omega
    have h3 : ¬ (28800 ≤ i.1.val) := by omega
    simp only [h1, h2, h3, ite_true, ite_false, add_zero]
  · by_cases h2 : i.1.val < 28800
    · have hp : plateau24000 i := by unfold plateau24000; omega
      have h3 : ¬ (28800 ≤ i.1.val) := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add, add_zero]
    · have hp : ¬ plateau24000 i := by unfold plateau24000; omega
      have h3 : 28800 ≤ i.1.val := by omega
      simp only [h1, hp, h3, ite_true, ite_false, zero_add]

private theorem row_bounds24000 {A D : ℕ} (Q : Source24000 A D) :
    InBox (shape (toRow Q.1)) primaryBox24000 ∧
      TrueWeightLE24000 D (toRow Q.1) (24000 * A - 1) ∧ JetsBounded24000 (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 32160 ∧
      m.sum (fun i a => i.val * a) ≤ 13920 ∧ m 3 ≤ 4320 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 24000 * A - 1 ∧
      m ∈ jetExponents24000 := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := Q.2 (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents24000 := by
      change m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
        m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight)
      have hG : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
      have hO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
      have hC : (m.optionElim n).weight jetDegreeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
      have hI : (m.optionElim n).weight jetDerivativeWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
          smul_eq_mul, Nat.mul_comm]
      have hD : (m.optionElim n).weight differentiated24000 = m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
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
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 4320 at ht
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

private def nodeMap24000 {A D : ℕ} (x y : Geom) : Source24000 A D →ₗ[Geom] Local :=
  (localConstraintAt 24000 x y).domRestrict (Source24000 A D)

private def wordMap24000 (A D : ℕ) (w : I → K) : Source24000 A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap24000 (embed (node i)) (embed (w i))

private theorem contact_of_word_kernel24000 {A D : ℕ} (w : I → K) (Q : Source24000 A D)
    (hQ : wordMap24000 A D w Q = 0) : Contact24000 w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 24000 (embed (node i)) (embed (w i)) Q.1 := congrFun hQ i
  exact pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi

private theorem high_monomial_vanishes24000 (e : SourceExponent) (c : Geom) (he : 24000 ≤ e none) :
    localConstraintAt 24000 0 0 (MvPolynomial.monomial e c) = 0 := by
  change MvPolynomial.weightedTruncation (localContactWeight 3) 24000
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

private theorem local_range_finite24000 (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 24000 x y).domRestrict (space24000 cap24000))) := by
  let SourceSpace24000 : Submodule Geom SourcePolynomial :=
    MvPolynomial.restrictSupport Geom sourceExponents24000
  let : Module.Finite Geom SourceSpace24000 :=
    MvPolynomial.restrictSupport_finite sourceExponents24000_finite
  have hsub :
      LinearMap.range ((localConstraintAt 24000 x y).domRestrict (space24000 cap24000)) ≤
        LinearMap.range ((localConstraintAt 24000 0 0).domRestrict SourceSpace24000) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space24000 cap24000 := translate24000 cap24000_antitone x y Q
    change localConstraintAt 24000 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 24000 0 0 R ∈ _
    rw [congrArg (localConstraintAt 24000 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 24000
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133441 e
      change e.weight (differentialWeight 133441) ≤ e none + 133441 * e.weight jetDegreeWeight at hw
      have hOld : SourceEligible24000 e := ⟨hg, hj, ht, by omega⟩
      have hMono : monomial e (R.coeff e) ∈ SourceSpace24000 :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes24000 _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem rank_at_position24000 {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap24000 (A := A) (D := D) x y)) ≤ rankCharge24000 := by
  let := local_range_finite24000 x y
  have hr := local_rank24000 x y
  rw [← rankCharge24000_eq] at hr
  refine (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

private theorem sumConstant24000 {ι : Type*} [Fintype ι] (c : ℕ) :
    (∑ _ : ι, c) = Fintype.card ι * c := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem word_rank24000 (A D : ℕ) (hD : 3 < D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap24000 A D w)) ≤ 262144 * rankCharge24000 := by
  let : Fact (3 < D) := ⟨hD⟩
  let nmap (i : I) := nodeMap24000 (A := A) (D := D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source24000 A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap24000 A D w = g.comp f := rfl
  rw [hw]
  calc _ ≤ Module.finrank Geom (LinearMap.range g) := Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge24000 := Finset.sum_le_sum fun i _ => rank_at_position24000 _ _
    _ = 262144 * rankCharge24000 := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant24000 (ι := I) rankCharge24000).trans
        (congrArg (fun n : ℕ => n * rankCharge24000) hc)

def sourceRank24000 : ℕ := 32334135463354761003672

def BankRow24000 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox24000 ∧ TrueWeightLE24000 bankDegree6977 P T ∧
    JetsBounded24000 P ∧ Contact24000 w P

theorem row4_24000_primary_rank_77 (w : I → K) :
    ∃ e : Fin sourceRank24000 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow24000 w cutoff24000 (e i) := by
  let : Fact (3 < bankDegree6977) := ⟨by decide⟩
  let lift : LinearMap.ker (wordMap24000 agreement6977 bankDegree6977 w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source24000 agreement6977 bankDegree6977).subtype.comp (LinearMap.ker _).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; exact toRow.injective hab
  have hdim := (wordMap24000 agreement6977 bankDegree6977 w).finrank_range_add_finrank_ker
  have hcols := finrank_source24000_6977
  have hr := word_rank24000 agreement6977 bankDegree6977 (by decide) w
  have hrc := rankCharge24000_le
  have hker : sourceRank24000 ≤ Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977 w)) := by
    have hr2 : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977 w)) ≤
        262144 * 12789760834014296335 := hr.trans (Nat.mul_le_mul_left 262144 hrc)
    have hsum : sourceRank24000 + 262144 * 12789760834014296335 = 3385093199535198459445912 := by
      unfold sourceRank24000; rfl
    have htot : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977 w)) = 3385093199535198459445912 :=
      hdim.trans hcols
    have hle : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977 w)) + sourceRank24000 ≤
        Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977 w)) := by
      rw [htot, ← hsum, Nat.add_comm]
      exact Nat.add_le_add_left hr2 sourceRank24000
    exact Nat.le_of_add_le_add_left hle
  refine map_independent_family (V := LinearMap.ker (wordMap24000 agreement6977 bankDegree6977 w))
    (W := Row 4) (n := sourceRank24000) lift hinj (BankRow24000 w cutoff24000) ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds24000 Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel24000 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

/-! ### Symbol-Filtration & Frozen `row4_24000_generic_layers_77` Export -/

private def bankSub24000 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow24000 w T P }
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

private instance bankSub24000_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub24000 w T) := by
  let idx := (Fin 4 → Fin 32161) × Fin (T + 1)
  let phi : bankSub24000 w T →ₗ[Geom] (idx → Geom) :=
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
  let u : Fin 4 → Fin 32161 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder24000 (T : ℕ) : ℕ := (cutoff24000 - T) / layerWidth24000 + 1

private theorem order_of_contact_24000 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff24000)
    (hw : TrueWeightLE24000 bankDegree6977 P T) (hc : Contact24000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder24000 T) := by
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
      (Polynomial.X - Polynomial.C (x i)) ^ 24000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff24000 - T) / layerWidth24000 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff24000 - T) layerWidth24000
  rw [Nat.mul_comm _ layerWidth24000] at hq
  have hjle : T + layerWidth24000 * j ≤ cutoff24000 := by
    calc T + layerWidth24000 * j ≤ T + layerWidth24000 * ((cutoff24000 - T) / layerWidth24000) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth24000 hj') T
      _ ≤ T + (cutoff24000 - T) := Nat.add_le_add_left hq T
      _ = cutoff24000 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth24000 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977 - i.val) * a) + layerWidth24000 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth24000 * k := by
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
                (bankDegree6977 - a.val) * e + layerWidth24000 * r := by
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
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977 - a.val) + layerWidth24000 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth24000 agreement6977 bankDegree6977; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977 - a.val) * m a + layerWidth24000 * p.1) +
                ((∑ i ∈ s, (bankDegree6977 - i.val) * m i) + layerWidth24000 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977 - a.val) * m a + ∑ i ∈ s, (bankDegree6977 - i.val) * m i) +
                layerWidth24000 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977 - i.val) * m i =
          m.sum (fun i a => (bankDegree6977 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 24000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 24000 hcontact j hdegree

private theorem symbol_families_24000 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank24000 ≤ ∑ T ∈ Finset.range (cutoff24000 + 1), r T ∧
      ∀ T ≤ cutoff24000, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow24000 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub24000 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub24000 w T).subtype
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
      BankRow24000 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow24000 w T P := by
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
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 24000) linF := by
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
      Module.finrank Geom (bankSub24000 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub24000 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub24000 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub24000 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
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
        have hmem : BankRow24000 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub24000 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_24000_primary_rank_77 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub24000 w cutoff24000)) :=
      LinearIndependent.of_comp (bankSub24000 w cutoff24000).subtype he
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

private theorem orderAt_C_mul24000 {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add24000 {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum24000 {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add24000 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt24000 {r : ℕ} (x : Geom) (e : Fin r → Row 4)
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

/-- Frozen `m_p = 24000` `Row 4` Generic-Field layer filtration at `69.77`:
    gives `d : ℕ → ℕ` with `layerNeed24000 = 699,449,443,392,357,312 ≤ ∑ r ∈ Icc 1 93283, d r`
    (`L_4 = 365.946722` layers), `∀ r, d r ≤ symCount24000 = 1,911,342,284,634,230`,
    and for each `r ∈ Icc 1 93283`, a `GenericField`-subspace `U r ⊆ restrictSupport GenericField jetColumns24000`
    of dimension `d r` whose nonzero elements clear denominators to `Row 4` polynomials of `OrderAt ≥ r`. -/
theorem row4_24000_generic_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder24000,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns24000) ∧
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
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_24000 w x hx'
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
  let Tof (u r : ℕ) : ℕ := cutoff24000 - ((r - 1) * layerWidth24000 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth24000 + u ≤ cutoff24000 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff24000 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth24000, ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r :=
    hpart_gen cutoff24000 layerWidth24000 maxOrder24000 (by decide) (by decide)
  have hex_u : ∃ u ∈ Finset.range layerWidth24000,
      layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth24000, ∑ r ∈ Finset.Icc 1 maxOrder24000, val u r ≤
        layerWidth24000 * (layerNeed24000 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth24000, (layerNeed24000 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth24000 * (layerNeed24000 - 1) := by simp
    have hgt : layerWidth24000 * (layerNeed24000 - 1) < sourceRank24000 := by decide
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth24000 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder24000 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000)
      (hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder24000 then
      if hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (i : Fin (d r)) :
      BankRow24000 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 := by
    have hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth24000 + u₀ ≤ cutoff24000
    · apply linearIndependent_generic_of_symbolAt24000 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns24000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents24000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  refine ⟨d, U, ?_, ?_, ?_⟩
  · refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder24000
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at hfin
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
    apply orderAt_sum24000
    intro i _
    apply orderAt_C_mul24000
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977 :=
      Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000 (Tof u₀ r) = r := by
      unfold RequiredOrder24000; dsimp only [Tof]
      have hsub : cutoff24000 - (cutoff24000 - ((r - 1) * layerWidth24000 + u₀)) =
          (r - 1) * layerWidth24000 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < layerWidth24000), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

/-! ### `h ≤ 2354` (`D = 133,425`) Export (`row4_24000_generic_layers_77_2354`) -/

abbrev bankDegree6977_2354 : ℕ := 133425
abbrev layerWidth24000_2354 : ℕ := agreement6977 - bankDegree6977_2354 + 3
abbrev maxOrder24000_2354 : ℕ := 93251
abbrev sourceRank24000_2354 : ℕ := 32916435683660004616120
abbrev layerNeed24000_2354 : ℕ := 711860633297145429

def BankRow24000_2354 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox24000 ∧ TrueWeightLE24000 bankDegree6977_2354 P T ∧
    JetsBounded24000 P ∧ Contact24000 w P

private theorem finrank_source24000_6977_2354 :
    Module.finrank Geom (Source24000 agreement6977 bankDegree6977_2354) = 3385675499755503703058360 := by
  rw [exact_finrank24000 179662 133425 (by decide) (by decide) (by decide)]

theorem row4_24000_primary_rank_77_2354 (w : I → K) :
    ∃ e : Fin sourceRank24000_2354 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow24000_2354 w cutoff24000 (e i) := by
  let : Fact (3 < bankDegree6977_2354) := ⟨by decide⟩
  let lift : LinearMap.ker (wordMap24000 agreement6977 bankDegree6977_2354 w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source24000 agreement6977 bankDegree6977_2354).subtype.comp (LinearMap.ker _).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; exact toRow.injective hab
  have hdim := (wordMap24000 agreement6977 bankDegree6977_2354 w).finrank_range_add_finrank_ker
  have hcols := finrank_source24000_6977_2354
  have hr := word_rank24000 agreement6977 bankDegree6977_2354 (by decide) w
  have hrc := rankCharge24000_le
  have hker : sourceRank24000_2354 ≤
      Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977_2354 w)) := by
    have hr2 : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977_2354 w)) ≤
        262144 * 12789760834014296335 := hr.trans (Nat.mul_le_mul_left 262144 hrc)
    have hsum : sourceRank24000_2354 + 262144 * 12789760834014296335 = 3385675499755503703058360 := by
      unfold sourceRank24000_2354; rfl
    have htot : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977_2354 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977_2354 w)) = 3385675499755503703058360 :=
      hdim.trans hcols
    have hle : Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977_2354 w)) +
        sourceRank24000_2354 ≤
        Module.finrank Geom (LinearMap.range (wordMap24000 agreement6977 bankDegree6977_2354 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000 agreement6977 bankDegree6977_2354 w)) := by
      rw [htot, ← hsum, Nat.add_comm]
      exact Nat.add_le_add_left hr2 sourceRank24000_2354
    exact Nat.le_of_add_le_add_left hle
  refine map_independent_family (V := LinearMap.ker (wordMap24000 agreement6977 bankDegree6977_2354 w))
    (W := Row 4) (n := sourceRank24000_2354) lift hinj (BankRow24000_2354 w cutoff24000) ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds24000 Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel24000 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

private def bankSub24000_2354 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow24000_2354 w T P }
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

private instance bankSub24000_2354_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub24000_2354 w T) := by
  let idx := (Fin 4 → Fin 32161) × Fin (T + 1)
  let phi : bankSub24000_2354 w T →ₗ[Geom] (idx → Geom) :=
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
  let u : Fin 4 → Fin 32161 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder24000_2354 (T : ℕ) : ℕ := (cutoff24000 - T) / layerWidth24000_2354 + 1

private theorem order_of_contact_24000_2354 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff24000)
    (hw : TrueWeightLE24000 bankDegree6977_2354 P T) (hc : Contact24000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6977_2354)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder24000_2354 T) := by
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
      (Polynomial.X - Polynomial.C (x i)) ^ 24000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff24000 - T) / layerWidth24000_2354 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff24000 - T) layerWidth24000_2354
  rw [Nat.mul_comm _ layerWidth24000_2354] at hq
  have hjle : T + layerWidth24000_2354 * j ≤ cutoff24000 := by
    calc T + layerWidth24000_2354 * j ≤ T + layerWidth24000_2354 * ((cutoff24000 - T) / layerWidth24000_2354) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth24000_2354 hj') T
      _ ≤ T + (cutoff24000 - T) := Nat.add_le_add_left hq T
      _ = cutoff24000 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth24000_2354 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) + layerWidth24000_2354 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) + layerWidth24000_2354 * k := by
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
                (bankDegree6977_2354 - a.val) * e + layerWidth24000_2354 * r := by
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
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977_2354 - a.val) + layerWidth24000_2354 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth24000_2354 agreement6977 bankDegree6977_2354; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977_2354 - a.val) * m a + layerWidth24000_2354 * p.1) +
                ((∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) + layerWidth24000_2354 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977_2354 - a.val) * m a + ∑ i ∈ s, (bankDegree6977_2354 - i.val) * m i) +
                layerWidth24000_2354 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977_2354 - i.val) * m i =
          m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977_2354 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 24000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx 24000 hcontact j hdegree

private theorem symbol_families_24000_2354 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank24000_2354 ≤ ∑ T ∈ Finset.range (cutoff24000 + 1), r T ∧
      ∀ T ≤ cutoff24000, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow24000_2354 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub24000_2354 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub24000_2354 w T).subtype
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
      BankRow24000_2354 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow24000_2354 w T P := by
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
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 24000) linF := by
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
      Module.finrank Geom (bankSub24000_2354 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub24000_2354 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub24000_2354 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub24000_2354 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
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
        have hmem : BankRow24000_2354 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub24000_2354 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_2354 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_2354 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_24000_primary_rank_77_2354 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub24000_2354 w cutoff24000)) :=
      LinearIndependent.of_comp (bankSub24000_2354 w cutoff24000).subtype he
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

/-- `m_p = 24000` `Row 4` Generic-Field layer filtration at `69.77` with `h ≤ 2354` (`D = 133,425`). -/
theorem row4_24000_generic_layers_77_2354 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6977_2354) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField)),
      layerNeed24000_2354 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_2354, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder24000_2354,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns24000) ∧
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
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_24000_2354 w x hx'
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
  let Tof (u r : ℕ) : ℕ := cutoff24000 - ((r - 1) * layerWidth24000_2354 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth24000_2354 + u ≤ cutoff24000 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff24000 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth24000_2354, ∑ r ∈ Finset.Icc 1 maxOrder24000_2354, val u r :=
    hpart_gen cutoff24000 layerWidth24000_2354 maxOrder24000_2354 (by decide) (by decide)
  have hex_u : ∃ u ∈ Finset.range layerWidth24000_2354,
      layerNeed24000_2354 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_2354, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth24000_2354, ∑ r ∈ Finset.Icc 1 maxOrder24000_2354, val u r ≤
        layerWidth24000_2354 * (layerNeed24000_2354 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth24000_2354, (layerNeed24000_2354 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth24000_2354 * (layerNeed24000_2354 - 1) := by simp
    have hgt : layerWidth24000_2354 * (layerNeed24000_2354 - 1) < sourceRank24000_2354 := by decide
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth24000_2354 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder24000_2354 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_2354)
      (hle : (r - 1) * layerWidth24000_2354 + u₀ ≤ cutoff24000) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder24000_2354 then
      if hle : (r - 1) * layerWidth24000_2354 + u₀ ≤ cutoff24000 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_2354) (i : Fin (d r)) :
      BankRow24000_2354 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth24000_2354 + u₀ ≤ cutoff24000 := by
    have hle : (r - 1) * layerWidth24000_2354 + u₀ ≤ cutoff24000 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_2354) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth24000_2354 + u₀ ≤ cutoff24000
    · apply linearIndependent_generic_of_symbolAt24000 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_2354) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns24000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents24000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  refine ⟨d, U, ?_, ?_, ?_⟩
  · refine hsum_u₀.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder24000_2354
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at hfin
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
    apply orderAt_sum24000
    intro i _
    apply orderAt_C_mul24000
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977_2354 :=
      Polynomial.natDegree_map_le.trans (hdeg γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000_2354 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000_2354 (Tof u₀ r) = r := by
      unfold RequiredOrder24000_2354; dsimp only [Tof]
      have hsub : cutoff24000 - (cutoff24000 - ((r - 1) * layerWidth24000_2354 + u₀)) =
          (r - 1) * layerWidth24000_2354 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000_2354 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < layerWidth24000_2354), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

end

end Koala6978.Jet4.Row4Bank24000

end

-- merged module: Jet4_PrimaryRow4_24000_6976
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 400000
set_option maxRecDepth 25000

/-!
# `m_p = 24000` 4-Pivot Tapered `Row 4` Primary Bank — 69.76 (`h ≤ 2350`) Wrapper

Target: Operation Mog-6976 (`A = 179,672`, `h ≤ 2350`, `D = 131,071 + 2,350 = 133,421`,
`W₄ = A - D + 3 = 46,254`).

Reuses `exact_finrank24000` (from `Jet4_PrimaryRow4_24000_Rank`) and `rankCharge24000_le`
(from `Jet4_PrimaryRow4_24000`) verbatim with zero rebuild of `Jet4_PrimaryRow4_24000`:
- `Module.finrank Geom (Source24000 179672 133421) = 3,386,279,796,958,892,229,161,472`
- `sourceRank24000_6976 = 33,520,732,887,048,530,719,232`
- `layerNeed24000_6976 = 724,709,925,348,046,239` (`379.1628L`, `NEED_EFF_SHIFT1 = 718,975,898,494,143,549`)
- `maxOrder24000_6976 = 93,228`
- Exports `row4_24000_generic_layers_76_2350`.
-/

namespace Koala6978.Jet4.Row4Bank24000_6976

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
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

abbrev agreement6976 : ℕ := 179672
abbrev bankDegree6976_2350 : ℕ := 133421
abbrev cutoff24000_6976 : ℕ := 24000 * agreement6976 - 1
abbrev layerWidth24000_6976 : ℕ := agreement6976 - bankDegree6976_2350 + 3
abbrev maxOrder24000_6976 : ℕ := 93228
abbrev sourceRank24000_6976 : ℕ := 33520732887048530719232
abbrev layerNeed24000_6976 : ℕ := 724709925348046239

def BankRow24000_6976 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox24000 ∧ TrueWeightLE24000 bankDegree6976_2350 P T ∧
    JetsBounded24000 P ∧ Contact24000 w P

private theorem row_bounds24000_6976 {A D : ℕ} (Q : Source24000 A D) :
    InBox (shape (toRow Q.1)) primaryBox24000 ∧
      TrueWeightLE24000 D (toRow Q.1) (24000 * A - 1) ∧ JetsBounded24000 (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 32160 ∧
      m.sum (fun i a => i.val * a) ≤ 13920 ∧ m 3 ≤ 4320 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 24000 * A - 1 ∧
      m ∈ jetExponents24000 := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := Q.2 (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents24000 := by
      change m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
        m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight)
      have hG : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
      have hO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
      have hC : (m.optionElim n).weight jetDegreeWeight = m 0 + m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
      have hI : (m.optionElim n).weight jetDerivativeWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
          smul_eq_mul, Nat.mul_comm]
      have hD : (m.optionElim n).weight differentiated24000 = m 1 + m 2 + m 3 := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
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
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 4320 at ht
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

private def nodeMap24000_6976 {A D : ℕ} (x y : Geom) : Source24000 A D →ₗ[Geom] Local :=
  (localConstraintAt 24000 x y).domRestrict (Source24000 A D)

private def wordMap24000_6976 (A D : ℕ) (w : I → K) : Source24000 A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap24000_6976 (embed (node i)) (embed (w i))

private theorem contact_of_word_kernel24000_6976 {A D : ℕ} (w : I → K) (Q : Source24000 A D)
    (hQ : wordMap24000_6976 A D w Q = 0) : Contact24000 w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 24000 (embed (node i)) (embed (w i)) Q.1 := congrFun hQ i
  exact pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi

private theorem high_monomial_vanishes24000_6976 (e : SourceExponent) (c : Geom) (he : 24000 ≤ e none) :
    localConstraintAt 24000 0 0 (MvPolynomial.monomial e c) = 0 := by
  change MvPolynomial.weightedTruncation (localContactWeight 3) 24000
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

private theorem local_range_finite24000_6976 (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 24000 x y).domRestrict (space24000 cap24000))) := by
  let SourceSpace24000 : Submodule Geom SourcePolynomial :=
    MvPolynomial.restrictSupport Geom sourceExponents24000
  let : Module.Finite Geom SourceSpace24000 :=
    MvPolynomial.restrictSupport_finite sourceExponents24000_finite
  have hsub :
      LinearMap.range ((localConstraintAt 24000 x y).domRestrict (space24000 cap24000)) ≤
        LinearMap.range ((localConstraintAt 24000 0 0).domRestrict SourceSpace24000) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space24000 cap24000 := translate24000 cap24000_antitone x y Q
    change localConstraintAt 24000 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 24000 0 0 R ∈ _
    rw [congrArg (localConstraintAt 24000 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 24000
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133441 e
      change e.weight (differentialWeight 133441) ≤ e none + 133441 * e.weight jetDegreeWeight at hw
      have hOld : SourceEligible24000 e := ⟨hg, hj, ht, by omega⟩
      have hMono : monomial e (R.coeff e) ∈ SourceSpace24000 :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes24000_6976 _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem rank_at_position24000_6976 {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap24000_6976 (A := A) (D := D) x y)) ≤ rankCharge24000 := by
  let := local_range_finite24000_6976 x y
  have hr := local_rank24000 x y
  rw [← rankCharge24000_eq] at hr
  refine (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

private theorem sumConstant24000_6976 {ι : Type*} [Fintype ι] (c : ℕ) :
    (∑ _ : ι, c) = Fintype.card ι * c := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem word_rank24000_6976 (A D : ℕ) (hD : 3 < D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap24000_6976 A D w)) ≤ 262144 * rankCharge24000 := by
  let : Fact (3 < D) := ⟨hD⟩
  let nmap (i : I) := nodeMap24000_6976 (A := A) (D := D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source24000 A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap24000_6976 A D w = g.comp f := rfl
  rw [hw]
  calc _ ≤ Module.finrank Geom (LinearMap.range g) := Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge24000 := Finset.sum_le_sum fun i _ => rank_at_position24000_6976 _ _
    _ = 262144 * rankCharge24000 := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant24000_6976 (ι := I) rankCharge24000).trans
        (congrArg (fun n : ℕ => n * rankCharge24000) hc)

private theorem finrank_source24000_6976_2350 :
    Module.finrank Geom (Source24000 agreement6976 bankDegree6976_2350) = 3386279796958892229161472 := by
  rw [exact_finrank24000 179672 133421 (by decide) (by decide) (by decide)]

theorem row4_24000_primary_rank_76_2350 (w : I → K) :
    ∃ e : Fin sourceRank24000_6976 → Row 4, LinearIndependent Geom e ∧
      ∀ i, BankRow24000_6976 w cutoff24000_6976 (e i) := by
  let : Fact (3 < bankDegree6976_2350) := ⟨by norm_num⟩
  let lift : LinearMap.ker (wordMap24000_6976 agreement6976 bankDegree6976_2350 w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source24000 agreement6976 bankDegree6976_2350).subtype.comp (LinearMap.ker _).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; exact toRow.injective hab
  have hdim := (wordMap24000_6976 agreement6976 bankDegree6976_2350 w).finrank_range_add_finrank_ker
  have hcols := finrank_source24000_6976_2350
  have hr := word_rank24000_6976 agreement6976 bankDegree6976_2350 (by norm_num) w
  have hrc := rankCharge24000_le
  have hker : sourceRank24000_6976 ≤
      Module.finrank Geom (LinearMap.ker (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) := by
    have hr2 : Module.finrank Geom (LinearMap.range (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) ≤
        262144 * 12789760834014296335 := hr.trans (Nat.mul_le_mul_left 262144 hrc)
    have hsum : sourceRank24000_6976 + 262144 * 12789760834014296335 = 3386279796958892229161472 := by
      unfold sourceRank24000_6976; rfl
    have htot : Module.finrank Geom (LinearMap.range (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) =
        3386279796958892229161472 := hdim.trans hcols
    have hle : Module.finrank Geom (LinearMap.range (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) +
        sourceRank24000_6976 ≤
        Module.finrank Geom (LinearMap.range (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap24000_6976 agreement6976 bankDegree6976_2350 w)) := by
      rw [htot, ← hsum, Nat.add_comm]
      exact Nat.add_le_add_left hr2 sourceRank24000_6976
    exact Nat.le_of_add_le_add_left hle
  refine map_independent_family (V := LinearMap.ker (wordMap24000_6976 agreement6976 bankDegree6976_2350 w))
    (W := Row 4) (n := sourceRank24000_6976) lift hinj (BankRow24000_6976 w cutoff24000_6976) ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds24000_6976 Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel24000_6976 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

private def bankSub24000_6976 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := { P | BankRow24000_6976 w T P }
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
      have hP' : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := by
        by_cases hp : m ∈ P.support
        · exact hP.2.1 m hp
        · rw [MvPolynomial.notMem_support_iff.mp hp, Polynomial.natDegree_zero, zero_add]
          rcases Finset.mem_union.mp (hsub hm) with h1 | h2
          · exact (hp h1).elim
          · exact (Nat.le_add_left _ _).trans (hQ.2.1 m h2)
      have hQ' : (Q.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := by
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

private instance bankSub24000_6976_finite (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub24000_6976 w T) := by
  let idx := (Fin 4 → Fin 32161) × Fin (T + 1)
  let phi : bankSub24000_6976 w T →ₗ[Geom] (idx → Geom) :=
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
  let u : Fin 4 → Fin 32161 := fun i => ⟨m i, Nat.lt_succ_of_le <|
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
      (((P - Q).val).degreeOf_le_totalDegree i).trans (P - Q).property.1.1⟩
  apply hnz; ext k; rw [Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · have hval := congrFun hz (u, ⟨k, hk⟩)
    change (((P - Q).val).coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
    have hum : (fun i => (u i).val) = Finsupp.equivFunOnFinite m := rfl
    rw [hum, Finsupp.equivFunOnFinite.symm_apply_apply m] at hval; exact hval
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def RequiredOrder24000_6976 (T : ℕ) : ℕ := (cutoff24000_6976 - T) / layerWidth24000_6976 + 1

private theorem order_of_contact_24000_6976 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ cutoff24000_6976)
    (hw : TrueWeightLE24000 bankDegree6976_2350 P T) (hc : Contact24000 w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6976_2350)
    {H : Finset I} (hH : agreement6976 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (RequiredOrder24000_6976 T) := by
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
  have hU : U.natDegree ≤ agreement6976 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 24000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (cutoff24000_6976 - T) / layerWidth24000_6976 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (cutoff24000_6976 - T) layerWidth24000_6976
  rw [Nat.mul_comm _ layerWidth24000_6976] at hq
  have hjle : T + layerWidth24000_6976 * j ≤ cutoff24000_6976 := by
    calc T + layerWidth24000_6976 * j ≤ T + layerWidth24000_6976 * ((cutoff24000_6976 - T) / layerWidth24000_6976) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth24000_6976 hj') T
      _ ≤ T + (cutoff24000_6976 - T) := Nat.add_le_add_left hq T
      _ = cutoff24000_6976 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + layerWidth24000_6976 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) + layerWidth24000_6976 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ m i).coeff k).natDegree ≤
            (∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) + layerWidth24000_6976 * k := by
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
                (bankDegree6976_2350 - a.val) * e + layerWidth24000_6976 * r := by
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
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6976_2350 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6976 + 3 - a.val :=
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
                  have hwa : agreement6976 + 3 - a.val ≤ (bankDegree6976_2350 - a.val) + layerWidth24000_6976 := by
                    have : a.val < 4 := a.isLt; unfold layerWidth24000_6976 agreement6976 bankDegree6976_2350; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (m a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6976_2350 - a.val) * m a + layerWidth24000_6976 * p.1) +
                ((∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) + layerWidth24000_6976 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6976_2350 - a.val) * m a + ∑ i ∈ s, (bankDegree6976_2350 - i.val) * m i) +
                layerWidth24000_6976 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6976_2350 - i.val) * m i =
          m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm : (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ T := hw m hm
    exact (Nat.add_le_add_left hprod_deg (P.coeff m).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < 24000 * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos (by norm_num) (by norm_num)) (by norm_num))
  exact K1_13_3_1.line_contacts_zero Q A x hx 24000 hcontact j hdegree

private theorem orderAt_C_mul_6976 {n : ℕ} (c : Polynomial Geom) (P : Row n) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add_6976 {n : ℕ} {P Q : Row n} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum_6976 {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add_6976 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linearIndependent_generic_of_symbolAt_6976 {r : ℕ} (x : Geom) (e : Fin r → Row 4)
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

private theorem symbol_families_24000_6976 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, sourceRank24000_6976 ≤ ∑ T ∈ Finset.range (cutoff24000_6976 + 1), r T ∧
      ∀ T ≤ cutoff24000_6976, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow24000_6976 w T (e i)) ∧
        LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
  classical
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext m; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : bankSub24000_6976 w T →ₗ[Geom] K1_13_3.Symbol := symLin.comp (bankSub24000_6976 w T).subtype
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
      BankRow24000_6976 w (T + 1) (MvPolynomial.C linF * P) ↔ BankRow24000_6976 w T P := by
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
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ 24000) linF := by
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
      Module.finrank Geom (bankSub24000_6976 w T) := by
    have h0 : K1_13_3.symbolAt x (MvPolynomial.C linF) = 0 := by
      simp only [K1_13_3.symbolAt, linF, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    let mulR : Row 4 →ₗ[Geom] Row 4 :=
      { toFun := fun P => MvPolynomial.C linF * P
        map_add' := fun P Q => mul_add _ _ _
        map_smul' := fun c P => by
          simp only [RingHom.id_apply]; apply MvPolynomial.ext; intro m
          simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]; ring }
    have hker_mem (P : bankSub24000_6976 w T) :
        (⟨mulR P.val, (hmul_iff T P.val).mpr P.property⟩ : bankSub24000_6976 w (T + 1)) ∈
          LinearMap.ker (bankEval (T + 1)) := by
      rw [LinearMap.mem_ker]
      dsimp only [bankEval, symLin, mulR, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, h0, zero_mul]
    let L : bankSub24000_6976 w T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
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
        have hmem : BankRow24000_6976 w (T + 1) (MvPolynomial.C linF * Q) := by rw [hQ]; exact P.val.property
        refine ⟨⟨Q, (hmul_iff T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub24000_6976 w T) = ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_6976 w 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub24000_6976 w (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := row4_24000_primary_rank_76_2350 w
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bankSub24000_6976 w cutoff24000_6976)) :=
      LinearIndependent.of_comp (bankSub24000_6976 w cutoff24000_6976).subtype he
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

/-- `m_p = 24000` `Row 4` Generic-Field layer filtration at `69.76` (`A = 179,672`, `h ≤ 2350`, `D = 133,421`). -/
theorem row4_24000_generic_layers_76_2350 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350) :
    ∃ (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
      (r₀ : ℕ) (Q_24K : Row 4),
      layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      (366 ≤ r₀ ∧ r₀ ≤ maxOrder24000_6976 ∧ Q_24K ≠ 0 ∧ BankRow24000 w cutoff24000 Q_24K ∧
        MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) Q_24K ∈ U r₀) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder24000_6976,
        Module.finrank GenericField (U r) = d r ∧
        (∀ P ∈ U r, P.support ⊆ jetColumns24000) ∧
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
  obtain ⟨rT, hsumT, heT⟩ := symbol_families_24000_6976 w x hx'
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
  let Tof (u r : ℕ) : ℕ := cutoff24000_6976 - ((r - 1) * layerWidth24000_6976 + u)
  let val (u r : ℕ) : ℕ :=
    if (r - 1) * layerWidth24000_6976 + u ≤ cutoff24000_6976 then rT (Tof u r) else 0
  have hpart : ∑ T ∈ Finset.range (cutoff24000_6976 + 1), rT T ≤
      ∑ u ∈ Finset.range layerWidth24000_6976, ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r :=
    hpart_gen cutoff24000_6976 layerWidth24000_6976 maxOrder24000_6976 (by norm_num) (by norm_num)
  have hex_u : ∃ u ∈ Finset.range layerWidth24000_6976,
      layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range layerWidth24000_6976, ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, val u r ≤
        layerWidth24000_6976 * (layerNeed24000_6976 - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range layerWidth24000_6976, (layerNeed24000_6976 - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = layerWidth24000_6976 * (layerNeed24000_6976 - 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hgt : layerWidth24000_6976 * (layerNeed24000_6976 - 1) < sourceRank24000_6976 := by norm_num
    exact not_lt_of_ge ((hsumT.trans hpart).trans hlt) hgt
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < layerWidth24000_6976 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrder24000_6976 then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976)
      (hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; simp only [hr, hle, ite_true]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrder24000_6976 then
      if hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 then
        Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; simp only [hr, ite_false]); omega)
  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let U (r : ℕ) : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
    Submodule.span GenericField (Set.range (fun i : Fin (d r) => toG (rowGen r i)))
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (i : Fin (d r)) :
      BankRow24000_6976 w (Tof u₀ r) (rowGen r i) ∧ (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 := by
    have hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976 := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; simp only [hr, h, ite_true, ite_false]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; simp only [hr, hle, dite_true]
    exact (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) :
      LinearIndependent GenericField (fun i : Fin (d r) => toG (rowGen r i)) := by
    by_cases hle : (r - 1) * layerWidth24000_6976 + u₀ ≤ cutoff24000_6976
    · apply linearIndependent_generic_of_symbolAt_6976 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r) (by dsimp [Tof]; omega))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r) (by dsimp [Tof]; omega)) j)) ∘
            (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; simp only [hr, hle, dite_true]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; simp only [hr, hle, ite_true, ite_false]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  have hsupp_gen (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000_6976) (P : MvPolynomial (Fin 4) GenericField)
      (hP : P ∈ U r) : P.support ⊆ jetColumns24000 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩ m hm
      have hm' : m ∈ (rowGen r i).support := MvPolynomial.support_map_subset _ _ hm
      exact jetExponents24000_finite.mem_toFinset.mpr ((hrow_props r hr i).1.2.2.1 m hm')
    · intro m hm; simp at hm
    · intro a b _ _ ha hb m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha ·) (hb ·)
    · intro c a _ ha m hm
      exact ha (MvPolynomial.support_smul hm)
  have hd_sum : layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r :=
    hsum_u₀.trans (le_of_eq (Finset.sum_congr rfl fun r hr => by dsimp only [d]; simp only [hr, ite_true]))
  have hd_le : ∀ r, d r ≤ symCount24000 := by
    intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrder24000_6976
    · let W := MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)
      have hleW : U r ≤ W := fun P hP => (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
        fun m hm => hsupp_gen r hr P hP hm
      let : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet
      have hfin : Module.finrank GenericField (U r) ≤ Module.finrank GenericField W := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at hfin
      have hdim : Module.finrank GenericField (U r) = d r := by
        rw [finrank_span_eq_card (hrow_li r hr), Fintype.card_fin]
      exact hdim ▸ hfin
    · dsimp only [d]; simp only [hr, ite_false]; exact Nat.zero_le _
  have hex_r₀ : ∃ r₀ ∈ Finset.Icc 366 maxOrder24000_6976, 0 < d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 maxOrder24000_6976 ⊆ Finset.Icc 1 365 ∪ Finset.Icc 366 maxOrder24000_6976 := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have hle1 : ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d r ≤
        (∑ r ∈ Finset.Icc 1 365, d r) + ∑ r ∈ Finset.Icc 366 maxOrder24000_6976, d r := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 365 ∪ Finset.Icc 366 maxOrder24000_6976, d r := Finset.sum_le_sum_of_subset hsplit
        _ ≤ _ := by have := Finset.sum_union_inter (s₁ := Finset.Icc 1 365) (s₂ := Finset.Icc 366 maxOrder24000_6976) (f := d); omega
    have hhi0 : ∑ r ∈ Finset.Icc 366 maxOrder24000_6976, d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 365, d r ≤ 365 * symCount24000 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 365, symCount24000 := Finset.sum_le_sum fun r _ => hd_le r
        _ = 365 * symCount24000 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hlt : 365 * symCount24000 < layerNeed24000_6976 := by norm_num
    omega
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hex_r₀
  have hr₀_1 : r₀ ∈ Finset.Icc 1 maxOrder24000_6976 :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr₀_mem).1; omega, (Finset.mem_Icc.mp hr₀_mem).2⟩
  let Q_24K : Row 4 := rowGen r₀ ⟨0, hr₀_pos⟩
  have hQ24K_ne : Q_24K ≠ 0 := fun h0 => by
    have hli := hrow_li r₀ hr₀_1
    have hnz := hli.ne_zero ⟨0, hr₀_pos⟩
    exact hnz (by change toG Q_24K = 0; rw [h0, map_zero])
  have hQ24K_bank : BankRow24000 w cutoff24000 Q_24K := by
    have hp := (hrow_props r₀ hr₀_1 ⟨0, hr₀_pos⟩).1
    refine ⟨hp.1, fun m hm => ?_, hp.2.2.1, hp.2.2.2⟩
    have hw0 := hp.2.1 m hm
    have htot : m.sum (fun _ a => a) ≤ 32160 := (MvPolynomial.le_totalDegree hm).trans hp.1.1
    have hdiff : m.sum (fun i a => (Koala6978.Jet4.Descent.bankDegree6977 - i.val) * a) ≤
        m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) + 20 * m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : i.val < 4 := i.isLt
      have h1 : Koala6978.Jet4.Descent.bankDegree6977 - i.val = (bankDegree6976_2350 - i.val) + 20 := by
        change 133441 - i.val = (133421 - i.val) + 20; omega
      rw [h1, add_mul]
    have hTle : Tof u₀ r₀ ≤ cutoff24000_6976 - 365 * layerWidth24000_6976 := by
      dsimp only [Tof]
      have h1 : 365 ≤ r₀ - 1 := by have := (Finset.mem_Icc.mp hr₀_mem).1; omega
      have h2 : 365 * layerWidth24000_6976 ≤ (r₀ - 1) * layerWidth24000_6976 + u₀ :=
        (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
      exact Nat.sub_le_sub_left h2 _
    have hnum : cutoff24000_6976 - 365 * layerWidth24000_6976 + 20 * 32160 ≤ cutoff24000 := by norm_num
    have hmul : 20 * m.sum (fun _ a => a) ≤ 20 * 32160 := Nat.mul_le_mul_left 20 htot
    change (Q_24K.coeff m).natDegree + m.sum (fun i a => (bankDegree6976_2350 - i.val) * a) ≤ Tof u₀ r₀ at hw0
    omega
  refine ⟨d, U, r₀, Q_24K, hd_sum, hd_le,
    ⟨(Finset.mem_Icc.mp hr₀_mem).1, (Finset.mem_Icc.mp hr₀_mem).2, hQ24K_ne, hQ24K_bank,
      Submodule.subset_span ⟨⟨0, hr₀_pos⟩, rfl⟩⟩, ?_⟩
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
    apply orderAt_sum_6976
    intro i _
    apply orderAt_C_mul_6976
    obtain ⟨hbank, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hhits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6976_2350 :=
      Polynomial.natDegree_map_le.trans (hdeg γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := order_of_contact_24000_6976 w (rowGen r i) (by dsimp [Tof]; omega)
      hbank.2.1 hbank.2.2.2 hSdeg hTγ_card hhits'
    have hreq : RequiredOrder24000_6976 (Tof u₀ r) = r := by
      unfold RequiredOrder24000_6976; dsimp only [Tof]
      have hsub : cutoff24000_6976 - (cutoff24000_6976 - ((r - 1) * layerWidth24000_6976 + u₀)) =
          (r - 1) * layerWidth24000_6976 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left layerWidth24000_6976 (r - 1)),
        Nat.mul_div_cancel _ (by norm_num : 0 < layerWidth24000_6976), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

end

end Koala6978.Jet4.Row4Bank24000_6976

end
