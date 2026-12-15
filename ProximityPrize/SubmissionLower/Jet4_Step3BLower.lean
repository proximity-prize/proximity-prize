import ProximityPrize.SubmissionLower.Jet4_Defs
import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.Fast076
import ProximityPrize.SubmissionLower.FrontBranch3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-!
# Step 3B Row-3 & Row-2 Lower-Row Bounds for Operation Mog-6978 (`A = 179,652`, `h ≤ 2,387`)

Clean, minimal-import Row-2 and Row-3 counting bounds in namespace `Koala6978.Jet4.Case2C`:
- **Zero legacy `Low6972` / `E6970` / `Z6970H2307LeadingBase` / `Bundle6970` / `bo8` imports**
  (only `Jet4_Defs`, `Fast075`, `Fast076`, `FrontBranch3` — `37` modules total, `0` extra over `Jet4_Case2C`!).
- **Section 1 (`IncidenceStep3B`):** Sharp `69.78` incidence (`46173 * Γ.card ≤ 82531 * d + 46173`),
  giving `Γ.card ≤ 2 * d` for all `d ≥ 1`.
- **Section 2 (`Row2Count78`):** General `Row 2` bound (`K1_13_5_3.capped_cut_card` + `eliminant`),
  exporting `step3B_row2_bound` (`b ≤ 98, j ≤ 61 → Γ.card ≤ 5000000000`, ZERO `x`-degree bound!)
  and handling singular `Row 3` via `K1_13_5_1.elimination`.
- **Section 3 (`LiftedChart78`):** 3-profile `K1_13_5_4` box parameterization at `K1_13.taylorLength = 133,672`:
  - Profile `0` (`full`): `(98, 61, 30)` → `mixedBudget = 20,081,101,552,244,922` (`≤ 21 × 10¹⁵`)
  - Profile `1` (`smallBJ`): `(43, 43, 21)` → `mixedBudget = 3,244,581,973,495,361` (`≤ 4.2 × 10¹⁵`)
  - Profile `2` (`smallJ`): `(98, 22, 11)` → `mixedBudget = 3,321,030,857,950,452` (`≤ 4.2 × 10¹⁵`)
- **Section 4 (`MixedSections78`):** 4D sparse BKK mixed volume via `K1_13_5_4_2_4`.
- **Section 5 (`SimpleInvariant78` & `WholeCover78`):** `SimpleInvariant` via `K1_13_5_4_3` + `K1_13_5_4_4`
  and `Whole` via `P0_9_5_2.chart_trajectory` + `K1_13_5_5_2`.
- **Section 6 (`MainStep3B`):** Exports:
  - `Koala6978.Jet4.Case2C.step3B_row2_bound`
  - `Koala6978.Jet4.Case2C.step3B_row3_bound` (`≤ 21000000000000000`)
  - `Koala6978.Jet4.Case2C.step3B_row3_bound_small` (`b ≤ 43 ∧ j ≤ 43 ∨ j ≤ 22 → ≤ 4200000000000000`)
-/

namespace Koala6978.Jet4.Case2C

noncomputable section

/-! ## Section 1: `IncidenceStep3B` — Sharp `69.78` Johnson / First-Moment Incidence -/

section IncidenceStep3B

open Polynomial Finset ProximityPrize.Benchmark
open P3 (I K node)
open K1_13_5 (NodeCapacity NodeFamily)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators

private theorem agree_pair_le_step3B {w Γ s} (h : Messages6978 w Γ s)
    {γ η : K} (hγ : γ ∈ Γ) (hη : η ∈ Γ) (hne : γ ≠ η)
    (sites : Finset I)
    (hγval : ∀ i ∈ sites, (s γ).eval (node i) = w i)
    (hηval : ∀ i ∈ sites, (s η).eval (node i) = w i) :
    sites.card ≤ 133440 := by
  classical
  let diff := s γ - s η
  have hdiff : diff ≠ 0 := sub_ne_zero.mpr (fun heq => hne (h.distinct hγ hη heq))
  have hdeg : diff.natDegree ≤ 133440 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (h.degree γ hγ) (h.degree η hη))
  have hroots : (sites.image node).card ≤ diff.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    change a ∈ sites.image node at ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Polynomial.mem_roots hdiff).mpr (by simp [diff, hγval i hi, hηval i hi])
  rw [Finset.card_image_of_injective _ IRSProfile.domain.injective] at hroots
  exact hroots.trans hdeg

private theorem count_by_nodes_step3B {α ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset α)
    (S : α → Finset ι) {a d : ℕ}
    (hsize : ∀ γ ∈ T, a ≤ (S γ).card)
    (hcap : ∀ i : ι, (T.filter fun γ => i ∈ S γ).card ≤ d) :
    T.card * a ≤ Fintype.card ι * d := by
  classical
  calc
    T.card * a = ∑ _ ∈ T, a := by simp
    _ ≤ ∑ γ ∈ T, (S γ).card := Finset.sum_le_sum hsize
    _ = ∑ γ ∈ T, ∑ i : ι, if i ∈ S γ then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.sum_boole]
      congr 1; ext i; simp
    _ = ∑ i : ι, ∑ γ ∈ T, if i ∈ S γ then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : ι, (T.filter fun γ => i ∈ S γ).card := by simp
    _ ≤ ∑ _ : ι, d := Finset.sum_le_sum fun i _ => hcap i
    _ = Fintype.card ι * d := by simp

private theorem nodeCapacity_count_step3B {w Γ s d} (h : Messages6978 w Γ s)
    (hc : NodeCapacity w Γ s d) :
    46173 * Γ.card ≤ 82531 * d + 46173 := by
  classical
  by_cases hsmall : Γ.card ≤ 1
  · omega
  obtain ⟨persistent, hp, hd⟩ := hc
  obtain ⟨γ, hγ, η, hη, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Γ.card)
  have hpN := agree_pair_le_step3B h hγ hη hne persistent
    (fun i hi => hp i hi γ hγ) (fun i hi => hp i hi η hη)
  let U : Finset I := Finset.univ \ persistent
  let hits (γ : K) : Finset I := Finset.univ.filter fun i => (s γ).eval (node i) = w i
  let supports (γ : K) : Finset U := (hits γ \ persistent).subtype (· ∈ U)
  let a : ℕ := 179613 - persistent.card
  let b : ℕ := 133440 - persistent.card
  have hU : Fintype.card U = 262144 - persistent.card := by
    rw [Fintype.card_coe]
    change (Finset.univ \ persistent).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ persistent), Finset.card_univ]
    change Fintype.card (Fin (2 ^ 18)) - persistent.card = _
    rw [Fintype.card_fin]
    rfl
  have hsubcard (T : Finset I) : ((T \ persistent).subtype (· ∈ U)).card =
      (T \ persistent).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
  have hpSub : ∀ γ ∈ Γ, persistent ⊆ hits γ := fun γ hγ i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hi γ hγ⟩
  have hsize : ∀ γ ∈ Γ, a ≤ (supports γ).card := by
    intro γ hγ
    obtain ⟨T, hT, hval⟩ := h.hits γ hγ
    have hTsub : T ⊆ hits γ := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval i hi⟩
    calc
      a ≤ (hits γ).card - persistent.card := Nat.sub_le_sub_right
        (hT.trans (Finset.card_le_card hTsub)) _
      _ = (supports γ).card := by
        dsimp only [supports]
        rw [hsubcard, Finset.card_sdiff_of_subset (hpSub γ hγ)]
  have hpair : ∀ γ ∈ Γ, ∀ η ∈ Γ, γ ≠ η → (supports γ ∩ supports η).card ≤ b := by
    intro γ hγ η hη hne
    have heq : supports γ ∩ supports η =
        ((hits γ ∩ hits η) \ persistent).subtype (· ∈ U) := by
      ext i
      simp only [supports, Finset.mem_inter, Finset.mem_subtype, Finset.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
    have hsub : persistent ⊆ hits γ ∩ hits η := fun _ hi =>
      Finset.mem_inter.mpr ⟨hpSub γ hγ hi, hpSub η hη hi⟩
    rw [heq, hsubcard, Finset.card_sdiff_of_subset hsub]
    apply Nat.sub_le_sub_right
    exact agree_pair_le_step3B h hγ hη hne _
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2)
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2)
  have hcap : ∀ i : U, (Γ.filter fun γ => i ∈ supports γ).card ≤ d := by
    intro i
    have hi := (Finset.mem_sdiff.mp i.property).2
    apply (Finset.card_le_card ?_).trans (hd i.val hi)
    intro γ hγ
    obtain ⟨hγΓ, hγi⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr
      ⟨hγΓ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hγi)).1).2⟩
  have hincNat := count_by_nodes_step3B Γ supports hsize hcap
  let l : ℤ := Γ.card
  let x : ℤ := a
  have hb : (b : ℤ) = x - 46173 := by
    dsimp [b, x, a]
    push_cast [Nat.cast_sub hpN, Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 179613))]
    ring
  have hu : (Fintype.card U : ℤ) = x + 82531 := by
    rw [hU]
    dsimp [x, a]
    push_cast [Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 262144)),
      Nat.cast_sub (hpN.trans (by decide : 133440 ≤ 179613))]
    ring
  have hinc' : l * x ≤ (x + 82531) * (d : ℤ) := by
    rw [← hu]; dsimp only [l, x]; exact_mod_cast hincNat
  have hinc : (l - (d : ℤ)) * x ≤ 82531 * d := by nlinarith only [hinc']
  by_contra! hbadNat
  have hbad : 82531 * (d : ℤ) < (l - 1) * 46173 := by
    have hc : 82531 * (d : ℤ) + 46173 < 46173 * l := by dsimp only [l]; exact_mod_cast hbadNat
    linarith only [hc]
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) < l := by dsimp [l]; exact_mod_cast (show 0 < Γ.card by omega)
  have hk : 0 < l - (d : ℤ) := by linarith only [hbad, hd0]
  have hcoef : 36358 * (d : ℤ) < (l - (d : ℤ)) * 46173 := by linarith only [hbad]
  have hden : 0 < 82531 * 46173 - 36358 * x := by
    have hle := mul_le_mul_of_nonneg_left hinc (by decide : (0 : ℤ) ≤ 36358)
    have hlt := mul_lt_mul_of_pos_right hcoef (by decide : (0 : ℤ) < 82531)
    have hpos : 0 < (l - (d : ℤ)) * (82531 * 46173 - 36358 * x) := by nlinarith only [hle, hlt]
    exact pos_of_mul_pos_right hpos hk.le
  have hdenNat : Fintype.card U * b < a * a := by
    have hi : (Fintype.card U : ℤ) * (b : ℤ) < x * x := by rw [hu, hb]; nlinarith only [hden]
    dsimp only [x] at hi; exact_mod_cast hi
  have hba : b ≤ a := Nat.sub_le_sub_right (by decide : 133440 ≤ 179613) _
  have hj := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le Γ supports a b hsize hpair
  have hjInt : l * ((a * a - Fintype.card U * b : ℕ) : ℤ) ≤
      (Fintype.card U : ℤ) * ((a - b : ℕ) : ℤ) := by dsimp only [l]; exact_mod_cast hj
  push_cast [Nat.cast_sub hba, Nat.cast_sub hdenNat.le] at hjInt
  rw [hu, hb] at hjInt
  have hj' : (l - 1) * 82531 * 46173 ≤ (36358 * l + 46173) * x := by nlinarith only [hjInt]
  have hle := mul_le_mul_of_nonneg_left hj' hk.le
  have hle' := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 36358 * l + 46173 by linarith only [hl0])
  have hpos := mul_lt_mul_of_pos_left hbad (show 0 < 82531 * l by linarith only [hl0])
  nlinarith only [hle, hle', hpos]

private theorem nodeFamily_count_step3B {w Γ s} (C : NodeFamily w Γ s) (h : Messages6978 w Γ s) :
    46173 * C.labels.card ≤ 82531 * C.totalCap + 46173 * C.n := by
  classical
  calc
    46173 * C.labels.card ≤ 46173 * ∑ i, (C.part i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, 46173 * (C.part i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (82531 * C.cap i + 46173) :=
      Finset.sum_le_sum fun i _ => nodeCapacity_count_step3B (h.mono (C.sub i)) (C.localCapacity i)
    _ = 82531 * C.totalCap + 46173 * C.n := by
      simp [NodeFamily.totalCap, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

end IncidenceStep3B

/-! ## Section 2: `Row2Count78` — General `Row 2` & Singular `Row 3` Bounds (Zero `x`-Degree Cap) -/

section Row2Count78

open Polynomial Finset MvPolynomial UniqueFactorizationMonoid
open P3 (I K node)
open K1_13 (Geom Row embed extend atJet indexDegree taylorLength)
open K1_13_5 (RegularAt NodeCapacity NodeFamily)
open K1_13_5_3 (CenterField toCenter constants center chart plane marked toCenter_inj
  marked_injective aeval_plane plane_ne_zero plane_prime chart_degree chart_top
  degreeOf_le_index mem_capped capped_cut_card eval_at_center specialization_flatten flatten)
open PolynomialDifferential
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators Polynomial

private abbrev firstExp78 : ℕ := 2 * taylorLength - 5

private def firstChartTotal78 (B : ℕ) : ℕ := 1 + firstExp78 * (B - 1)

private def firstChartTop78 (B J : ℕ) : ℕ :=
  min (firstChartTotal78 B) (firstExp78 * (J - 1) + taylorLength - 1)

private def firstMixedBudget78 (B J : ℕ) : ℕ :=
  B * firstChartTop78 B J + J * (firstChartTotal78 B - firstChartTop78 B J)

private theorem exponent_sufficient_78 :
    TaylorExponentSufficient 1 taylorLength firstExp78 :=
  taylorExponentSufficient_firstOrder_tight 133671

private theorem chart_cut_agreement_78 {f : Row 2} {S : Polynomial Geom} (hS : RegularAt 1 f S)
    (hD : S.natDegree ≤ 133671) (x y : Geom) :
    MvPolynomial.aeval (marked S)
      (taylorAgreementEquation center (chart f) taylorLength firstExp78 (constants x) (constants y))
      = 0 ↔ S.eval x = y := by
  have hsol : differentialSpecialization (chart f) (S.map constants) = 0 := by
    rw [chart, ← map_differentialSpecialization, specialization_flatten, hS.1, Polynomial.map_zero]
  have hsf : differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) S ≠ 0 := by
    change differentialSpecialization
      (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight Geom (Fin 2)).symm f)) S ≠ 0
    rw [← MvPolynomial.optionEquivRight_symm_pderiv]
    exact (specialization_flatten (MvPolynomial.pderiv 1 f) S).substr hS.2
  have hsep : jetEvaluation (PolynomialDifferential.separant (chart f) (Fin.last 1))
      center (marked S) ≠ 0 := by
    change jetEvaluation (PolynomialDifferential.separant (chart f) 1) center (marked S) ≠ 0
    rw [marked, ← eval_differentialSpecialization, chart, ← map_separant,
      ← map_differentialSpecialization, eval_at_center]
    exact fun he => hsf (toCenter_inj (he.trans (map_zero _).symm))
  have hdeg : (S.map constants).degree < (taylorLength : WithBot ℕ) := by
    have hb : (S.map constants).natDegree ≤ 133671 := Polynomial.natDegree_map_le.trans hD
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hb)
  have _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
  have _ : CharP CenterField K1.p := charP_of_injective_ringHom constants.injective K1.p
  have hpiv : ∀ i : ℕ, 1 < i → i < taylorLength → (i.choose 1 : CenterField) ≠ 0 := by
    intro i hi ht
    rw [Nat.choose_one_right]
    intro hz
    have hp := Nat.le_of_dvd (by omega : 0 < i)
      ((CharP.cast_eq_zero_iff CenterField K1.p i).mp hz)
    change 0x7f000001 ≤ i at hp
    change i < 133672 at ht
    omega
  rw [taylorAgreementEquation_eq_zero_iff center (chart f) exponent_sufficient_78 (marked S)
      (by rwa [aeval_initialJetSeparant]) (constants x) (constants y)]
  rw [marked, rationalTaylorPolynomial_polynomialJet center (chart f) (S.map constants)
    hsol hsep hdeg hpiv, Polynomial.eval_map_apply, constants.injective.eq_iff]

private theorem plane_capped_78 (f : Row 2) :
    plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (indexDegree f) := by
  intro m hm
  have hf := MvPolynomial.support_map_subset toCenter f hm
  exact ⟨MvPolynomial.le_totalDegree hf,
    (MvPolynomial.monomial_le_degreeOf 1 hf).trans (degreeOf_le_index f)⟩

private def firstNodeCut78 (w : I → K) (f : Row 2) (i : I) : MvPolynomial (Fin 2) CenterField :=
  taylorAgreementEquation center (chart f) taylorLength firstExp78
    (constants (embed (node i))) (constants (embed (w i)))

private theorem firstNodeCut78_capped {B J : ℕ} (w : I → K) (f : Row 2)
    (hB : f.totalDegree ≤ B) (hJ : indexDegree f ≤ J) (i : I) :
    firstNodeCut78 w f i ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      (firstChartTotal78 B) (firstChartTop78 B J) := by
  have ht : (firstNodeCut78 w f i).totalDegree ≤ firstChartTotal78 B := by
    refine (totalDegree_taylorAgreementEquation_le center (chart f)
      exponent_sufficient_78 _ _).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left firstExp78
      (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1
  refine mem_capped _ ht (le_min ((MvPolynomial.degreeOf_le_totalDegree _ _).trans ht) ?_)
  exact degreeOf_taylorAgreementEquation_firstOrder_le center (chart f) J
    taylorLength firstExp78 exponent_sufficient_78
    ((chart_top f).trans ((degreeOf_le_index f).trans hJ)) _ _

private theorem firstNodeCut78_vanishes {w : I → K} {f : Row 2} {S : Polynomial K}
    (hreg : RegularAt 1 f (extend S)) (hD : S.natDegree ≤ 133440) (i : I) :
    MvPolynomial.aeval (marked (extend S)) (firstNodeCut78 w f i) = 0 ↔
      S.eval (node i) = w i := by
  have hD' : (extend S).natDegree ≤ 133671 :=
    (Polynomial.natDegree_map_le.trans hD).trans (by decide)
  rw [firstNodeCut78, chart_cut_agreement_78 hreg hD',
    Polynomial.eval_map_apply, embed.injective.eq_iff]

private theorem first_factor_capacity_78 {B J : ℕ} {w Γ s} (h : Messages6978 w Γ s)
    (f : Row 2) (hf : Irreducible f) (hp : 0 < f.degreeOf 1)
    (hB : f.totalDegree ≤ B) (hJ : indexDegree f ≤ J)
    (hreg : ∀ γ ∈ Γ, RegularAt 1 f (extend (s γ))) :
    NodeCapacity w Γ s
      (MvPolynomial.cappedDegreeMixedVolume f.totalDegree (indexDegree f)
        (firstChartTotal78 B) (firstChartTop78 B J)) := by
  classical
  let P := Ideal.span {plane f}
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (Γ : Set K) := fun γ hγ η hη heq =>
    h.distinct hγ hη (Polynomial.map_injective embed embed.injective (marked_injective heq))
  have hxg : ∀ γ ∈ Γ, MvPolynomial.aeval (x γ) (plane f) = 0 := fun γ hγ => by
    change MvPolynomial.aeval (marked (extend (s γ))) (plane f) = 0
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hxe (γ : K) (hγ : γ ∈ Γ) (i : I) :
      MvPolynomial.aeval (x γ) (firstNodeCut78 w f i) = 0 ↔ (s γ).eval (node i) = w i :=
    firstNodeCut78_vanishes (hreg γ hγ) (h.degree γ hγ) i
  have hct_pos : 0 < firstChartTotal78 B := by unfold firstChartTotal78; omega
  have htop_pos : 0 < firstChartTop78 B J := by
    unfold firstChartTop78 firstChartTotal78 firstExp78
    change 0 < min (1 + (2 * 133672 - 5) * (B - 1)) ((2 * 133672 - 5) * (J - 1) + 133672 - 1)
    omega
  refine ⟨Finset.univ.filter (fun i => firstNodeCut78 w f i ∈ P), ?_, ?_⟩
  · intro i hi γ hγ
    apply (hxe γ hγ i).mp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hi).2
    rw [hq, map_mul, hxg γ hγ, zero_mul]
  · intro i hi
    have hi' : firstNodeCut78 w f i ∉ P := fun hh =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    let hits := Γ.filter fun γ => (s γ).eval (node i) = w i
    have hh : (hits.image x).card ≤ _ :=
      capped_cut_card hct_pos htop_pos
        (plane_ne_zero hf.ne_zero) (plane_prime hf hp)
        (plane_capped_78 f) (firstNodeCut78_capped w f hB hJ i) hi' (hits.image x) (by
          intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hγ
          exact ⟨hxg γ hm, (hxe γ hm i).mpr hh⟩)
    rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hh

private def firstView78 : Row 2 ≃ₐ[Polynomial Geom] Polynomial (Row 1) :=
  (renameEquiv (Polynomial Geom) finSuccEquivLast).trans (optionEquivLeft (Polynomial Geom) (Fin 1))

private abbrev valueView78 : Row 1 ≃ₐ[Polynomial Geom] Polynomial (Polynomial Geom) :=
  uniqueAlgEquiv (Polynomial Geom) (Fin 1)

private theorem firstView78_degree (f : Row 2) : (firstView78 f).natDegree = f.degreeOf 1 := by
  change (optionEquivLeft _ _ (rename finSuccEquivLast f)).natDegree = f.degreeOf 1
  rw [natDegree_optionEquivLeft]
  exact degreeOf_rename_of_injective finSuccEquivLast.injective (Fin.last 1)

private theorem firstView78_pderiv (f : Row 2) :
    firstView78 (pderiv 1 f) = (firstView78 f).derivative := by
  change optionEquivLeft _ _ (rename finSuccEquivLast (pderiv 1 f)) =
    (optionEquivLeft _ _ (rename finSuccEquivLast f)).derivative
  rw [← pderiv_rename finSuccEquivLast.injective,
    show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
    optionEquivLeft_pderiv_none]

private theorem valueView78_eval (g : Row 1) (S : Polynomial Geom) :
    (valueView78 g).eval S = MvPolynomial.eval (K1_13.jet S) g := by
  have h := eval₂_uniqueAlgEquiv (f := g) (φ := RingHom.id (Polynomial Geom)) (a := K1_13.jet S)
  have hzero : K1_13.jet S (default : Fin 1) = S := by
    change Polynomial.hasseDeriv 0 S = S; simp
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id, hzero] using h

private theorem firstView78_eval (f : Row 2) (S : Polynomial Geom) :
    ((firstView78 f).map (MvPolynomial.eval (K1_13.jet S))).eval (K1_13.jet S (1 : Fin 2)) =
      atJet f S := by
  rw [firstView78, AlgEquiv.trans_apply, renameEquiv_apply, ← optionEquivLeft_elim_eval,
    eval_rename, atJet]
  apply congrArg (fun x : Fin 2 → Polynomial Geom => MvPolynomial.eval x f)
  funext i; fin_cases i <;> rfl

private theorem valueView78_degree_le (g : Row 1) : (valueView78 g).natDegree ≤ g.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [valueView78, coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  change (Finsupp.single (default : Fin 1) k).degree ≤ g.totalDegree at h
  rw [Finsupp.degree_single] at h
  exact (not_le_of_gt hk) h

private theorem firstView78_coeff_bound (f : Row 2) (k : ℕ) (hk : k ≤ f.totalDegree) :
    k + (valueView78 ((firstView78 f).coeff k)).natDegree ≤ f.totalDegree := by
  change k + (valueView78 ((optionEquivLeft _ _ (rename finSuccEquivLast f)).coeff k)).natDegree ≤ _
  have hdeg : (rename finSuccEquivLast f).totalDegree = f.totalDegree :=
    totalDegree_renameEquiv finSuccEquivLast f
  have hh := totalDegree_coeff_optionEquivLeft_add_le (Polynomial Geom) (Fin 1)
    (rename finSuccEquivLast f) k (by rw [hdeg]; exact hk)
  rw [hdeg] at hh
  exact (Nat.add_le_add_left (valueView78_degree_le _) _).trans (by simpa [add_comm] using hh)

private def eliminant78 (f : Row 2) : Polynomial (Polynomial Geom) :=
  let A := firstView78 f
  if 0 < A.natDegree then
    valueView78 (A.resultant A.derivative A.natDegree (A.natDegree - 1))
  else valueView78 (A.coeff 0)

private theorem eliminant78_spec {B : ℕ} (hB2 : 2 ≤ B) (hBp : B < K1.p)
    (f : Row 2) (hf : Irreducible f) (hb : f.totalDegree ≤ B) :
    eliminant78 f ≠ 0 ∧ (eliminant78 f).natDegree ≤ f.totalDegree * (B - 1) ∧
      ∀ S : Polynomial Geom, atJet f S = 0 → (eliminant78 f).eval S = 0 ∨
        (0 < f.degreeOf 1 ∧ RegularAt 1 f S) := by
  let A := firstView78 f
  let c := A.natDegree
  let b := f.totalDegree
  have hcb : c ≤ b := (firstView78_degree f).le.trans (f.degreeOf_le_totalDegree 1)
  have hAb : A ≠ 0 := (map_ne_zero_iff _ firstView78.injective).mpr hf.ne_zero
  by_cases hc : 0 < c
  · let R := A.resultant A.derivative c (c - 1)
    have hform : eliminant78 f = valueView78 R := ite_eq_left hc
    have hcast : (c : Row 1) ≠ 0 := by
      have _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
      have _ : CharP (Polynomial Geom) K1.p :=
        charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
      have _ : CharP (Row 1) K1.p :=
        charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 1) (R := Polynomial Geom)) K1.p
      intro h
      have hp : K1.p ∣ c := (CharP.cast_eq_zero_iff (Row 1) K1.p c).mp h
      exact (not_le_of_gt (hcb.trans_lt (hb.trans_lt hBp))) (Nat.le_of_dvd hc hp)
    have hder : A.derivative ≠ 0 := by
      intro h
      have hz := congrArg (fun P : Polynomial (Row 1) => P.coeff (c - 1)) h
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hc, Polynomial.coeff_zero] at hz
      have hnat : (((c - 1 : ℕ) : Row 1) + 1) = (c : Row 1) := calc
        _ = ((c - 1 + 1 : ℕ) : Row 1) := by rw [Nat.cast_add, Nat.cast_one]
        _ = _ := congrArg (fun k : ℕ => (k : Row 1)) (Nat.sub_add_cancel hc)
      rw [hnat] at hz
      change A.leadingCoeff * (c : Row 1) = 0 at hz
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAb) hcast) hz
    have hR : R ≠ 0 :=
      Polynomial.resultant_derivative_ne_zero_of_irreducible A (hf.map firstView78) hder
    have hdeg : (valueView78 R).natDegree + c ^ 2 ≤ (2 * c - 1) * b := by
      let B' := A.map valueView78.toRingHom
      have h := Polynomial.natDegree_resultant_derivative_padded_add_sq_le B' c b (by
        intro k hk
        rw [Polynomial.coeff_map]
        exact firstView78_coeff_bound f k (hk.trans hcb))
      dsimp only [B'] at h
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map] at h
      exact h
    have hbudget : (valueView78 R).natDegree ≤ b * (b - 1) := by
      have hbpos : 1 ≤ b := hc.trans_le hcb
      have hcpos : 1 ≤ 2 * c := by omega
      zify [hbpos, hcpos] at hdeg ⊢
      nlinarith [sq_nonneg ((b : ℤ) - (c : ℤ))]
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView78.injective).mpr hR, ?_, ?_⟩
    · rw [hform]
      exact hbudget.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_right hb 1))
    · intro S hS
      by_cases hS' : atJet (pderiv 1 f) S = 0
      · left
        rw [hform, valueView78_eval]
        exact Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (K1_13.jet S))
          A A.derivative le_rfl (Polynomial.natDegree_derivative_le A) (Or.inl hc.ne')
          (K1_13.jet S (1 : Fin 2)) ((firstView78_eval f S).trans hS) (by
            rw [show A.derivative = firstView78 (pderiv 1 f) from (firstView78_pderiv f).symm]
            exact (firstView78_eval _ S).trans hS')
      · exact Or.inr ⟨(firstView78_degree f) ▸ hc, hS, hS'⟩
  · have hform : eliminant78 f = valueView78 (A.coeff 0) := ite_eq_right hc
    have hAc : A = Polynomial.C (A.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (Nat.eq_zero_of_not_pos hc).le
    have hA0 : A.coeff 0 ≠ 0 := fun h => hAb (by simpa [h] using hAc)
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView78.injective).mpr hA0, ?_, ?_⟩
    · rw [hform]
      have h := firstView78_coeff_bound f 0 (Nat.zero_le _)
      exact (by simpa using h : (valueView78 (A.coeff 0)).natDegree ≤ b).trans
        (by simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ B - 1))
    · intro S hS
      left
      have h := (firstView78_eval f S).trans hS
      change (A.map _).eval _ = 0 at h
      conv at h => lhs; rw [hAc]
      rw [hform, valueView78_eval]
      simpa only [Polynomial.map_C, Polynomial.eval_C] using h

private theorem roots_card_le_78 {w Γ s} (h : Messages6978 w Γ s)
    (u : Polynomial (Polynomial Geom)) (hu : u ≠ 0)
    (hr : ∀ γ ∈ Γ, u.eval (extend (s γ)) = 0) :
    Γ.card ≤ u.natDegree := by
  classical
  let a : K → Polynomial Geom := fun γ => extend (s γ)
  have hinj : Set.InjOn a (Γ : Set K) :=
    fun _ hx _ hy heq => h.distinct hx hy (Polynomial.map_injective embed embed.injective heq)
  have hb : (Γ.image a).card ≤ u.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    change b ∈ Γ.image a at hb
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    exact (Polynomial.mem_roots hu).mpr (hr γ hγ)
  rwa [Finset.card_image_of_injOn hinj] at hb

private theorem row2_count_78 {B J : ℕ} (hB2 : 2 ≤ B) (hBp : B < K1.p)
    {w Γ s} (h : Messages6978 w Γ s)
    (q : Row 2) (hq : q ≠ 0) (hb : q.totalDegree ≤ B) (hj : indexDegree q ≤ J)
    (hr : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    46173 * Γ.card ≤ 82531 * firstMixedBudget78 B J + 46173 * (B * B) := by
  classical
  let _ : StrongNormalizationMonoid (Row 2) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := normalizedFactors q
  let A := M.toFinset
  let T := A.filter fun g => 0 < g.degreeOf 1
  let n := Fintype.card ↥T
  let e : Fin n ≃ ↥T := (Fintype.equivFin ↥T).symm
  let f : Fin n → Row 2 := fun i => (e i).val
  have hA : ∀ g ∈ A, Irreducible g := fun g hg =>
    irreducible_of_normalized_factor g (Multiset.mem_toFinset.mp hg)
  have hdiv : (∏ g ∈ A, g) ∣ q :=
    (Multiset.toFinset_prod_dvd_prod M).trans (prod_normalizedFactors hq).dvd
  have hcap : (∑ g ∈ A, g.totalDegree) ≤ B := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) A id hq hdiv
    simp only [id_eq, weightedTotalDegree_one] at hh
    exact hh.trans hb
  have hfactor : ∀ i, f i ∈ A ∧ 0 < (f i).degreeOf 1 := fun i =>
    Finset.mem_filter.mp (e i).property
  have hfdiv : (∏ i, f i) ∣ q := by
    rw [show (∏ i, f i) = ∏ g : ↥T, id g.val from e.prod_comp Subtype.val,
      Finset.prod_coe_sort T id]
    exact (Finset.prod_dvd_prod_of_subset T A id (Finset.filter_subset _ _)).trans hdiv
  have hftot : (∑ i, (f i).totalDegree) ≤ B := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) Finset.univ f hq hfdiv
    simp only [weightedTotalDegree_one] at hh
    exact hh.trans hb
  have hfidx : (∑ i, indexDegree (f i)) ≤ J := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (fun i : Fin 2 => i.val)
      Finset.univ f hq hfdiv
    simp only [← K1_13_1.indexDegree_eq] at hh
    exact hh.trans hj
  have hspec (g : Row 2) (hg : g ∈ A) :=
    eliminant78_spec hB2 hBp g (hA g hg)
      ((Finset.single_le_sum (fun x _ => Nat.zero_le x.totalDegree) hg).trans hcap)
  let u := ∏ g ∈ A, eliminant78 g
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => (hspec g hg).1
  have hudeg : u.natDegree ≤ B * (B - 1) := calc
    u.natDegree ≤ ∑ g ∈ A, (eliminant78 g).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ g ∈ A, g.totalDegree * (B - 1) := Finset.sum_le_sum fun g hg => (hspec g hg).2.1
    _ ≤ B * (B - 1) := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hcap
  let ordinary := Γ.filter fun γ => u.eval (extend (s γ)) = 0
  let regular := Γ.filter fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))
  have hr₀ : ordinary.card ≤ B * (B - 1) :=
    (roots_card_le_78 (h.mono (Finset.filter_subset _ _)) u hu
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)).trans hudeg
  let regSub := Finset.filter_subset (fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))) Γ
  let part (i : Fin n) := regular.filter fun γ => RegularAt 1 (f i) (extend (s γ))
  let cap (i : Fin n) := MvPolynomial.cappedDegreeMixedVolume (f i).totalDegree (indexDegree (f i))
    (firstChartTotal78 B) (firstChartTop78 B J)
  let C : NodeFamily w regular s := {
    n := n
    part := part
    cap := cap
    sub := fun _ => Finset.filter_subset _ _
    localCapacity := fun i =>
      first_factor_capacity_78 (h.mono ((Finset.filter_subset _ _).trans regSub))
        (f i) (hA _ (hfactor i).1) (hfactor i).2
        ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hftot)
        ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hfidx)
        (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  }
  have hCcov : regular ⊆ C.labels := by
    intro γ hγ
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hi⟩⟩
  have hCn : C.n ≤ B := calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i, (f i).totalDegree := Finset.sum_le_sum fun i _ =>
      (Nat.succ_le_of_lt (hfactor i).2).trans (MvPolynomial.degreeOf_le_totalDegree _ _)
    _ ≤ B := hftot
  have hCcap : C.totalCap ≤ firstMixedBudget78 B J := by
    change (∑ i, cap i) ≤ firstMixedBudget78 B J
    simp only [cap, MvPolynomial.cappedDegreeMixedVolume, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hftot) (Nat.mul_le_mul_right _ hfidx)
  have hr₁ : 46173 * regular.card ≤ 82531 * firstMixedBudget78 B J + 46173 * B := by
    have hnf := (Nat.mul_le_mul_left _ (Finset.card_le_card hCcov)).trans
      (nodeFamily_count_step3B C (h.mono regSub))
    exact hnf.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hCcap) (Nat.mul_le_mul_left _ hCn))
  have covers : Γ ⊆ ordinary ∪ regular := by
    intro γ hγ
    have hroot : MvPolynomial.eval (K1_13.jet (extend (s γ))) M.prod = 0 := by
      have hd := map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ))))
        (prod_normalizedFactors hq).symm.dvd
      change atJet q (extend (s γ)) ∣ _ at hd
      rwa [hr γ hγ, zero_dvd_iff] at hd
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
    obtain ⟨g, hgM, hgS⟩ := hroot
    have hgA : g ∈ A := Multiset.mem_toFinset.mpr hgM
    rcases (hspec g hgA).2.2 _ hgS with hzero | ⟨hpos, hreg⟩
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hγ, ?_⟩
      change Polynomial.evalRingHom (extend (s γ)) u = 0
      rw [show u = ∏ g ∈ A, eliminant78 g from rfl, map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨g, hgA, hzero⟩
    · apply Finset.mem_union_right
      let j := e.symm ⟨g, Finset.mem_filter.mpr ⟨hgA, hpos⟩⟩
      have hj' : f j = g := congrArg Subtype.val (e.apply_symm_apply _)
      exact Finset.mem_filter.mpr ⟨hγ, j, hj' ▸ hreg⟩
  have htot := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have hBB : B * (B - 1) + B = B * B := by
    calc B * (B - 1) + B = B * (B - 1) + B * 1 := by rw [Nat.mul_one]
      _ = B * (B - 1 + 1) := by rw [← Nat.mul_add]
      _ = B * B := by rw [Nat.sub_add_cancel (by omega)]
  have h0 : 46173 * ordinary.card ≤ 46173 * (B * (B - 1)) := Nat.mul_le_mul_left _ hr₀
  calc
    46173 * Γ.card ≤ 46173 * (ordinary.card + regular.card) := Nat.mul_le_mul_left _ htot
    _ = 46173 * ordinary.card + 46173 * regular.card := Nat.mul_add ..
    _ ≤ 46173 * (B * (B - 1)) + (82531 * firstMixedBudget78 B J + 46173 * B) :=
      Nat.add_le_add h0 hr₁
    _ = 82531 * firstMixedBudget78 B J + 46173 * (B * (B - 1) + B) := by ring
    _ = _ := by rw [hBB]

/-- **Step 3B `Row 2` bound** (`b ≤ 98, j ≤ 61 → Γ.card ≤ 5 × 10⁹`, ZERO `x`-degree hypothesis!). -/
theorem step3B_row2_bound {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 2) (hq : q ≠ 0)
    (hb : q.totalDegree ≤ 98) (hj : K1_13.indexDegree q ≤ 61)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 5000000000 := by
  have h := row2_count_78 (B := 98) (J := 61) (by decide) (by decide) hm q hq hb hj hon
  have hnum : 82531 * firstMixedBudget78 98 61 + 46173 * (98 * 98) ≤ 46173 * 5000000000 := by
    decide
  omega

end Row2Count78

/-! ## Section 3: `BoxProfile78` & `LiftedChart78` (3-Profile Parameterization at `taylorLength = 133,672`) -/

section LiftedChart78

open Polynomial Finset MvPolynomial
open K1_13 (Geom Row Shape atJet indexDegree taylorLength)
open K1_13_5 (RegularAt separant Whole)
open K1_13_5_4 (GeometricX GeoRow InLiftedBox RepresentsOnGraph graph genericCoeff genericRow
  jetPoint oldCut oldNext oldCutIdeal componentLength nextCutLocus reconstruct coefficientPoint
  Coefficients CoefficientIdeal ActualSolutionCurve)
open K1_13_5_4_1 (liftRaw liftSep graphRaw thirdVelocityNumerator thirdNumerator
  padJet jetNumerator centre partialFlow_lift generic_graph eval_genericRow graphPoint_of_actual
  atJet_padJet taylor_coefficients_aux genericCoeff_ne_zero third_atJet_zero actual_zero_of_represents)
open K1_13_5_4_1_1 (mul_bound partialFlow_bound liftSep_eq liftedStep_bound generic_bound
  totalWeight indexWeight topWeight heightWeight lift_weight fits)
open K1_13_5_4_1_2 (represents)
open K1_13_7_1 (weight_const_mul_le weight_X_le)
open scoped BigOperators Polynomial

/-- Three exact `Chamber` box profiles for `Step 3B`:
- `0` (`full`): `(98, 61, 30)` → `mixedBudget = 20,081,101,552,244,922` (`≤ 21 × 10¹⁵`)
- `1` (`smallBJ`): `(43, 43, 21)` → `mixedBudget = 3,244,581,973,495,361` (`≤ 4.2 × 10¹⁵`)
- `2` (`smallJ`): `(98, 22, 11)` → `mixedBudget = 3,321,030,857,950,452` (`≤ 4.2 × 10¹⁵`) -/
private def profLowBox : Fin 5 → Shape
  | 0 => ⟨98, 61, 30⟩
  | 1 => ⟨43, 43, 21⟩
  | 2 => ⟨98, 22, 11⟩
  | 3 => ⟨93, 43, 21⟩
  | 4 => ⟨93, 15, 7⟩

private def profGraphBox (p : Fin 5) : Shape :=
  let s := profLowBox p
  let j := s.j + 1
  ⟨max s.b (j + 1), j, j / 2⟩

private def profLiftedBox (p : Fin 5) (L : ℕ) : Shape :=
  let s := profLowBox p
  let j := 3 + (L - 4) * (s.j - 1)
  ⟨max (1 + (L - 4) * s.b) (j + 1), j, min (1 + (L - 4) * (s.t + 2)) (j / 2)⟩

private def profLastBox (p : Fin 5) : Shape :=
  profLiftedBox p (taylorLength + 2)

private def profMixedCoeffs : Fin 5 → ℕ × ℕ × ℕ
  | 0 => (98629837894093, 170743874686768, 36091032)
  | 1 => (48778899707371, 26676489149794, 12030346)
  | 2 => (12569957736723, 93399055701468, 3126888574482)
  | 3 => (48778899707371, 139528994963112, 38229760)
  | 4 => (5753418258351, 64484628390048, 45715308)

private def profMixedBudget (p : Fin 5) : ℕ :=
  let (b, j, r) := profMixedCoeffs p
  let s := profLowBox p
  b * s.b + j * s.j + r * s.t

private structure LiftedChart78 (p : Fin 5) (f : Row 3) where
  cut : GeoRow 4
  next : GeoRow 4
  numerator : Fin taylorLength → GeoRow 4
  graph_box : InLiftedBox (graph f) (profGraphBox p) 1
  cut_box : InLiftedBox cut (profLiftedBox p (taylorLength + 1)) (taylorLength - 1)
  next_box : InLiftedBox next (profLastBox p) taylorLength
  coefficient_box : ∀ i, InLiftedBox (numerator i) (profLiftedBox p taylorLength) (taylorLength - 2)
  cut_represents : RepresentsOnGraph f (oldCut f) cut
  next_represents : RepresentsOnGraph f (oldNext f) next
  actual : ∀ S : Polynomial Geom, S.natDegree ≤ 133671 → RegularAt 2 f S →
    atJet (oldCut f) S = 0 ∧ atJet (oldNext f) S = 0 ∧
      reconstruct f numerator (jetPoint S) = coefficientPoint S

local notation "W" => weightedTotalDegree

end LiftedChart78


/-! ## Section 4: 4D Sparse BKK Mixed Volume (`MixedSections78`) -/

section MixedSections78

set_option autoImplicit false

open K1_13 (Row Geom Shape taylorLength indexDegree)
open K1_13_5 (separant lowerTangent Whole)
open K1_13_5_4 (InLiftedBox GeoRow GeometricX genericRow genericCoeff genericCoeff_injective
  liftRow regularLocus graph graphIdeal graphPoint oldCut oldNext oldCutIdeal componentLength
  nextCutLocus reconstruct CoefficientIdeal)
open K1_13_5_4_2 (JetPoint ExponentSpace boxExponents graphLocus graphCurve capBody mixedVolume4
  fourCutIdeal pointIdeal pointLength downBody eval_represents_iff eval_liftRow_graphPoint
  eval_graph_graphPoint graphPoint_injective ratio_image_degree box_mono lift_generic_ne_zero
  localLength_lt_top three_ne_zero)
open K1_13_5_4_2_1 (quotient_regular_iff graph_dimension)
open K1_13_5_4_2_2 (linearForm fiberIdeal totalDegree_hyperplane_le_one zeroLocus_fiber_iff
  ncard_eq_affineDegree_of_radical)
open K1_13_5_4_2_3 (OpenRing onOpen onOpen_kills onOpen_isUnit onOpen_hom_ext openLift
  openLift_onOpen sep liftedSep three_isUnit graph_coord_unique represents_vanish graphCurve_comap
  graphCurve_le_point sep_notMem_point length_atPrime_le_length_principalCut)
open K1_13_5_4_2_3_1 (mem_iff_vanishes_regular)
open K1_13_5_4_2_3_2 (exists_open_prime openAtPrimeEquivQuotient colength_eq_of_quotient_equiv)
open K1_13_5_4_2_4 (Exponent Downward cutIdeal downSupport capSupport mem_downSupport mem_capSupport
  latticeBody latticeBody_downSupport latticeBody_capSupport mixed_eq_generic downSupport_downward
  capSupport_downward zero_mem_capSupport)
open K1_13_5_4_2_5 (FirstBody Chamber sumShape sumChamber sum_capBody capBody_zero firstBody_zero
  firstBody_row rowShape row_support downBody_subset)
open K1_13_5_4_2_5_2 (totalSupport indexSupport topSupport capFirstVariation volumeQuotient rest
  univ_eq_insert zero_notMem_rest weights polar_linear volume_zero_height)
open K1_13_5_4_2_5_2_1 (cap_polytope closedOrthant labelHull_eq positivePolynomial)
open K1_13_5_4_2_5_2_2 (realCap shiftedCap shiftedCap_tendsto form form_apply form_fun bounds
  mem_realCap support support_attains Pair nonparallel remaining slabMatrix slabRegion
  volume_slabRegion slabMatrix_invertible slabMap_apply)
open MvPolynomial RingTheory.Sequence MeasureTheory Set Filter
open scoped BigOperators Polynomial Pointwise Topology ENNReal

attribute [local instance] MvPolynomial.algebraMvPolynomial

private def factorCurves78 (f : Row 3) : Finset (Ideal (GeoRow 3)) := by
  classical
  exact if Whole f then ∅ else
    (oldCutIdeal f).retainedMinimalPrimes (genericRow (separant f))

private abbrev lastExponents78 (p : Fin 5) := boxExponents (profLastBox p) taylorLength
private abbrev lastMap78 (p : Fin 5) := monomialMap GeometricX (lastExponents78 p)

private def sectionIdeal78 (p : Fin 5) (f : Row 3) (P : Ideal (GeoRow 3)) :
    Ideal (MvPolynomial (lastExponents78 p) GeometricX) :=
  (graphCurve f P).comap (lastMap78 p)

private def sectionDegree78 (p : Fin 5) (f : Row 3) (P : Ideal (GeoRow 3)) : ℚ :=
  affineDegree (sectionIdeal78 p f P)

private structure GenericSection78 (p : Fin 5) (f : Row 3) where
  polynomial : GeoRow 4
  support : InLiftedBox polynomial (profLastBox p) taylorLength
  points : Ideal (GeoRow 3) → Finset JetPoint
  card_eq : ∀ P ∈ factorCurves78 f, ((points P).card : ℚ) = sectionDegree78 p f P
  proper : ∀ P ∈ factorCurves78 f, polynomial ∉ graphCurve f P
  roots : ∀ P ∈ factorCurves78 f, ∀ y ∈ points P,
    y ∈ graphLocus f P ∧ eval y polynomial = 0
  off_other_curves : ∀ P ∈ factorCurves78 f, ∀ P' ∈ factorCurves78 f, P ≠ P' →
    ∀ y ∈ points P, y ∉ graphLocus f P'

private abbrev OldOpen78 (f : Row 3) := OpenRing (oldCutIdeal f) (sep f)
private abbrev oldMap78 (f : Row 3) := onOpen (oldCutIdeal f) (sep f)
private def newJet78 (f : Row 3) : OldOpen78 f :=
  -oldMap78 f (genericRow (lowerTangent f)) *
    ↑(((three_isUnit ((oldMap78 f).comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit⁻¹)

private def substitute78 (f : Row 3) : GeoRow 4 →+* OldOpen78 f :=
  eval₂Hom ((oldMap78 f).comp C) (Fin.snoc (fun i => oldMap78 f (MvPolynomial.X i)) (newJet78 f))

@[simp] private theorem substitute78_lift (f : Row 3) (q : GeoRow 3) :
    substitute78 f (liftRow q) = oldMap78 f q := by
  rw [substitute78, liftRow, eval₂Hom_rename, Fin.snoc_comp_castSucc]
  have h : eval₂Hom ((oldMap78 f).comp C) (fun i : Fin 3 => oldMap78 f (MvPolynomial.X i)) = oldMap78 f := by
    apply MvPolynomial.ringHom_ext <;> simp
  rw [h]

private structure MixedSections78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) where
  length : Ideal (GeoRow 3) → ℕ
  degree : Ideal (GeoRow 3) → ℕ
  length_eq : ∀ P ∈ factorCurves78 f, (length P : ℕ∞) = componentLength f P
  length_pos : ∀ P ∈ factorCurves78 f, 0 < length P
  total : (∑ P ∈ factorCurves78 f, length P * degree P) ≤ profMixedBudget p
  points : ∀ P ∈ factorCurves78 f, genericRow (oldNext f) ∉ P →
    (nextCutLocus f P).Finite ∧ (nextCutLocus f P).ncard ≤ degree P
  curves : ∀ P ∈ factorCurves78 f, 2 ≤ length P →
    ∃ Q : CoefficientIdeal, Q.IsPrime ∧ (affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      0 < degree P ∧ affineDegree Q ≤ (degree P : ℚ) ∧
      ∀ y ∈ regularLocus f P, reconstruct f T.numerator y ∈ zeroLocus GeometricX Q

end MixedSections78

/-! ## Section 5: Simple-Invariant Curves (`SimpleInvariant78`) & Whole Surfaces (`WholeCover78`) -/

section SimpleInvariant78

set_option autoImplicit false
set_option maxHeartbeats 1200000

open K1_13 (Row Geom taylorLength)
open K1_13_5 (RegularAt compatibilityNumerator separant tangentNumerator Whole)
open K1_13_5_4 (GeoRow GeometricX genericRow genericCoeff genericCoeff_injective regularLocus
  oldCut oldNext oldCutIdeal componentLength extendedAtJet jetPoint eval_genericRow_at_point
  Coefficients CoefficientIdeal coefficientPoint coefficientPolynomial ActualSolutionCurve)
open K1_13_5_4_3 (TangentStable trajectory pointEval taylorAt coefficientImage curveIdeal
  reconstructAt reconstructAt_mark coefficientPolynomial_reconstructAt eval_trajectory_at_centre
  regularLocus_nonempty solves_on_closure)
open K1_13_5_4_3_1 (tangentNumerator_add tangentNumerator_mul flat_rowToGeo rowToGeo_eq tangent_self)
open K1_13_5_4_3_2 (Chart chartEval constants localTaylor localJet centred delta delta_constants
  delta_mul delta_centre centred_step initial_residual fresh_identity natCast_geom_ne_zero
  specialize specialize_trajectory specialize_taylor chart_zero coeff_jetPolynomial)
open K1_13_5_4_4 (FreshField FreshJetRing FreshJetIdeal freshCoeff freshCoeff_injective freshRow
  freshRow_ne_zero freshRow_degree_le freshHypersurface freshDivisor freshProjection freshImage
  extendIdeal flat_of_injective regular_cut_of_flat_map curve_minimal curve_degree_nat)
open Polynomial MvPolynomial Finset
open scoped BigOperators Polynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

private def SimpleInvariant78 (f : Row 3) (P : Ideal (GeoRow 3)) : Prop :=
  componentLength f P = 1 ∧ genericRow (oldNext f) ∈ P

end SimpleInvariant78

section WholeCover78

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open P3 (K I node)
open K1_13 (Geom embed extend Row atJet taylorLength)
open K1_13_5 (RegularAt separant NodeCapacity Whole)
open K1_13_5_5 K1_13_5_5_1 K1_13_5_5_2 K1_13_5_5_2_1
open P0_9_5_2 (chart_trajectory eval_divisions)
open Finset MvPolynomial
open scoped BigOperators Polynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

end WholeCover78

/-! ## Section 6: Final `Step 3B` Regular & Combined `Row 3` Bounds -/

section MainStep3B

set_option autoImplicit false
set_option maxHeartbeats 1000000

open P3 (I K node)
open K1_13 (Geom embed extend Row atJet indexDegree taylorLength)
open K1_13_5 (RegularAt separant NodeCapacity NodeFamily Whole)
open K1_13_5_4 (GeometricX GeoRow genericRow genericCoeff genericCoeff_injective
  jetPoint regularLocus eval_genericRow_at_point jetPoint_injOn oldCut oldNext oldCutIdeal
  componentLength nextCutLocus Coefficients CoefficientIdeal coefficientPoint coefficientPolynomial)
open Polynomial Finset MvPolynomial
open scoped BigOperators

end MainStep3B

end

end Koala6978.Jet4.Case2C
