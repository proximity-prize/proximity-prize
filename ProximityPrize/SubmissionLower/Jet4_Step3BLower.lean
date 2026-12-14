import ProximityPrize.SubmissionLower.Pair90
import ProximityPrize.SubmissionLower.Taylor90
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
- **Section 1 (`IncidenceStep3B`):** Sharp `69.78` incidence (`46175 * Γ.card ≤ 82531 * d + 46175`),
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
    sites.card ≤ 133438 := by
  classical
  let diff := s γ - s η
  have hdiff : diff ≠ 0 := sub_ne_zero.mpr (fun heq => hne (h.distinct hγ hη heq))
  have hdeg : diff.natDegree ≤ 133438 :=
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
    46175 * Γ.card ≤ 82531 * d + 46175 := by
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
  let b : ℕ := 133438 - persistent.card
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
  have hb : (b : ℤ) = x - 46175 := by
    dsimp [b, x, a]
    push_cast [Nat.cast_sub hpN, Nat.cast_sub (hpN.trans (by decide : 133438 ≤ 179613))]
    ring
  have hu : (Fintype.card U : ℤ) = x + 82531 := by
    rw [hU]
    dsimp [x, a]
    push_cast [Nat.cast_sub (hpN.trans (by decide : 133438 ≤ 262144)),
      Nat.cast_sub (hpN.trans (by decide : 133438 ≤ 179613))]
    ring
  have hinc' : l * x ≤ (x + 82531) * (d : ℤ) := by
    rw [← hu]; dsimp only [l, x]; exact_mod_cast hincNat
  have hinc : (l - (d : ℤ)) * x ≤ 82531 * d := by nlinarith only [hinc']
  by_contra! hbadNat
  have hbad : 82531 * (d : ℤ) < (l - 1) * 46175 := by
    have hc : 82531 * (d : ℤ) + 46175 < 46175 * l := by dsimp only [l]; exact_mod_cast hbadNat
    linarith only [hc]
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) < l := by dsimp [l]; exact_mod_cast (show 0 < Γ.card by omega)
  have hk : 0 < l - (d : ℤ) := by linarith only [hbad, hd0]
  have hcoef : 36356 * (d : ℤ) < (l - (d : ℤ)) * 46175 := by linarith only [hbad]
  have hden : 0 < 82531 * 46175 - 36356 * x := by
    have hle := mul_le_mul_of_nonneg_left hinc (by decide : (0 : ℤ) ≤ 36356)
    have hlt := mul_lt_mul_of_pos_right hcoef (by decide : (0 : ℤ) < 82531)
    have hpos : 0 < (l - (d : ℤ)) * (82531 * 46175 - 36356 * x) := by nlinarith only [hle, hlt]
    exact pos_of_mul_pos_right hpos hk.le
  have hdenNat : Fintype.card U * b < a * a := by
    have hi : (Fintype.card U : ℤ) * (b : ℤ) < x * x := by rw [hu, hb]; nlinarith only [hden]
    dsimp only [x] at hi; exact_mod_cast hi
  have hba : b ≤ a := Nat.sub_le_sub_right (by decide : 133438 ≤ 179613) _
  have hj := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le Γ supports a b hsize hpair
  have hjInt : l * ((a * a - Fintype.card U * b : ℕ) : ℤ) ≤
      (Fintype.card U : ℤ) * ((a - b : ℕ) : ℤ) := by dsimp only [l]; exact_mod_cast hj
  push_cast [Nat.cast_sub hba, Nat.cast_sub hdenNat.le] at hjInt
  rw [hu, hb] at hjInt
  have hj' : (l - 1) * 82531 * 46175 ≤ (36356 * l + 46175) * x := by nlinarith only [hjInt]
  have hle := mul_le_mul_of_nonneg_left hj' hk.le
  have hle' := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 36356 * l + 46175 by linarith only [hl0])
  have hpos := mul_lt_mul_of_pos_left hbad (show 0 < 82531 * l by linarith only [hl0])
  nlinarith only [hle, hle', hpos]

private theorem nodeFamily_count_step3B {w Γ s} (C : NodeFamily w Γ s) (h : Messages6978 w Γ s) :
    46175 * C.labels.card ≤ 82531 * C.totalCap + 46175 * C.n := by
  classical
  calc
    46175 * C.labels.card ≤ 46175 * ∑ i, (C.part i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, 46175 * (C.part i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (82531 * C.cap i + 46175) :=
      Finset.sum_le_sum fun i _ => nodeCapacity_count_step3B (h.mono (C.sub i)) (C.localCapacity i)
    _ = 82531 * C.totalCap + 46175 * C.n := by
      simp [NodeFamily.totalCap, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

private theorem curveCount_le_twice_degree_step3B {w Γ s d} (h : Messages6978 w Γ s)
    (hd : 0 < d) (hc : NodeCapacity w Γ s d) : Γ.card ≤ 2 * d := by
  have h1 := nodeCapacity_count_step3B h hc
  omega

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
    (hreg : RegularAt 1 f (extend S)) (hD : S.natDegree ≤ 133438) (i : I) :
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
    46175 * Γ.card ≤ 82531 * firstMixedBudget78 B J + 46175 * (B * B) := by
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
  have hr₁ : 46175 * regular.card ≤ 82531 * firstMixedBudget78 B J + 46175 * B := by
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
  have h0 : 46175 * ordinary.card ≤ 46175 * (B * (B - 1)) := Nat.mul_le_mul_left _ hr₀
  calc
    46175 * Γ.card ≤ 46175 * (ordinary.card + regular.card) := Nat.mul_le_mul_left _ htot
    _ = 46175 * ordinary.card + 46175 * regular.card := Nat.mul_add ..
    _ ≤ 46175 * (B * (B - 1)) + (82531 * firstMixedBudget78 B J + 46175 * B) :=
      Nat.add_le_add h0 hr₁
    _ = 82531 * firstMixedBudget78 B J + 46175 * (B * (B - 1) + B) := by ring
    _ = _ := by rw [hBB]

/-- **Step 3B `Row 2` bound** (`b ≤ 98, j ≤ 61 → Γ.card ≤ 5 × 10⁹`, ZERO `x`-degree hypothesis!). -/
theorem step3B_row2_bound {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 2) (hq : q ≠ 0)
    (hb : q.totalDegree ≤ 98) (hj : K1_13.indexDegree q ≤ 61)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 5000000000 := by
  have h := row2_count_78 (B := 98) (J := 61) (by decide) (by decide) hm q hq hb hj hon
  have hnum : 82531 * firstMixedBudget78 98 61 + 46175 * (98 * 98) ≤ 46175 * 5000000000 := by
    decide
  omega

/-- Cast a `Row 3` with `degreeOf 2 = 0` down to `Row 2` preserving `atJet`, `totalDegree`, `indexDegree`. -/
private def lowerRow3ToRow2 (q : Row 3) : Row 2 :=
  (K1_13_5_1.view (r := 2) q).coeff 0

private theorem lowerRow3ToRow2_spec {q : Row 3} (h0 : q.degreeOf 2 = 0) :
    (q ≠ 0 → lowerRow3ToRow2 q ≠ 0) ∧
    (lowerRow3ToRow2 q).totalDegree ≤ q.totalDegree ∧
    indexDegree (lowerRow3ToRow2 q) ≤ indexDegree q ∧
    ∀ S : Polynomial Geom, atJet (lowerRow3ToRow2 q) S = atJet q S := by
  have hdeg : (K1_13_5_1.view (r := 2) q).natDegree = 0 := by
    rw [K1_13_5_1.view_degree]
    exact h0
  have hC : K1_13_5_1.view (r := 2) q = Polynomial.C (lowerRow3ToRow2 q) :=
    Polynomial.eq_C_of_natDegree_le_zero hdeg.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne hz
    apply hne
    apply K1_13_5_1.view.injective
    rw [hC, hz, map_zero, map_zero]
  · have hw := K1_13_5_1.view_coeff_weight (r := 2) (1 : Fin 3 → ℕ) q 0 (Nat.zero_le _)
    simp only [mul_zero, add_zero] at hw
    change weightedTotalDegree (1 : Fin 2 → ℕ) (lowerRow3ToRow2 q) ≤
      weightedTotalDegree (1 : Fin 3 → ℕ) q at hw
    rwa [weightedTotalDegree_one, weightedTotalDegree_one] at hw
  · have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q 0 (Nat.zero_le _)
    simp only [mul_zero, add_zero] at hw
    change weightedTotalDegree (fun i : Fin 2 => i.val) (lowerRow3ToRow2 q) ≤
      weightedTotalDegree (fun i : Fin 3 => i.val) q at hw
    rwa [← K1_13_1.indexDegree_eq q, ← K1_13_1.indexDegree_eq (lowerRow3ToRow2 q)] at hw
  · intro S
    have hev := K1_13_5_1.view_eval (r := 2) q S
    rw [hC, Polynomial.map_C, Polynomial.eval_C] at hev
    exact hev.symm

private theorem twice_degreeOf2_le_indexDegree (q : Row 3) :
    2 * q.degreeOf 2 ≤ indexDegree q := by
  have hview : (K1_13_5_1.view (r := 2) q).natDegree = q.degreeOf 2 :=
    K1_13_5_1.view_degree q
  have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q
    (K1_13_5_1.view (r := 2) q).natDegree le_rfl
  rw [← K1_13_1.indexDegree_eq] at hw
  have hlast : (Fin.last 2 : Fin 3).val = 2 := rfl
  rw [hview, hlast] at hw
  omega

/-- Singular `Row 3` bound via `K1_13_5_1.elimination` (`b ≤ 98, j ≤ 61 → ≤ 2 × 10¹³`). -/
private theorem singular_row3_bound_78 {w Γ s} (hm : Messages6978 w Γ s)
    (q : Row 3) (hq : Irreducible q) (hpos : 0 < q.degreeOf 2)
    (hb : q.totalDegree ≤ 98) (hj : indexDegree q ≤ 61)
    (hsing : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0 ∧ atJet (pderiv 2 q) (extend (s γ)) = 0) :
    Γ.card ≤ 20000000000000 := by
  have hview : (K1_13_5_1.view (r := 2) q).natDegree = q.degreeOf 2 := K1_13_5_1.view_degree q
  have ht30 : q.degreeOf 2 ≤ 30 := by
    have := twice_degreeOf2_le_indexDegree q; omega
  have hposV : 0 < (K1_13_5_1.view (r := 2) q).natDegree := hview.symm ▸ hpos
  let elim : Row 2 := K1_13_5_1.elimination (r := 2) q
  have helim_ne : elim ≠ 0 :=
    K1_13_5_1.elimination_ne_zero hq ((hview ▸ ht30).trans_lt (by decide))
  have helim_b : elim.totalDegree ≤ 5782 := by
    have hw := K1_13_5_1.elimination_weight_positive (r := 2) (1 : Fin 3 → ℕ) q hposV
    have h1 : weightedTotalDegree (1 : Fin 3 → ℕ) q = q.totalDegree := weightedTotalDegree_one q
    have h2 : weightedTotalDegree (fun i : Fin 2 => (1 : Fin 3 → ℕ) i.castSucc) elim =
        elim.totalDegree := weightedTotalDegree_one elim
    dsimp only at hw
    rw [hview, h1, h2] at hw
    have : (2 * q.degreeOf 2 - 1) * q.totalDegree ≤ 59 * 98 := Nat.mul_le_mul (by omega) hb
    omega
  have helim_j : indexDegree elim ≤ 3599 := by
    have hw := K1_13_5_1.elimination_weight_positive (r := 2) (fun i : Fin 3 => i.val) q hposV
    have h1 : weightedTotalDegree (fun i : Fin 2 => i.castSucc.val) elim = indexDegree elim :=
      (K1_13_1.indexDegree_eq elim).symm
    have h2 : weightedTotalDegree (fun i : Fin 3 => i.val) q = indexDegree q :=
      (K1_13_1.indexDegree_eq q).symm
    dsimp only at hw
    rw [hview, h1, h2] at hw
    have : (2 * q.degreeOf 2 - 1) * indexDegree q ≤ 59 * 61 := Nat.mul_le_mul (by omega) hj
    omega
  have helim_van : ∀ γ ∈ Γ, atJet elim (extend (s γ)) = 0 := fun γ hγ =>
    (K1_13_5_1.elimination_eval q (extend (s γ)) (hsing γ hγ).1).resolve_right
      (fun h => h.2.2 (hsing γ hγ).2)
  have hrc := row2_count_78 (B := 5782) (J := 3599) (by decide) (by decide)
    hm elim helim_ne helim_b helim_j helim_van
  have hnum : 82531 * firstMixedBudget78 5782 3599 + 46175 * (5782 * 5782) ≤
      46175 * 20000000000000 := by decide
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

private def profInvariantBudget (p : Fin 5) : ℕ :=
  let s := profLowBox p
  s.b * (1 + (2 * (taylorLength + 1) - 7) * (s.b - 1))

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

private def coeffNum78 (f : Row 3) (i : Fin taylorLength) : GeoRow 4 :=
  ∑ j : Fin taylorLength, MvPolynomial.C (((Polynomial.X - Polynomial.C centre) ^ j.val).coeff i.val) *
    genericRow (padJet f (taylorLength - 4) j.val)

private def cut78 (f : Row 3) : GeoRow 4 := genericRow (thirdNumerator f (taylorLength - 3))
private def next78 (f : Row 3) : GeoRow 4 := genericRow (thirdNumerator f (taylorLength - 2))

private theorem padded_bound_78 (w : Fin 4 → ℕ) {initial step : ℕ} {f : Row 3}
    (hinit : ∀ i, w i ≤ initial) (hs : W w (liftSep f) ≤ step)
    (hthird : ∀ k, W w (thirdNumerator f k) ≤ w 3 + k * step) (j : Fin taylorLength) :
    W w (padJet f (taylorLength - 4) j.val) ≤ initial + (taylorLength - 4) * step := by
  unfold padJet jetNumerator
  have hpow := (weightedTotalDegree_pow_le w (liftSep f) (taylorLength - 4 - (j.val - 3))).trans
    (Nat.mul_le_mul_left _ hs)
  split_ifs with hj
  · have hz : j.val - 3 = 0 := by omega
    rw [hz, Nat.sub_zero] at hpow ⊢
    exact (mul_bound hpow ((weight_X_le w _).trans (hinit _))).trans_eq (Nat.add_comm _ _)
  · have hsum : (taylorLength - 4 - (j.val - 3)) + (j.val - 3) = taylorLength - 4 := by
      have hj' := j.isLt; omega
    calc
      _ ≤ (taylorLength - 4 - (j.val - 3)) * step + (w 3 + (j.val - 3) * step) :=
        mul_bound hpow ((weight_const_mul_le w _ _).trans (hthird _))
      _ = w 3 + ((taylorLength - 4 - (j.val - 3)) + (j.val - 3)) * step := by ring
      _ ≤ _ := by rw [hsum]; exact Nat.add_le_add_right (hinit 3) _

private theorem weight_bounds_78 (w : Fin 4 → ℕ) (base delta step initial : ℕ) {f : Row 3}
    (hf : W w (liftRaw f) ≤ base)
    (hshift : ∀ i : Fin 3, w i.succ ≤ w i.castSucc + delta)
    (hsep : base - w 2 + delta ≤ step) (hvelocity : base + 2 * delta ≤ w 3 + step)
    (hinit : ∀ i, w i ≤ initial) :
    W w (graph f) ≤ base + delta ∧
    (∀ k, W w (genericRow (thirdNumerator f k)) ≤ w 3 + k * step) ∧
    (∀ i, W w (coeffNum78 f i) ≤ initial + (taylorLength - 4) * step) := by
  have hg : W w (graphRaw f) ≤ base + delta := by
    rw [← partialFlow_lift]
    exact K1_13_5_4_1_1.partialFlow_bound w hshift hf
  have hs : W w (liftSep f) ≤ base - w 2 := by
    rw [liftSep_eq]
    exact (weightedTotalDegree_pderiv_le_sub w 2 _).trans (Nat.sub_le_sub_right hf _)
  have hu : W w (thirdVelocityNumerator f) ≤ w 3 + step := by
    unfold thirdVelocityNumerator
    exact ((weight_const_mul_le w _ _).trans (K1_13_5_4_1_1.partialFlow_bound w hshift hg)).trans (by omega)
  have hthird (k : ℕ) : W w (thirdNumerator f k) ≤ w 3 + k * step := by
    induction k with
    | zero =>
      simpa only [thirdNumerator, Nat.zero_mul, Nat.add_zero] using weight_X_le (R := Polynomial Geom) w 3
    | succ k ih =>
      rw [thirdNumerator, Nat.succ_mul, ← Nat.add_assoc]
      exact liftedStep_bound w hshift ih hs hsep hu k
  refine ⟨?_, fun k => (generic_bound w _).trans (hthird k), ?_⟩
  · rw [← generic_graph]; exact (generic_bound w _).trans hg
  · intro i
    unfold coeffNum78
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sum_mem
    intro j _
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      ((weight_const_mul_le w _ _).trans ((generic_bound w _).trans
        (padded_bound_78 w hinit (hs.trans ((Nat.le_add_right _ _).trans hsep)) hthird j)))

private theorem fits_lifted_78 (p : Fin 5) {q : GeoRow 4} (L : ℕ)
    (hb : W totalWeight q ≤ max (1 + (L - 4) * (profLowBox p).b) (3 + (L - 4) * ((profLowBox p).j - 1) + 1))
    (hj : W indexWeight q ≤ 3 + (L - 4) * ((profLowBox p).j - 1))
    (ht : W topWeight q ≤ 1 + (L - 4) * ((profLowBox p).t + 2))
    (hh : W heightWeight q ≤ L - 2) :
    InLiftedBox q (profLiftedBox p L) (L - 2) :=
  fits hb hj ht hh

private theorem support_78 (p : Fin 5) (f : Row 3)
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t) :
    InLiftedBox (graph f) (profGraphBox p) 1 ∧
    InLiftedBox (cut78 f) (profLiftedBox p (taylorLength + 1)) (taylorLength - 1) ∧
    InLiftedBox (next78 f) (profLastBox p) taylorLength ∧
    ∀ i, InLiftedBox (coeffNum78 f i) (profLiftedBox p taylorLength) (taylorLength - 2) := by
  have htotal : W totalWeight (liftRaw f) ≤ (profLowBox p).b := by
    rw [lift_weight, show totalWeight ∘ Fin.castSucc = (1 : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, weightedTotalDegree_one]
    exact hb
  let tiltedIndex : Fin 4 → ℕ := ![0, 1, 2, 3]
  have weaken {q : GeoRow 4} {d : ℕ} (hq : W tiltedIndex q ≤ d) : W indexWeight q ≤ d := by
    rw [weightedTotalDegree, Finset.sup_le_iff] at hq ⊢
    intro m hm
    apply le_trans _ (hq _ hm)
    simp only [Finsupp.weight_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_left _ (show indexWeight i ≤ tiltedIndex i by fin_cases i <;> decide)
  have hindex : W tiltedIndex (liftRaw f) ≤ (profLowBox p).j := by
    rw [lift_weight, show tiltedIndex ∘ Fin.castSucc = (Fin.val : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, ← K1_13_1.indexDegree_eq]
    exact hj
  have htop : W topWeight (liftRaw f) ≤ (profLowBox p).t := by
    rw [lift_weight, show topWeight ∘ Fin.castSucc = Pi.single (2 : Fin 3) 1 from by
      funext i; fin_cases i <;> decide, weightedTotalDegree_piSingle]
    exact ht
  have hheight : W heightWeight (liftRaw f) ≤ 0 := by
    rw [lift_weight, show heightWeight ∘ Fin.castSucc = (0 : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, weightedTotalDegree, Finset.sup_le_iff]
    intro a _; simp [Finsupp.weight_eq_sum]
  obtain ⟨bg, bn, bc⟩ := weight_bounds_78 totalWeight (profLowBox p).b 0 (profLowBox p).b 1 htotal
    (by intro i; fin_cases i <;> decide) (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨jg, jn, jc⟩ := weight_bounds_78 tiltedIndex (profLowBox p).j 1 ((profLowBox p).j - 1) 3 hindex
    (by intro i; fin_cases i <;> decide) (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨tg, tn, tc⟩ := weight_bounds_78 topWeight (profLowBox p).t 1 ((profLowBox p).t + 2) 1 htop
    (by intro i; fin_cases i <;> decide) (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨hg, hn, hc⟩ := weight_bounds_78 heightWeight 0 1 1 1 hheight
    (by intro i; fin_cases i <;> decide) (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    (by intro i; fin_cases i <;> decide)
  have hrepl : min ((profLowBox p).t + 1) (((profLowBox p).j + 1) / 2) =
      ((profLowBox p).j + 1) / 2 := by fin_cases p <;> decide
  have hGraphB : W totalWeight (graph f) ≤ max (profLowBox p).b ((profLowBox p).j + 1 + 1) :=
    bg.trans (le_max_left _ _)
  refine ⟨by simpa only [profGraphBox, hrepl] using fits hGraphB (weaken jg) tg hg, ?_, ?_, ?_⟩
  · rw [show taylorLength - 1 = taylorLength + 1 - 2 by decide]
    exact fits_lifted_78 p _ ((bn (taylorLength - 3)).trans (by fin_cases p <;> decide))
      ((weaken (jn (taylorLength - 3))).trans (by fin_cases p <;> decide))
      ((tn (taylorLength - 3)).trans (by fin_cases p <;> decide))
      ((hn (taylorLength - 3)).trans (by decide))
  · have hh : taylorLength + 2 - 2 = taylorLength := by decide
    simpa only [hh, profLastBox, next78] using fits_lifted_78 p (taylorLength + 2)
      ((bn (taylorLength - 2)).trans (by fin_cases p <;> decide))
      ((weaken (jn (taylorLength - 2))).trans (by fin_cases p <;> decide))
      ((tn (taylorLength - 2)).trans (by fin_cases p <;> decide))
      ((hn (taylorLength - 2)).trans (by decide))
  · intro i
    exact fits_lifted_78 p _ ((bc i).trans (le_max_left _ _)) (weaken (jc i)) (tc i)
      ((hc i).trans (by decide))

private theorem reconstruct_actual_78 {f : Row 3} {S : Polynomial Geom}
    (hdeg : S.natDegree < taylorLength) (hS : RegularAt 2 f S) :
    reconstruct f (coeffNum78 f) (jetPoint S) = coefficientPoint S := by
  funext i
  rw [reconstruct, graphPoint_of_actual hS, eval_genericRow]
  let sv := genericCoeff (atJet (separant f) S)
  have hs : sv ≠ 0 := genericCoeff_ne_zero hS.2
  have hp : taylorLength < K1.p := by decide
  unfold coeffNum78
  rw [map_sum]
  change (∑ j : Fin taylorLength, MvPolynomial.eval (jetPoint S) _) /
    sv ^ (taylorLength - 4) = _
  have hatJet (j : Fin taylorLength) :
      atJet (padJet f (taylorLength - 4) j.val) S =
        atJet (separant f) S ^ (taylorLength - 4) * Polynomial.hasseDeriv j.val S :=
    atJet_padJet f S hS.1 (taylorLength - 4) j.val (by have := j.isLt; omega) (j.isLt.trans hp)
  simp only [map_mul, MvPolynomial.eval_C, eval_genericRow, hatJet, map_pow]
  change _ = algebraMap Geom GeometricX (S.coeff i)
  rw [div_eq_iff (pow_ne_zero _ hs), ← taylor_coefficients_aux S taylorLength hdeg i.val,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change _ * (sv ^ (taylorLength - 4) * _) = _ * sv ^ (taylorLength - 4)
  rw [mul_comm (sv ^ (taylorLength - 4)), ← mul_assoc]

private theorem lifted_chart_78 (p : Fin 5) (f : Row 3)
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t) :
    Nonempty (LiftedChart78 p f) := by
  obtain ⟨hg, he, hn, hc⟩ := support_78 p f hb hj ht
  have hrep : RepresentsOnGraph f (oldCut f) (cut78 f) := represents f (taylorLength - 3)
  have hrep' : RepresentsOnGraph f (oldNext f) (next78 f) := represents f (taylorLength - 2)
  refine ⟨⟨cut78 f, next78 f, coeffNum78 f, hg, he, hn, hc, hrep, hrep', ?_⟩⟩
  intro S hdeg hS
  have hdeg' : S.natDegree < taylorLength := Nat.lt_succ_of_le hdeg
  have hfirst : S.natDegree - 3 < taylorLength - 3 := by
    change S.natDegree < 133672 at hdeg'
    change S.natDegree - 3 < 133672 - 3
    omega
  have hsecond : S.natDegree - 3 < taylorLength - 2 := by
    change S.natDegree - 3 < 133672 - 3 at hfirst
    change S.natDegree - 3 < 133672 - 2
    omega
  refine ⟨actual_zero_of_represents hS hrep ?_, actual_zero_of_represents hS hrep' ?_,
    reconstruct_actual_78 hdeg' hS⟩
  · rw [cut78, eval_genericRow, third_atJet_zero hS.1 _ hfirst, map_zero]
  · rw [next78, eval_genericRow, third_atJet_zero hS.1 _ hsecond, map_zero]

private theorem ordinary_bound_78 (f : Row 3) :
    (oldCut f).totalDegree ≤ 1 + (2 * (taylorLength + 1) - 7) * (f.totalDegree - 1) :=
  K1_13_5_4_1.compatibility_degree f (taylorLength - 3)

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

private def IsSectionCurve78 (p : Fin 5) (f : Row 3) (P : Ideal (GeoRow 3)) : Prop :=
  (sectionIdeal78 p f P).IsPrime ∧ (affineHilbertPolynomial (sectionIdeal78 p f P)).natDegree = 1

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

private def lastMixedVolume78 (p : Fin 5) (first : Set ExponentSpace) : ℝ :=
  mixedVolume4 ![first, capBody (profGraphBox p) 1,
    capBody (profLiftedBox p (taylorLength + 1)) (taylorLength - 1),
    capBody (profLastBox p) taylorLength]

private theorem mem_factorCurves78 {f : Row 3} {P : Ideal (GeoRow 3)} :
    P ∈ factorCurves78 f ↔ ¬ Whole f ∧
      P ∈ (oldCutIdeal f).retainedMinimalPrimes (genericRow (separant f)) := by
  classical
  by_cases hf : Whole f <;> simp [factorCurves78, hf]

private theorem componentLength_of_retained_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) :
    0 < componentLength f P ∧ componentLength f P < ⊤ := by
  classical
  have hm := (Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2).1
  have hp : P.IsPrime := hm.isPrime
  rw [componentLength, dite_eq_left hp]
  let A := Localization.AtPrime P
  let L := (oldCutIdeal f).map (algebraMap (GeoRow 3) A)
  have hle : L ≤ IsLocalRing.maximalIdeal A := by
    apply Ideal.map_le_iff_le_comap.mpr
    change oldCutIdeal f ≤ (IsLocalRing.maximalIdeal A).under (GeoRow 3)
    rw [IsLocalization.AtPrime.under_maximalIdeal A P]
    exact hm.le
  have hL : L ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
  let _ : Nontrivial (A ⧸ L) := Ideal.Quotient.nontrivial_iff.mpr hL
  exact ⟨Module.length_pos, K1_13_5_4_2.localLength_lt_top hm⟩

private theorem componentLength_toNat_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) :
    ((componentLength f P).toNat : ℕ∞) = componentLength f P :=
  ENat.natCast_toNat (componentLength_of_retained_78 hP).2.ne

private theorem componentLength_toNat_pos_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) : 0 < (componentLength f P).toNat := by
  have h := (componentLength_of_retained_78 hP).1
  rw [← componentLength_toNat_78 hP] at h
  exact_mod_cast h

private theorem single_mem_box_78 (s : Shape) (h : ℕ)
    (hb : 1 ≤ s.b) (hj : 2 ≤ s.j) (ht : 1 ≤ s.t) (hh : 1 ≤ h)
    (i : Fin 4) : Finsupp.single i 1 ∈ boxExponents s h := by
  change (Finsupp.single i 1) 0 + (Finsupp.single i 1) 1 + (Finsupp.single i 1) 2 ≤
    s.b ∧ (Finsupp.single i 1) 1 + 2 * (Finsupp.single i 1) 2 ≤ s.j ∧
    (Finsupp.single i 1) 2 ≤ s.t ∧ (Finsupp.single i 1) 3 ≤ h
  fin_cases i <;> norm_num [Finsupp.single_apply] <;> omega

private theorem lastExponents78_single (p : Fin 5) (i : Fin 4) :
    Finsupp.single i 1 ∈ lastExponents78 p :=
  single_mem_box_78 (profLastBox p) taylorLength
    (show 1 ≤ (profLastBox p).b by fin_cases p <;> decide)
    (show 2 ≤ (profLastBox p).j by fin_cases p <;> decide)
    (show 1 ≤ (profLastBox p).t by fin_cases p <;> decide)
    (show 1 ≤ taylorLength by decide) i

private theorem cut_regular_78 {f : Row 3} (hf : Irreducible f) (hw : ¬ Whole f) :
    IsLeftRegular
      (Ideal.Quotient.mk (Ideal.span {genericRow f}) (genericRow (oldCut f))) := by
  let _ : Algebra (Polynomial Geom) GeometricX := genericCoeff.toAlgebra
  have _ : Module.IsTorsionFree (Polynomial Geom) GeometricX :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr genericCoeff_injective
  have _ : Module.Flat (Polynomial Geom) GeometricX := inferInstance
  have hbase : IsBaseChange (Row 3)
      (IsScalarTower.toAlgHom (Polynomial Geom) GeometricX (GeoRow 3)).toLinearMap :=
    Algebra.IsPushout.out
  have _ : Module.Flat (Row 3) (GeoRow 3) :=
    Module.Flat.isBaseChange (R := Polynomial Geom) (S := Row 3) (M := GeometricX)
      (N := GeoRow 3) hbase
  have _ : (Ideal.span {f} : Ideal (Row 3)).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have hc : oldCut f ∉ (Ideal.span {f} : Ideal (Row 3)) :=
    fun h => hw (Ideal.mem_span_singleton.mp h)
  have hseq : IsWeaklyRegular (Row 3) [f, oldCut f] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, quotient_regular_iff]
    exact ⟨fun _ _ h => mul_left_cancel₀ hf.ne_zero h,
      fun _ _ h => mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hc) h⟩
  have h := hseq.of_flat (S := GeoRow 3)
  change IsWeaklyRegular (GeoRow 3) [genericRow f, genericRow (oldCut f)] at h
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, quotient_regular_iff] at h
  exact h.2

private theorem retained_dimension_78 {f : Row 3} (hf : Irreducible f)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) :
    (affineHilbertPolynomial P).natDegree = 1 := by
  obtain ⟨hw, hret⟩ := mem_factorCurves78.mp hP
  have hmin := (Ideal.mem_retainedMinimalPrimes.mp hret).1
  let _ := hmin.isPrime
  let H : Ideal (GeoRow 3) := Ideal.span {genericRow f}
  let g := genericRow (oldCut f)
  have heq : oldCutIdeal f = H ⊔ Ideal.span {g} := by
    rw [← Ideal.span_union]; rfl
  have hHP : H ≤ P := le_sup_left.trans (heq ▸ hmin.le)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hHP
  let _ := hQ.isPrime
  have hgQ : g ∉ Q := by
    intro hg
    obtain ⟨a, ha, hga⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hQ hg
    have hga' : Ideal.Quotient.mk H g * Ideal.Quotient.mk H a = Ideal.Quotient.mk H g * 0 := by
      rw [← map_mul, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hga
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp (cut_regular_78 hf hw hga'))
  have hP' : P ∈ (Q ⊔ Ideal.span {g}).minimalPrimes := by
    have hle : H ⊔ Ideal.span {g} ≤ Q ⊔ Ideal.span {g} := sup_le_sup_right hQ.le _
    refine ⟨⟨hmin.isPrime, sup_le hQP (le_sup_right.trans (heq ▸ hmin.le))⟩, ?_⟩
    intro J hJ hJP
    exact hmin.2 ⟨hJ.1, heq.trans_le (hle.trans hJ.2)⟩ hJP
  have hF : genericRow f ≠ 0 :=
    fun h => hf.ne_zero (map_injective _ genericCoeff_injective (h.trans (map_zero _).symm))
  have hdQ := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hF hQ
  have hdP := principalCut_natDegree_affineHilbertPolynomial_add_one hgQ hP'
  rw [Nat.card_fin] at hdQ
  omega

private theorem section_curve_78 (p : Fin 5) {f : Row 3} (hf : Irreducible f)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) : IsSectionCurve78 p f P := by
  have hm := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2
  let _ := hm.1.isPrime
  obtain ⟨hprime, hdim⟩ := graph_dimension f P hm.2
  refine ⟨hprime.comap (lastMap78 p), ?_⟩
  unfold sectionIdeal78
  rw [natDegree_affineHilbertPolynomial_comap_of_surjective (lastMap78 p)
      (monomialMap_surjective (lastExponents78_single p)), hdim, retained_dimension_78 hf hP]

private theorem eval_factor_of_regular_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) {x : Fin 3 → GeometricX} (hx : x ∈ regularLocus f P) :
    eval x (genericRow f) = 0 :=
  hx.1 _ ((Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2).1.le
    (Ideal.subset_span (by simp)))

private theorem next_notMem_graphCurve_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) (T : LiftedChart78 p f) (hnext : genericRow (oldNext f) ∉ P) :
    T.next ∉ graphCurve f P := by
  intro hn
  have hm := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2
  let _ := hm.1.isPrime
  have hvanish : genericRow (separant f) * genericRow (oldNext f) ∈
      vanishingIdeal GeometricX (zeroLocus GeometricX P) := by
    intro x hx
    change eval x (_ * _) = 0
    rw [map_mul]
    by_cases hs : eval x (genericRow (separant f)) = 0
    · rw [hs, zero_mul]
    · have hr : x ∈ regularLocus f P := ⟨hx, hs⟩
      have he : eval (graphPoint f x) T.next = 0 := hn _ ⟨x, hr, rfl⟩
      rw [(eval_represents_iff T.next_represents (eval_factor_of_regular_78 hP hr) hs).mp he,
        mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus P] at hvanish
  exact (hm.1.isPrime.mem_or_mem hvanish).elim hm.2 hnext

private theorem points_le_sectionDegree_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) (hcurve : IsSectionCurve78 p f P) (T : LiftedChart78 p f)
    (hnext : genericRow (oldNext f) ∉ P) :
    (nextCutLocus f P).Finite ∧ ((nextCutLocus f P).ncard : ℚ) ≤ sectionDegree78 p f P := by
  let h : T.next ∈ restrictSupport GeometricX (lastExponents78 p) := T.next_box
  let l := monomialLift T.next h
  have hmap : (lastMap78 p) l = T.next := monomialMap_monomialLift _ _
  have hl : l ∉ sectionIdeal78 p f P := by
    intro hm
    change (lastMap78 p) l ∈ graphCurve f P at hm
    rw [hmap] at hm
    exact next_notMem_graphCurve_78 p hP T hnext hm
  let J := sectionIdeal78 p f P ⊔ Ideal.span {l}
  obtain ⟨hdim, hbound⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hcurve.1 hl (totalDegree_monomialLift_le_one _ _)
  change (affineHilbertPolynomial J).natDegree ≤ _ at hdim
  rw [hcurve.2] at hdim hbound
  have hzero : (affineHilbertPolynomial J).natDegree = 0 := Nat.eq_zero_of_le_zero hdim
  have hdeg : affineDegree J ≤ sectionDegree78 p f P := by
    rw [sectionDegree78, affineDegree_of_natDegree_eq_zero hzero, affineDegree, hcurve.2]
    simpa [J] using hbound
  obtain ⟨hfinite, hcard⟩ :=
    finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) J hzero
  let m := fun x => monomialPoint (lastExponents78 p) (graphPoint f x)
  have hinj : Function.Injective m :=
    (monomialPoint_injective (lastExponents78_single p)).comp (graphPoint_injective f)
  have hsubset : m '' nextCutLocus f P ⊆ zeroLocus GeometricX J := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    apply sup_le
    · apply mem_zeroLocus_iff_le_ker_aeval.mp
      apply (monomialPoint_mem_zeroLocus_comap_iff (lastExponents78_single p) _ _).mpr
      exact zeroLocus_vanishingIdeal_le _ ⟨x, hx.1, rfl⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, aeval_monomialPoint, hmap]
      exact (eval_represents_iff T.next_represents
        (eval_factor_of_regular_78 hP hx.1) hx.1.2).mpr hx.2
  refine ⟨(hfinite.subset hsubset).of_finite_image hinj.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsubset hfinite)).trans (hcard.trans hdeg)

private theorem deformation_bound_78 : K1_13_5_4_2_4.c1 :=
  K1_13_5_4_2_4_1.of_children K1_13_5_4_2_4_1_1.proof K1_13_5_4_2_4_1_2.proof

private theorem generic_degree_78 : K1_13_5_4_2_4.c2 :=
  K1_13_5_4_2_4_2.of_children K1_13_5_4_2_4_2_1.proof K1_13_5_4_2_4_2_2.proof
    (K1_13_5_4_2_4_2_3.of_children K1_13_5_4_2_4_2_3_1.proof K1_13_5_4_2_4_2_3_2.proof)

private theorem sparse_bound_78 (p : Fin 5)
    (F G E L : GeoRow 4) (hF : F ≠ 0) (hG : InLiftedBox G (profGraphBox p) 1)
    (hE : InLiftedBox E (profLiftedBox p (taylorLength + 1)) (taylorLength - 1))
    (hL : InLiftedBox L (profLastBox p) taylorLength) (points : Finset JetPoint)
    (hpoints : ∀ y ∈ points, pointIdeal y ∈ (fourCutIdeal F G E L).minimalPrimes) :
    (↑(∑ y ∈ points, (pointLength (fourCutIdeal F G E L) y).toNat) : ℝ) ≤
      lastMixedVolume78 p (downBody F) := by
  classical
  let A : Fin 4 → Finset Exponent :=
    ![downSupport F, capSupport (profGraphBox p) 1,
      capSupport (profLiftedBox p (taylorLength + 1)) (taylorLength - 1),
      capSupport (profLastBox p) taylorLength]
  let f : Fin 4 → GeoRow 4 := ![F, G, E, L]
  have hz : ∀ i, 0 ∈ A i := by
    intro i
    fin_cases i
    · obtain ⟨e, he⟩ := support_nonempty.mpr hF
      exact mem_downSupport.mpr ⟨e, he, fun _ => Nat.zero_le _⟩
    · exact zero_mem_capSupport _ _
    · exact zero_mem_capSupport _ _
    · exact zero_mem_capSupport _ _
  have hd : ∀ i, Downward (A i) := by
    intro i
    fin_cases i
    · exact downSupport_downward F
    · exact capSupport_downward _ _
    · exact capSupport_downward _ _
    · exact capSupport_downward _ _
  have hv (j : Fin 4) : ∃ i, Finsupp.single j 1 ∈ A i :=
    ⟨3, mem_capSupport.mpr (lastExponents78_single p j)⟩
  have hsup : ∀ i, (f i).support ⊆ A i := by
    intro i
    fin_cases i
    · exact fun a ha => mem_downSupport.mpr ⟨a, ha, le_rfl⟩
    · exact fun a ha => mem_capSupport.mpr (hG a ha)
    · exact fun a ha => mem_capSupport.mpr (hE a ha)
    · exact fun a ha => mem_capSupport.mpr (hL a ha)
  have hJ : cutIdeal f = fourCutIdeal F G E L := by
    unfold cutIdeal fourCutIdeal
    apply congrArg Ideal.span
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  obtain ⟨hfinite, hmv⟩ := mixed_eq_generic generic_degree_78 K1_13_5_4_2_4_3.proof A hz hd hv
  have hbound := deformation_bound_78 A hz hfinite f hsup points (by simpa only [hJ] using hpoints)
  have hbodies : (fun i => latticeBody (A i)) =
      ![downBody F, capBody (profGraphBox p) 1,
        capBody (profLiftedBox p (taylorLength + 1)) (taylorLength - 1),
        capBody (profLastBox p) taylorLength] := by
    funext i
    fin_cases i
    · exact latticeBody_downSupport F
    · exact latticeBody_capSupport _ _ (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    · exact latticeBody_capSupport _ _ (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    · exact latticeBody_capSupport _ _ (by fin_cases p <;> decide) (by fin_cases p <;> decide)
  simpa only [hJ, hmv, hbodies, lastMixedVolume78] using (Nat.cast_le (α := ℝ)).mpr hbound

private theorem separator_box_78 (p : Fin 5) {f : Row 3}
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t) :
    InLiftedBox (liftRow (genericRow (separant f)))
      ⟨(profLowBox p).b, (profLowBox p).j - 2, (profLowBox p).t - 1⟩ 0 := by
  classical
  intro a ha
  rw [liftRow, support_rename_of_injective (Fin.castSucc_injective 3)] at ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
  have hs : b ∈ (separant f).support := support_map_subset _ _ hb'
  let m : Fin 3 →₀ ℕ := b + Finsupp.single 2 1
  have hm : m ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, separant, coeff_pderiv] at hs
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have hb₀ : m.degree ≤ (profLowBox p).b := (le_totalDegree hm).trans hb
  have hj₀ : (m.sum fun j a => j.val * a) ≤ (profLowBox p).j := (Finset.le_sup hm).trans hj
  have ht₀ : m 2 ≤ (profLowBox p).t := (monomial_le_degreeOf 2 hm).trans ht
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hb₀
  rw [Finsupp.sum_fintype _ _ (fun j => mul_zero j.val), Fin.sum_univ_three] at hj₀
  have h0 : Finsupp.mapDomain Fin.castSucc b 0 = b 0 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 0
  have h1 : Finsupp.mapDomain Fin.castSucc b 1 = b 1 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 1
  have h2 : Finsupp.mapDomain Fin.castSucc b 2 = b 2 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 2
  have h3 : Finsupp.mapDomain Fin.castSucc b 3 = 0 :=
    Finsupp.mapDomain_of_notMem_range b _ (fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj)
  simp only [h0, h1, h2, h3, le_refl, and_true]
  simp [m, Finsupp.add_apply] at hb₀ hj₀ ht₀
  omega

private theorem pow_separator_box_78 (p : Fin 5) {f : Row 3}
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t) (r : ℕ) :
    InLiftedBox (liftRow (genericRow (separant f)) ^ r)
      ⟨(profLowBox p).b * r, ((profLowBox p).j - 2) * r, ((profLowBox p).t - 1) * r⟩ 0 := by
  classical
  induction r with
  | zero =>
    simp only [pow_zero, InLiftedBox, support_one, Finset.mem_singleton]
    rintro a rfl
    simp
  | succ r ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb', c, hc', rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
    have ⟨hb₀, hb₁, hb₂, hb₃⟩ := ih b hb'
    have ⟨hc₀, hc₁, hc₂, hc₃⟩ := separator_box_78 p hb hj ht c hc'
    simp only [Finsupp.add_apply, Nat.mul_succ] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem coefficient_image_degree_78 (p : Fin 5) {f : Row 3}
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t)
    (P : Ideal (GeoRow 3)) (T : LiftedChart78 p f)
    (hcurve : IsSectionCurve78 p f P) (hone : 1 ≤ sectionDegree78 p f P) :
    ∃ Q : CoefficientIdeal, Q.IsPrime ∧ (affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      affineDegree Q ≤ sectionDegree78 p f P ∧
      ∀ y ∈ regularLocus f P, reconstruct f T.numerator y ∈ zeroLocus GeometricX Q := by
  let A := monomialPoint (lastExponents78 p) '' graphLocus f P
  have hA : sectionIdeal78 p f P = vanishingIdeal GeometricX A := by
    ext q
    constructor
    · intro hq
      rintro _ ⟨z, hz, rfl⟩
      rw [aeval_monomialPoint]
      exact hq z hz
    · intro hq z hz
      have he := hq _ ⟨z, hz, rfl⟩
      rwa [aeval_monomialPoint] at he
  obtain ⟨D, hD_eq⟩ : ∃ D : GeoRow 4,
      D = liftRow (genericRow (separant f)) ^ (taylorLength - 4) := ⟨_, rfl⟩
  have hD : D ∈ restrictSupport GeometricX (lastExponents78 p) := by
    have hbox : InLiftedBox D
        ⟨(profLowBox p).b * (taylorLength - 4), ((profLowBox p).j - 2) * (taylorLength - 4),
          ((profLowBox p).t - 1) * (taylorLength - 4)⟩ 0 := by
      rw [hD_eq]
      exact pow_separator_box_78 p hb hj ht (taylorLength - 4)
    change InLiftedBox D (profLastBox p) taylorLength
    exact box_mono (by fin_cases p <;> decide) (by fin_cases p <;> decide)
      (by fin_cases p <;> decide) (Nat.zero_le _) hbox
  have hN (j : Fin taylorLength) : T.numerator j ∈ restrictSupport GeometricX (lastExponents78 p) := by
    change InLiftedBox (T.numerator j) (profLastBox p) taylorLength
    exact box_mono (by fin_cases p <;> decide) (by fin_cases p <;> decide)
      (by fin_cases p <;> decide) (Nat.sub_le _ _) (T.coefficient_box j)
  let d := monomialLift D hD
  let ν (j : Fin taylorLength) := monomialLift (T.numerator j) (hN j)
  have hdeval (z : JetPoint) : eval (monomialPoint (lastExponents78 p) z) d = eval z D := by
    have hmap : (lastMap78 p) d = D := monomialMap_monomialLift D hD
    simpa only [aeval_eq_eval, hmap] using aeval_monomialPoint z d
  have hνeval (z : JetPoint) (j : Fin taylorLength) :
      eval (monomialPoint (lastExponents78 p) z) (ν j) = eval z (T.numerator j) := by
    have hmap : (lastMap78 p) (ν j) = T.numerator j := monomialMap_monomialLift _ _
    simpa only [aeval_eq_eval, hmap] using aeval_monomialPoint z (ν j)
  have hden (z) (hz : z ∈ A) : eval z d ≠ 0 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
    rw [hdeval, hD_eq, map_pow, eval_liftRow_graphPoint]
    exact pow_ne_zero _ hx.2
  obtain ⟨Q, hp, hd, hbd, hz⟩ := ratio_image_degree A _ hA hcurve.1 hcurve.2 hone d ν
    (totalDegree_monomialLift_le_one _ _) (fun j => totalDegree_monomialLift_le_one _ _) hden
  refine ⟨Q, hp, hd, hbd, fun x hx => ?_⟩
  have hz' := hz (monomialPoint (lastExponents78 p) (graphPoint f x)) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  unfold reconstruct
  simpa only [hνeval, hdeval, hD_eq, map_pow, eval_liftRow_graphPoint] using hz'

-- Generic hyperplane section existence (`GenericSection78`)
private abbrev EmbeddedPoint78 (p : Fin 5) := (lastExponents78 p) → GeometricX

private def jetOfEmbedded78 (p : Fin 5) (z : EmbeddedPoint78 p) : JetPoint :=
  fun i => z ⟨Finsupp.single i 1, lastExponents78_single p i⟩

private theorem jetOf_monomialPoint_78 (p : Fin 5) (y : JetPoint) :
    jetOfEmbedded78 p (monomialPoint (lastExponents78 p) y) = y :=
  funext fun i => monomialPoint_single y (lastExponents78_single p i)

private theorem monomialPoint_jetOf_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    {z : EmbeddedPoint78 p} (hz : z ∈ zeroLocus GeometricX (sectionIdeal78 p f P)) :
    monomialPoint (lastExponents78 p) (jetOfEmbedded78 p z) = z := by
  obtain ⟨y, hy⟩ := exists_monomialPoint_eq_of_mem_zeroLocus_ker (lastExponents78_single p)
    (zeroLocus_anti_mono (show RingHom.ker (lastMap78 p) ≤ sectionIdeal78 p f P from
      fun q hq => show (lastMap78 p) q ∈ graphCurve f P from
        (RingHom.mem_ker.mp hq).symm ▸ (graphCurve f P).zero_mem) hz)
  rw [← hy, jetOf_monomialPoint_78]

private theorem jetOf_mem_closure_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    {z : EmbeddedPoint78 p} (hz : z ∈ zeroLocus GeometricX (sectionIdeal78 p f P)) :
    jetOfEmbedded78 p z ∈ zeroLocus GeometricX (graphCurve f P) := by
  apply (monomialPoint_mem_zeroLocus_comap_iff (lastExponents78_single p) _ _).mp
  rw [monomialPoint_jetOf_78 p hz]
  exact hz

private theorem retained_78 {f : Row 3} {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) :
    P ∈ (oldCutIdeal f).minimalPrimes ∧ genericRow (separant f) ∉ P :=
  Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2

private theorem lift_mem_graphCurve_iff_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) (g : GeoRow 3) :
    liftRow g ∈ graphCurve f P ↔ g ∈ P := by
  let _ : P.IsPrime := (retained_78 hP).1.isPrime
  change g ∈ (graphCurve f P).comap (rename Fin.castSucc).toRingHom ↔ g ∈ P
  rw [graphCurve_comap (retained_78 hP).2]

private theorem mem_graphLocus_of_mem_closure_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) {y : JetPoint}
    (hy : y ∈ zeroLocus GeometricX (graphCurve f P))
    (hs : eval y (liftRow (genericRow (separant f))) ≠ 0) :
    y ∈ graphLocus f P := by
  let x : Fin 3 → GeometricX := y ∘ Fin.castSucc
  have hs' : eval x (genericRow (separant f)) ≠ 0 := by
    simpa only [liftRow, eval_rename, x] using hs
  have hx : x ∈ regularLocus f P := by
    refine ⟨fun g hg => ?_, hs'⟩
    have h := hy (liftRow g) ((lift_mem_graphCurve_iff_78 hP g).mpr hg)
    simpa only [aeval_eq_eval, liftRow, eval_rename, x] using h
  have hvan : graph f ∈ graphCurve f P := by
    rintro _ ⟨w, hw, rfl⟩
    exact eval_graph_graphPoint hw.2
  have h := hy (graph f) hvan
  simp only [aeval_eq_eval, graph, map_add, map_mul, map_ofNat, eval_X, liftRow,
    eval_rename] at h
  change eval x (genericRow (lowerTangent f)) +
    3 * y 3 * eval x (genericRow (separant f)) = 0 at h
  refine ⟨x, hx, ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.snoc_castSucc _ _ j) i
  rw [graphPoint, Fin.snoc_last, div_eq_iff (mul_ne_zero K1_13_5_4_2.three_ne_zero hs')]
  change -eval x (genericRow (lowerTangent f)) =
    y 3 * (3 * eval x (genericRow (separant f)))
  linear_combination -h

private theorem finite_cut_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : IsSectionCurve78 p f P) {g : GeoRow 4} (hg : g ∉ graphCurve f P) :
    {z | z ∈ zeroLocus GeometricX (sectionIdeal78 p f P) ∧
      eval (jetOfEmbedded78 p z) g = 0}.Finite := by
  obtain ⟨G, hG⟩ := monomialMap_surjective (lastExponents78_single p) g
  have hnot : G ∉ sectionIdeal78 p f P := by
    change (lastMap78 p) G ∉ graphCurve f P
    rwa [hG]
  obtain ⟨hdim, _⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hP.1 hnot (b := G.totalDegree) le_rfl
  rw [hP.2] at hdim
  have hn := Nat.eq_zero_of_le_zero hdim
  refine ((finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) _ hn).1).subset ?_
  intro z hz
  apply mem_zeroLocus_sup_span_singleton_iff.mpr
  refine ⟨hz.1, ?_⟩
  rw [← monomialPoint_jetOf_78 p hz.1, aeval_monomialPoint, hG, aeval_eq_eval]
  exact hz.2

private theorem exists_excluded_points_78 (p : Fin 5) {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves78 f) (hC : IsSectionCurve78 p f P) :
    ∃ B : Finset (EmbeddedPoint78 p),
      ∀ z ∈ zeroLocus GeometricX (sectionIdeal78 p f P), z ∉ B →
        jetOfEmbedded78 p z ∈ graphLocus f P ∧
        ∀ Q ∈ factorCurves78 f, P ≠ Q → jetOfEmbedded78 p z ∉ graphLocus f Q := by
  classical
  have hfinB : {z | z ∈ zeroLocus GeometricX (sectionIdeal78 p f P) ∧
      jetOfEmbedded78 p z ∉ graphLocus f P}.Finite := by
    have hsep : liftRow (genericRow (separant f)) ∉ graphCurve f P :=
      fun h => (retained_78 hP).2 ((lift_mem_graphCurve_iff_78 hP _).mp h)
    refine (finite_cut_78 p hC hsep).subset ?_
    intro z hz
    exact ⟨hz.1, not_ne_iff.mp fun hs =>
      hz.2 (mem_graphLocus_of_mem_closure_78 hP (jetOf_mem_closure_78 p hz.1) hs)⟩
  have hfinO : ∀ Q ∈ factorCurves78 f, P ≠ Q →
      {z | z ∈ zeroLocus GeometricX (sectionIdeal78 p f P) ∧
        jetOfEmbedded78 p z ∈ graphLocus f Q}.Finite := by
    intro Q hQ hne
    have h : ¬ Q ≤ P :=
      Ideal.not_le_of_mem_minimalPrimes (retained_78 hQ).1 (retained_78 hP).1 hne.symm
    obtain ⟨g, hgQ, hgP⟩ : ∃ g, g ∈ Q ∧ g ∉ P := by by_contra! hbad; exact h hbad
    refine (finite_cut_78 p hC (fun hg => hgP ((lift_mem_graphCurve_iff_78 hP _).mp hg))).subset ?_
    intro z hz
    refine ⟨hz.1, ?_⟩
    obtain ⟨x, hx, he⟩ := hz.2
    rw [← he, eval_liftRow_graphPoint]
    exact hx.1 g hgQ
  let boundary := hfinB.toFinset
  let overlap (Q : (factorCurves78 f).erase P) :=
    (hfinO Q.val (Finset.mem_of_mem_erase Q.property)
      (Finset.ne_of_mem_erase Q.property).symm).toFinset
  refine ⟨boundary ∪ Finset.univ.biUnion overlap, ?_⟩
  intro z hz hB
  constructor
  · by_contra hn
    exact hB (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hz, hn⟩))
  · intro Q hQ hne hmeet
    let q : (factorCurves78 f).erase P := ⟨Q, Finset.mem_erase.mpr ⟨hne.symm, hQ⟩⟩
    exact hB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr ⟨hz, hmeet⟩⟩))

private theorem hyperplane_support_78 (p : Fin 5) (a : EmbeddedPoint78 p) (t : GeometricX) :
    InLiftedBox ((lastMap78 p) (linearForm a - MvPolynomial.C t)) (profLastBox p) taylorLength := by
  have hz : (0 : Fin 4 →₀ ℕ) ∈ lastExponents78 p := by
    change 0 + 0 + 0 ≤ (profLastBox p).b ∧ 0 + 2 * 0 ≤ (profLastBox p).j ∧
      0 ≤ (profLastBox p).t ∧ 0 ≤ taylorLength
    simp
  have h := monomialMap_mem_restrictSupport_nsmul hz (totalDegree_hyperplane_le_one a t)
  rw [one_nsmul] at h
  exact h

private theorem genericSection_exists_78 (p : Fin 5) (f : Row 3)
    (hC : ∀ P ∈ factorCurves78 f, IsSectionCurve78 p f P) :
    Nonempty (GenericSection78 p f) := by
  classical
  have h1 := K1_13_5_4_2_2_1.proof
  have h2 := K1_13_5_4_2_2_2.proof
  have h3 := K1_13_5_4_2_2_3.proof
  let I (P : factorCurves78 f) := sectionIdeal78 p f P.val
  obtain ⟨degreeBad, hdegreeBad⟩ := Classical.skolem.mp fun P : factorCurves78 f =>
    h1 GeometricX (lastExponents78 p) (I P) (hC P.val P.property).1 (hC P.val P.property).2
  obtain ⟨separationBad, hseparationBad⟩ := Classical.skolem.mp fun P : factorCurves78 f =>
    h2 GeometricX (lastExponents78 p) (I P) (hC P.val P.property).1 (hC P.val P.property).2
  let bad := Finset.univ.biUnion fun P => insert (separationBad P) (degreeBad P)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun V : bad => V.val) (by
      intro V
      obtain ⟨P, _, hV⟩ := Finset.mem_biUnion.mp V.property
      rcases Finset.mem_insert.mp hV with h | h
      · rw [h]; exact (hseparationBad P).1
      · exact (hdegreeBad P).1 _ h)
  have havoid (P : factorCurves78 f) (V : Submodule GeometricX (EmbeddedPoint78 p))
      (hV : V ∈ insert (separationBad P) (degreeBad P)) : a ∉ V :=
    ha ⟨V, Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, hV⟩⟩
  have hdegree (P : factorCurves78 f) :=
    (hdegreeBad P).2 a (fun V hV => havoid P V (Finset.mem_insert_of_mem hV))
  obtain ⟨valueBad, hvalueBad⟩ := Classical.skolem.mp fun P : factorCurves78 f =>
    h3 GeometricX (lastExponents78 p) (I P) (hC P.val P.property).1 a (hdegree P).1
      ((hseparationBad P).2 a (havoid P _ (Finset.mem_insert_self _ _)))
  obtain ⟨pointsBad, hpointsBad⟩ := Classical.skolem.mp fun P : factorCurves78 f =>
    exists_excluded_points_78 p P.property (hC P.val P.property)
  let value (z : EmbeddedPoint78 p) := aeval z (linearForm a)
  let excludedValues := Finset.univ.biUnion fun P => valueBad P ∪ (pointsBad P).image value
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset excludedValues
  have hmiss (P : factorCurves78 f) : t ∉ valueBad P ∪ (pointsBad P).image value :=
    fun h => ht (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, h⟩)
  let L := linearForm a - MvPolynomial.C t
  let J (P : Ideal (GeoRow 3)) := fiberIdeal (sectionIdeal78 p f P) a t
  have hcut (P) (hP : P ∈ factorCurves78 f) :
      (affineHilbertPolynomial (J P)).natDegree = 0 ∧
        affineDegree (J P) = sectionDegree78 p f P :=
    (hdegree ⟨P, hP⟩).2 t
  have hproper (P) (hP : P ∈ factorCurves78 f) : (lastMap78 p) L ∉ graphCurve f P := by
    intro hmem
    have hL : L ∈ sectionIdeal78 p f P := hmem
    have heq : J P = sectionIdeal78 p f P :=
      sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hL)
    have hz := (hcut P hP).1
    rw [heq, (hC P hP).2] at hz
    omega
  have hfinite (P) (hP : P ∈ factorCurves78 f) : (zeroLocus GeometricX (J P)).Finite :=
    (finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) _ (hcut P hP).1).1
  let points (P : Ideal (GeoRow 3)) : Finset JetPoint :=
    if hP : P ∈ factorCurves78 f then (hfinite P hP).toFinset.image (jetOfEmbedded78 p) else ∅
  have hg (P) (hP : P ∈ factorCurves78 f) {z : EmbeddedPoint78 p}
      (hz : z ∈ zeroLocus GeometricX (J P)) :
      jetOfEmbedded78 p z ∈ graphLocus f P ∧
      (∀ Q ∈ factorCurves78 f, P ≠ Q → jetOfEmbedded78 p z ∉ graphLocus f Q) := by
    obtain ⟨hzC, hval⟩ := zeroLocus_fiber_iff.mp hz
    refine hpointsBad ⟨P, hP⟩ z hzC ?_
    intro hB
    exact hmiss ⟨P, hP⟩ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hB, hval⟩))
  have hpoint (P) (hP : P ∈ factorCurves78 f) (y : JetPoint) (hy : y ∈ points P) :
      ∃ z ∈ zeroLocus GeometricX (J P), jetOfEmbedded78 p z = y := by
    simp only [points, dite_eq_left hP] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨z, (Set.Finite.mem_toFinset _).mp hz, rfl⟩
  refine ⟨⟨(lastMap78 p) L, hyperplane_support_78 p a t, points, ?_, hproper, ?_, ?_⟩⟩
  · intro P hP
    have hrad := hvalueBad ⟨P, hP⟩ t (fun ht' => hmiss ⟨P, hP⟩ (Finset.mem_union_left _ ht'))
    have hinj : Set.InjOn (jetOfEmbedded78 p) (zeroLocus GeometricX (J P)) := by
      intro x hx y hy hxy
      rw [← monomialPoint_jetOf_78 p (zeroLocus_fiber_iff.mp hx).1,
        ← monomialPoint_jetOf_78 p (zeroLocus_fiber_iff.mp hy).1, hxy]
    simp only [points, dite_eq_left hP]
    rw [Finset.card_image_of_injOn (by simpa using hinj),
      ← Set.ncard_eq_toFinset_card _ (hfinite P hP)]
    exact (ncard_eq_affineDegree_of_radical (J P) (hcut P hP).1 hrad).trans (hcut P hP).2
  · intro P hP y hy
    obtain ⟨z, hz, rfl⟩ := hpoint P hP y hy
    have hzC := (zeroLocus_fiber_iff.mp hz).1
    refine ⟨(hg P hP hz).1, ?_⟩
    have hev := (mem_zeroLocus_sup_span_singleton_iff.mp hz).2
    rw [← monomialPoint_jetOf_78 p hzC, aeval_monomialPoint, aeval_eq_eval] at hev
    exact hev
  · intro P hP Q hQ hne y hy
    obtain ⟨z, hz, rfl⟩ := hpoint P hP y hy
    exact (hg P hP hz).2 Q hQ hne

-- Local length comparison (`point_isolated_78`, `local_length_78`)
private def threeCut78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) : Ideal (GeoRow 4) :=
  graphIdeal f ⊔ Ideal.span {T.cut}

private abbrev OldOpen78 (f : Row 3) := OpenRing (oldCutIdeal f) (sep f)
private abbrev GraphOpen78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :=
  OpenRing (threeCut78 p f T) (liftedSep f)
private abbrev oldMap78 (f : Row 3) := onOpen (oldCutIdeal f) (sep f)
private abbrev graphMap78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :=
  onOpen (threeCut78 p f T) (liftedSep f)

private def newJet78 (f : Row 3) : OldOpen78 f :=
  -oldMap78 f (genericRow (lowerTangent f)) *
    ↑(((three_isUnit ((oldMap78 f).comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit⁻¹)

private theorem newJet78_eq (f : Row 3) :
    oldMap78 f (genericRow (lowerTangent f)) + 3 * newJet78 f * oldMap78 f (sep f) = 0 := by
  let a := oldMap78 f (genericRow (lowerTangent f))
  let s := oldMap78 f (sep f)
  let u := ((three_isUnit ((oldMap78 f).comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit
  have hu : (u : OldOpen78 f) = 3 * s := IsUnit.unit_spec _
  change a + 3 * (-a * (↑u⁻¹ : OldOpen78 f)) * s = 0
  calc
    _ = a + -a * ((↑u⁻¹ : OldOpen78 f) * (u : OldOpen78 f)) := by rw [hu]; ring
    _ = 0 := by simp

private def substitute78 (f : Row 3) : GeoRow 4 →+* OldOpen78 f :=
  eval₂Hom ((oldMap78 f).comp C) (Fin.snoc (fun i => oldMap78 f (MvPolynomial.X i)) (newJet78 f))

@[simp] private theorem substitute78_lift (f : Row 3) (q : GeoRow 3) :
    substitute78 f (liftRow q) = oldMap78 f q := by
  rw [substitute78, liftRow, eval₂Hom_rename, Fin.snoc_comp_castSucc]
  have h : eval₂Hom ((oldMap78 f).comp C) (fun i : Fin 3 => oldMap78 f (MvPolynomial.X i)) = oldMap78 f := by
    apply MvPolynomial.ringHom_ext <;> simp
  rw [h]

private theorem substitute78_last (f : Row 3) :
    substitute78 f (MvPolynomial.X (Fin.last 3)) = newJet78 f := by
  rw [substitute78, eval₂Hom_X']; exact Fin.snoc_last _ _

private theorem substitute78_graph (f : Row 3) : substitute78 f (graph f) = 0 := by
  rw [graph, map_add, map_mul, map_mul, map_ofNat, substitute78_lift, substitute78_lift,
    show (3 : Fin 4) = Fin.last 3 from rfl, substitute78_last]
  exact newJet78_eq f

private theorem substitute78_kills (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :
    threeCut78 p f T ≤ RingHom.ker (substitute78 f) := by
  have hG : graphIdeal f ≤ RingHom.ker (substitute78 f) := by
    rw [graphIdeal, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.mem_ker]
    refine ⟨?_, substitute78_graph f⟩
    rw [substitute78_lift]
    exact onOpen_kills (Ideal.subset_span (by simp))
  have hs : IsUnit (substitute78 f (liftedSep f)) := by
    rw [substitute78_lift]; exact onOpen_isUnit _ _
  refine sup_le hG ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
  apply (represents_vanish T.cut_represents _ hG hs).mpr
  rw [substitute78_lift]
  exact onOpen_kills (Ideal.subset_span (by simp))

private def graphToOld78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :
    GraphOpen78 p f T →+* OldOpen78 f :=
  openLift _ _ (substitute78 f) (substitute78_kills p f T)
    (by rw [substitute78_lift]; exact onOpen_isUnit _ _)

private theorem oldToGraph78_kills (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :
    oldCutIdeal f ≤ RingHom.ker ((graphMap78 p f T).comp (rename Fin.castSucc).toRingHom) := by
  let b := (graphMap78 p f T).comp (rename Fin.castSucc).toRingHom
  have hG : graphIdeal f ≤ RingHom.ker (graphMap78 p f T) := fun u hu =>
    RingHom.mem_ker.mpr (onOpen_kills (show u ∈ threeCut78 p f T from Ideal.mem_sup_left hu))
  change oldCutIdeal f ≤ RingHom.ker b
  rw [oldCutIdeal, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  refine ⟨hG (show liftRow (genericRow f) ∈ graphIdeal f from Ideal.subset_span (by simp)),
    RingHom.mem_ker.mpr ?_⟩
  exact (represents_vanish T.cut_represents _ hG (onOpen_isUnit _ _)).mp
    (onOpen_kills (show T.cut ∈ threeCut78 p f T from
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))

private def oldToGraph78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :
    OldOpen78 f →+* GraphOpen78 p f T :=
  openLift _ _ ((graphMap78 p f T).comp (rename Fin.castSucc).toRingHom)
    (oldToGraph78_kills p f T) (onOpen_isUnit (threeCut78 p f T) (liftedSep f))

private theorem graphToOld78_on (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) (b : GeoRow 4) :
    graphToOld78 p f T (graphMap78 p f T b) = substitute78 f b :=
  openLift_onOpen (threeCut78 p f T) (liftedSep f) (substitute78 f) (substitute78_kills p f T)
    (by rw [substitute78_lift]; exact onOpen_isUnit _ _) b

private theorem oldToGraph78_on (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) (a : GeoRow 3) :
    oldToGraph78 p f T (oldMap78 f a) = graphMap78 p f T (liftRow a) :=
  openLift_onOpen (oldCutIdeal f) (sep f)
    ((graphMap78 p f T).comp (rename Fin.castSucc).toRingHom)
    (oldToGraph78_kills p f T) (onOpen_isUnit (threeCut78 p f T) (liftedSep f)) a

private def graphEquiv78 (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) :
    OldOpen78 f ≃+* GraphOpen78 p f T := by
  refine RingEquiv.ofRingHom (oldToGraph78 p f T) (graphToOld78 p f T) ?_ ?_
  · apply onOpen_hom_ext
    have hcomp : (graphToOld78 p f T).comp (graphMap78 p f T) = substitute78 f :=
      RingHom.ext (graphToOld78_on p f T)
    rw [RingHom.comp_assoc, RingHom.id_comp, hcomp]
    apply MvPolynomial.ringHom_ext
    · intro c; simp [substitute78, liftRow, oldToGraph78_on]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hG : graphMap78 p f T (graph f) = 0 :=
          onOpen_kills (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        have he := DFunLike.congr_arg (oldToGraph78 p f T) (newJet78_eq f)
        rw [map_add, map_mul, map_mul, map_ofNat, map_zero, oldToGraph78_on, oldToGraph78_on] at he
        have h := graph_coord_unique f (graphMap78 p f T) (onOpen_isUnit _ _) hG he
        rw [RingHom.comp_apply, substitute78_last]
        exact h.symm
      · simp [substitute78, liftRow, oldToGraph78_on]
  · apply onOpen_hom_ext
    apply RingHom.ext
    intro a
    change graphToOld78 p f T (oldToGraph78 p f T (oldMap78 f a)) = oldMap78 f a
    rw [oldToGraph78_on, graphToOld78_on, substitute78_lift]

private theorem graphEquiv78_on (p : Fin 5) (f : Row 3) (T : LiftedChart78 p f) (a : GeoRow 3) :
    graphEquiv78 p f T (oldMap78 f a) = graphMap78 p f T (liftRow a) :=
  oldToGraph78_on p f T a

private theorem threeCut78_le_graphCurve (p : Fin 5) {f : Row 3} (T : LiftedChart78 p f)
    {P : Ideal (GeoRow 3)} (hP : oldCutIdeal f ≤ P) :
    threeCut78 p f T ≤ graphCurve f P := by
  have hf (x : Fin 3 → GeometricX) (hx : x ∈ regularLocus f P) : eval x (genericRow f) = 0 :=
    hx.1 _ (hP (Ideal.subset_span (by simp)))
  apply sup_le
  · apply Ideal.span_le.mpr
    intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · simpa only [aeval_eq_eval, eval_liftRow_graphPoint] using hf x hx
    · exact eval_graph_graphPoint hx.2
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (eval_represents_iff T.cut_represents (hf x hx) hx.2).mpr
      (hx.1 _ (hP (Ideal.subset_span (by simp))))

private theorem prime_of_chart_78 (p : Fin 5) {f : Row 3} (T : LiftedChart78 p f)
    (Q : Ideal (GeoRow 4)) [Q.IsPrime] (hcut : threeCut78 p f T ≤ Q) (hsep : liftedSep f ∉ Q) :
    let P := Q.comap (rename Fin.castSucc).toRingHom
    oldCutIdeal f ≤ P ∧ graphCurve f P = Q := by
  let P := Q.comap (rename Fin.castSucc).toRingHom
  let _ : P.IsPrime := Ideal.comap_isPrime _ Q
  let F := FractionRing (GeoRow 4 ⧸ Q)
  let q : GeoRow 4 →+* F := (algebraMap (GeoRow 4 ⧸ Q) F).comp (Ideal.Quotient.mk Q)
  have hq (b : GeoRow 4) : q b = 0 ↔ b ∈ Q := by
    change algebraMap (GeoRow 4 ⧸ Q) F (Ideal.Quotient.mk Q b) = 0 ↔ b ∈ Q
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsq : q (liftedSep f) ≠ 0 := fun h => hsep ((hq _).mp h)
  let qOpen := openLift (threeCut78 p f T) (liftedSep f) q
    (fun b hb => RingHom.mem_ker.mpr ((hq b).mpr (hcut hb))) (isUnit_iff_ne_zero.mpr hsq)
  have hqOpen (b : GeoRow 4) : qOpen (graphMap78 p f T b) = q b := openLift_onOpen _ _ _ _ _ b
  have hP : oldCutIdeal f ≤ P := by
    intro a ha
    change liftRow a ∈ Q
    apply (hq _).mp
    rw [← hqOpen, ← graphEquiv78_on, onOpen_kills ha, map_zero, map_zero]
  refine ⟨hP, ?_⟩
  apply SetLike.ext
  intro b
  let e := graphEquiv78 p f T
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj
    (Ideal.Quotient.mk (oldCutIdeal f) (sep f)) (e.symm (graphMap78 p f T b))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  change e.symm (graphMap78 p f T b) * oldMap78 f (sep f) ^ n = oldMap78 f a at hc
  have hab : graphMap78 p f T b * graphMap78 p f T (liftedSep f) ^ n =
      graphMap78 p f T (liftRow a) := by
    simpa only [e, map_mul, map_pow, RingEquiv.apply_symm_apply, graphEquiv78_on] using congrArg e hc
  have hfrac := congrArg qOpen hab
  simp only [map_mul, map_pow, hqOpen] at hfrac
  have hQmem : b ∈ Q ↔ a ∈ P := by
    change b ∈ Q ↔ liftRow a ∈ Q
    rw [← hq b, ← hq (liftRow a), ← hfrac, mul_eq_zero]
    simp only [pow_ne_zero n hsq, or_false]
  have hpoint (x : Fin 3 → GeometricX) (hx : x ∈ regularLocus f P) :
      eval (graphPoint f x) b * eval x (sep f) ^ n = eval x a := by
    have hs : eval (graphPoint f x) (liftedSep f) ≠ 0 := by
      rw [eval_liftRow_graphPoint]; exact hx.2
    have hkill : threeCut78 p f T ≤ RingHom.ker (eval (graphPoint f x)) := fun g hg =>
      RingHom.mem_ker.mpr (threeCut78_le_graphCurve p T hP hg _ ⟨x, hx, rfl⟩)
    let w := openLift (threeCut78 p f T) (liftedSep f) (eval (graphPoint f x)) hkill
      (isUnit_iff_ne_zero.mpr hs)
    have hw (g : GeoRow 4) : w (graphMap78 p f T g) = eval (graphPoint f x) g :=
      openLift_onOpen _ _ _ _ _ g
    simpa only [map_mul, map_pow, hw, eval_liftRow_graphPoint] using congrArg w hab
  rw [hQmem, mem_iff_vanishes_regular (show sep f ∉ P from hsep)]
  constructor
  · intro hb x hx
    have hz : eval (graphPoint f x) b = 0 := hb _ ⟨x, hx, rfl⟩
    rw [← hpoint x hx, hz, zero_mul]
  · intro ha y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (mul_eq_zero.mp ((hpoint x hx).trans (ha x hx))).resolve_right (pow_ne_zero n hx.2)

private theorem chart_colength_78 (p : Fin 5) {f : Row 3} (T : LiftedChart78 p f)
    (P : Ideal (GeoRow 3)) (Q : Ideal (GeoRow 4)) [P.IsPrime] [Q.IsPrime]
    (hQ : threeCut78 p f T ≤ Q) (hsQ : liftedSep f ∉ Q)
    (hQP : Q.comap (rename Fin.castSucc).toRingHom = P) :
    let A := Localization.AtPrime P
    let B := Localization.AtPrime Q
    Module.length A (A ⧸ (oldCutIdeal f).map (algebraMap (GeoRow 3) A)) =
      Module.length B (B ⧸ (threeCut78 p f T).map (algebraMap (GeoRow 4) B)) := by
  obtain ⟨q, hprime, hq⟩ := exists_open_prime hQ hsQ
  let _ : q.IsPrime := hprime
  let e := graphEquiv78 p f T
  let r := q.comap e.toRingHom
  let _ : r.IsPrime := Ideal.comap_isPrime _ q
  have hr : r.comap (oldMap78 f) = P := by
    ext b
    change graphEquiv78 p f T (oldMap78 f b) ∈ q ↔ b ∈ P
    rw [graphEquiv78_on]
    change liftRow b ∈ q.comap (graphMap78 p f T) ↔ b ∈ P
    rw [hq]
    change b ∈ Q.comap (rename Fin.castSucc).toRingHom ↔ b ∈ P
    rw [hQP]
  exact colength_eq_of_quotient_equiv
    ((openAtPrimeEquivQuotient r hr).symm.trans
      ((Localization.localRingEquiv r q e rfl).trans (openAtPrimeEquivQuotient q hq)))

private theorem graph_is_curve_78 {f : Row 3} (hf : Irreducible f)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) :
    (graphCurve f P).IsPrime ∧ (affineHilbertPolynomial (graphCurve f P)).natDegree = 1 := by
  obtain ⟨hm, hs⟩ := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2
  let _ : P.IsPrime := hm.isPrime
  obtain ⟨hp, hdim⟩ := graph_dimension f P hs
  exact ⟨hp, hdim.trans (retained_dimension_78 hf hP)⟩

private theorem local_length_78 (p : Fin 5) {f : Row 3} (hf : Irreducible f)
    (T : LiftedChart78 p f) {L : GeoRow 4} (hL : ∀ P ∈ factorCurves78 f, L ∉ graphCurve f P)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) {y : JetPoint}
    (hy : y ∈ graphLocus f P) (hLy : eval y L = 0) :
    let J := fourCutIdeal (liftRow (genericRow f)) (graph f) T.cut L
    pointIdeal y ∈ J.minimalPrimes ∧ componentLength f P ≤ pointLength J y := by
  have hJ : fourCutIdeal (liftRow (genericRow f)) (graph f) T.cut L =
      threeCut78 p f T ⊔ Ideal.span {L} := by
    simp [fourCutIdeal, threeCut78, graphIdeal, Ideal.span_insert, sup_assoc]
  dsimp only
  rw [hJ]
  have hisol : pointIdeal y ∈ (threeCut78 p f T ⊔ Ideal.span {L}).minimalPrimes := by
    let m := pointIdeal y
    have hmsep : liftedSep f ∉ m := sep_notMem_point hy
    obtain ⟨hProper, hRet⟩ := mem_factorCurves78.mp hP
    have hBm : threeCut78 p f T ≤ m :=
      (threeCut78_le_graphCurve p T (Ideal.mem_retainedMinimalPrimes.mp hRet).1.le).trans
        (graphCurve_le_point hy)
    have hmL : L ∈ m := (mem_vanishingIdeal_singleton_iff _ _).mpr hLy
    refine ⟨⟨inferInstance, sup_le hBm ((Ideal.span_singleton_le_iff_mem _).mpr hmL)⟩, ?_⟩
    intro Q hQ hQm
    let q := Q.comap (rename Fin.castSucc).toRingHom
    have hQsep : liftedSep f ∉ Q := fun h => hmsep (hQm h)
    let _ : Q.IsPrime := hQ.1
    let _ : q.IsPrime := hQ.1.comap _
    obtain ⟨hIq, hGQ⟩ := prime_of_chart_78 p T Q (le_sup_left.trans hQ.2) hQsep
    have hsq : sep f ∉ q := hQsep
    obtain ⟨P', hP', hP'q⟩ := Ideal.exists_mem_retainedMinimalPrimes_le (Q := q) hIq hsq
    have hP'f : P' ∈ factorCurves78 f := mem_factorCurves78.mpr ⟨hProper, hP'⟩
    have hle : graphCurve f P' ≤ Q := by
      rw [← hGQ]
      exact vanishingIdeal_anti_mono
        (Set.image_mono fun _ hx => ⟨zeroLocus_anti_mono hP'q hx.1, hx.2⟩)
    obtain ⟨hp', hd⟩ := graph_is_curve_78 hf hP'f
    have hLQ : Ideal.span {L} ≤ Q := le_sup_right.trans hQ.2
    have hcut := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hp' (hL P' hP'f) le_rfl).1
    rw [hd, Nat.sub_self] at hcut
    have hdeg := (natDegree_affineHilbertPolynomial_le_of_le (sup_le hle hLQ)).trans hcut
    let _ : Module.Finite GeometricX (GeoRow 4 ⧸ Q) :=
      moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hfield : IsField (GeoRow 4 ⧸ Q) :=
      isField_of_isIntegral_of_isField' (R := GeometricX) (Field.toIsField _)
    exact (Ideal.Quotient.maximal_of_isField Q hfield).eq_of_le
      (inferInstance : m.IsPrime).ne_top hQm |>.ge
  refine ⟨hisol, ?_⟩
  obtain ⟨hmin, hsep⟩ := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2
  let _ : P.IsPrime := hmin.isPrime
  let Q := graphCurve f P
  let _ : Q.IsPrime := (graph_is_curve_78 hf hP).1
  have hQy : Q ≤ pointIdeal y := graphCurve_le_point hy
  have hLiftSep : liftedSep f ∉ Q := fun h => sep_notMem_point hy (hQy h)
  rw [componentLength, dite_eq_left hmin.isPrime]
  rw [chart_colength_78 p T P Q (threeCut78_le_graphCurve p T hmin.le) hLiftSep (graphCurve_comap hsep)]
  exact length_atPrime_le_length_principalCut hQy
    ((mem_vanishingIdeal_singleton_iff _ _).mpr hLy) (hL P hP)

-- Exact 4D mixed volume formula (`mixed_formula_78`, `mixed_volume_bound_78`)
private abbrev maxLowBox78 : Shape := ⟨98, 61, 30⟩

private theorem mem_shifted_78 {P : Set ExponentSpace} (h0 : 0 ∈ P)
    (hsub : P ⊆ capBody maxLowBox78 0) {s : Shape} {h : ℕ} {t : ℝ} {x : ExponentSpace} :
    x ∈ shiftedCap P s h t ↔ x 3 ∈ Icc 0 (h : ℝ) ∧
      ∀ i, form i x ≤ bounds s i + t * K1_13_5_4_2_5_2_2.support P i := by
  rw [shiftedCap, mem_realCap]
  have hlow (i : Fin 6) (hi : 3 ≤ i.val) : K1_13_5_4_2_5_2_2.support P i = 0 := by
    have hzero : (0 : ℝ) ∈ form i '' P := ⟨0, h0, map_zero _⟩
    have hub : 0 ∈ upperBounds (form i '' P) := by
      rintro _ ⟨q, hq, rfl⟩
      have hn := (hsub hq).1
      fin_cases i <;> norm_num at hi
      all_goals simpa [form_apply] using hn _
    exact le_antisymm (csSup_le ⟨0, hzero⟩ hub) (le_csSup ⟨0, hub⟩ hzero)
  refine and_congr_right (fun _ => forall_congr' (fun i => ?_))
  fin_cases i
  · simp [bounds, K1_13_5_4_2_5_2_2.support, totalSupport, form_fun]
  · simp [bounds, K1_13_5_4_2_5_2_2.support, indexSupport, form_fun]
  · simp [bounds, K1_13_5_4_2_5_2_2.support, topSupport, form_fun]
  all_goals rw [hlow _ (by decide)]; simp [bounds]

private theorem form_bounded_78 {P : Set ExponentSpace} (hsub : P ⊆ capBody maxLowBox78 0)
    {x : ExponentSpace} (hx : x ∈ P) (i : Fin 6) : |form i x| ≤ 196 := by
  have hp := hsub hx
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  have hb := hp.2.1
  change x 0 + x 1 + x 2 ≤ (maxLowBox78.b : ℝ) at hb
  norm_num [maxLowBox78] at hb
  rw [abs_le, form_apply]
  fin_cases i <;> simp <;> constructor <;> linarith

private theorem shiftedCap_error_78 {P : Set ExponentSpace} (hP : FirstBody P)
    (hsub : P ⊆ capBody maxLowBox78 0) (s : Shape) (h : ℕ) (htop : 0 < s.t) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ),
      0 ≤ (volume (shiftedCap P s h t)).toReal - (volume (t • P + capBody s h)).toReal ∧
      (volume (shiftedCap P s h t)).toReal - (volume (t • P + capBody s h)).toReal ≤ K * t ^ 2 := by
  have hc : IsCompact P := by
    obtain ⟨v, hv, rfl⟩ := hP.polytope
    exact hv.isCompact_convexHull ℝ
  choose pt hpt heq hmax using support_attains hc hP.zero_mem
  have hsup (i : Fin 6) : K1_13_5_4_2_5_2_2.support P i ≤ 196 :=
    (heq i).symm.trans_le ((le_abs_self _).trans (form_bounded_78 hsub (hpt i) i))
  let R : ℝ := (s.b : ℝ) + (h : ℝ) + 196
  let coeff (pr : Pair) : ℝ := |(slabMatrix pr).det⁻¹| * 4 * R ^ 2 * 196 ^ 2
  have hR : 0 ≤ R := by positivity
  refine ⟨∑ pr, coeff pr, ?_⟩
  have htop' : (0 : ℝ) < (s.t : ℝ) := by exact_mod_cast htop
  have hsmall : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), t < (s.t : ℝ) / 196 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos htop' (by norm_num : (0 : ℝ) < 196)))
  have hone : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hone, hsmall]
      with t ht ht1 hts
  have ht' : 0 < t := ht
  let e : ℝ := t * 196
  have he : 0 ≤ e := by positivity
  let S := shiftedCap P s h t
  let C := t • P + capBody s h
  let E := fun pr : Pair => slabRegion (bounds s) R e pr
  have hCS : C ⊆ S := by
    rintro x hx
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨y, hy, hwy⟩ := mem_smul_set.mp hw
    subst w
    have hz' := mem_realCap.mp (show z ∈ realCap s.b s.j s.t h from hz)
    refine (mem_shifted_78 hP.zero_mem hsub).mpr ⟨?_, fun i => ?_⟩
    · simpa [Pi.add_apply, Pi.smul_apply, hP.zero_height y hy] using hz'.1
    · rw [map_add, map_smul, smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hmax i y hy) ht'.le) (hz'.2 i)).trans_eq
        (add_comm _ _)
  have hcube : S ⊆ Icc (0 : ExponentSpace) (fun _ => R) := by
    intro x hx
    obtain ⟨hn, hb, _, _, hh⟩ := (show x ∈ realCap _ _ _ _ from hx)
    have htotal : totalSupport P = K1_13_5_4_2_5_2_2.support P 0 := by
      simp [totalSupport, K1_13_5_4_2_5_2_2.support, form_fun]
    have hbx : x 0 + x 1 + x 2 ≤ (s.b : ℝ) + t * 196 := by
      rw [htotal] at hb
      exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hsup 0) ht'.le) _)
    refine ⟨hn, fun i => ?_⟩
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    have hH : 0 ≤ (h : ℝ) := by positivity
    have hB : 0 ≤ (s.b : ℝ) := by positivity
    fin_cases i <;> dsimp [R] <;> linarith
  have hcover : S ⊆ C ∪ ⋃ pr, E pr := by
    intro x hx
    by_cases hxc : x ∈ C
    · exact Or.inl hxc
    have hb := (mem_shifted_78 hP.zero_mem hsub).mp hx
    have hbase : x ∉ capBody s h := fun h =>
      hxc (mem_add.mpr ⟨0, ⟨0, hP.zero_mem, smul_zero _⟩, x, h, zero_add _⟩)
    have hviol : ¬ ∀ i, form i x ≤ bounds s i :=
      fun h => hbase (mem_realCap.mpr ⟨hb.1, h⟩)
    push Not at hviol
    obtain ⟨i, hi⟩ := hviol
    let y := x - t • pt i
    have hyh : y 3 ∈ Icc 0 (h : ℝ) := by
      simpa [y, Pi.sub_apply, Pi.smul_apply, hP.zero_height _ (hpt i)] using hb.1
    have hy : y ∉ capBody s h := fun h =>
      hxc (mem_add.mpr ⟨t • pt i, ⟨pt i, hpt i, rfl⟩, y, h, by dsimp [y]; abel⟩)
    have hother : ¬ ∀ j, form j y ≤ bounds s j :=
      fun h => hy (mem_realCap.mpr ⟨hyh, h⟩)
    push Not at hother
    obtain ⟨j, hj⟩ := hother
    have hshift (k : Fin 6) : form k y = form k x - t * form k (pt i) := by
      simp [y, smul_eq_mul]
    have hji : i ≠ j := by
      rintro rfl
      rw [hshift, heq] at hj
      linarith [hb.2 i]
    have hlo : bounds s j - e ≤ form j x := by
      have h := (abs_le.mp (form_bounded_78 hsub (hpt i) j)).1
      rw [hshift] at hj
      dsimp [e]
      linarith [mul_le_mul_of_nonneg_left h ht'.le]
    have hhi (k : Fin 6) : form k x ≤ bounds s k + e :=
      (hb.2 k).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hsup k) ht'.le) _)
    have hpar : nonparallel (i, j) := by
      refine ⟨?_, hji, ?_⟩
      · have hn : ∀ k : Fin 4, 0 ≤ x k := (hcube hx).1
        fin_cases i <;> norm_num [bounds, form_apply] at hi ⊢
        · exact (not_lt_of_ge (hn 0)) hi
        · exact (not_lt_of_ge (hn 1)) hi
        · exact (not_lt_of_ge (hn 2)) hi
      · by_contra hn
        push Not at hn
        obtain ⟨rfl, rfl⟩ := hn
        simp [bounds, form_apply] at hi hlo
        linarith [show e < (s.t : ℝ) from (lt_div_iff₀ (by norm_num : (0 : ℝ) < 196)).mp hts]
    refine Or.inr (mem_iUnion.mpr ⟨(i, j), ?_⟩)
    change x ∈ slabRegion _ _ _ _
    simp only [slabRegion, hpar, ↓reduceIte, mem_preimage, slabMap_apply]
    have hxl := (hcube hx).1
    have hxu := (hcube hx).2
    constructor <;> intro k <;> fin_cases k
    · exact (sub_le_self _ he).trans hi.le
    · exact hlo
    · exact hxl (remaining (i, j))
    · exact hxl 3
    · exact hhi i
    · exact hhi j
    · exact hxu (remaining (i, j))
    · exact hxu 3
  have hevol : volume (⋃ pr, E pr) ≤ ENNReal.ofReal ((∑ pr, coeff pr) * t ^ 2) := by
    calc
      _ ≤ ∑ pr, volume (E pr) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ pr, ENNReal.ofReal (coeff pr * t ^ 2) := by
        apply Finset.sum_le_sum
        intro pr _
        have h := volume_slabRegion (bounds s) hR he pr
        convert h using 2
        dsimp [coeff, e]; ring
      _ = _ := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun pr _ => by positivity)]
  have hS : volume S ≠ ∞ := measure_ne_top_of_subset hcube isCompact_Icc.measure_ne_top
  have hC : volume C ≠ ∞ := measure_ne_top_of_subset hCS hS
  have hevol' : volume S ≤ volume C + ENNReal.ofReal ((∑ pr, coeff pr) * t ^ 2) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_right hevol _))
  constructor
  · exact sub_nonneg.mpr (ENNReal.toReal_mono hS (measure_mono hCS))
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩) hevol'
    rw [ENNReal.toReal_add hC ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
    exact sub_le_iff_le_add'.mpr h

private theorem volume_variation_78 (P : Set ExponentSpace) (hP : FirstBody P)
    (hsub : P ⊆ capBody maxLowBox78 0) (s : Shape) (h : ℕ)
    (hs : Chamber s) (hjb : s.j < s.b) (htop : 0 < s.t) :
    Tendsto (volumeQuotient P (capBody s h)) (𝓝[Set.Ioi 0] (0 : ℝ))
      (𝓝 (capFirstVariation s h (totalSupport P) (indexSupport P) (topSupport P))) := by
  obtain ⟨K, hK⟩ := shiftedCap_error_78 hP hsub s h htop
  let f := fun t : ℝ =>
    ((volume (shiftedCap P s h t)).toReal - (volume (capBody s h)).toReal) / t
  have hupper := shiftedCap_tendsto P s h hs hjb htop
  have hzero : Tendsto (fun t : ℝ => K * t) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul K
  have hlower : Tendsto (fun t => f t - K * t) (𝓝[Set.Ioi 0] (0 : ℝ))
      (𝓝 (capFirstVariation s h (totalSupport P) (indexSupport P) (topSupport P))) := by
    simpa using hupper.sub hzero
  apply hlower.squeeze' hupper
  · filter_upwards [hK, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht htpos
    have hpos : 0 < t := htpos
    have he := (div_le_iff₀ hpos).mpr (show _ ≤ K * t * t by
      simpa only [pow_two, mul_assoc] using ht.2)
    have hd : f t - volumeQuotient P (capBody s h) t =
        ((volume (shiftedCap P s h t)).toReal -
          (volume (t • P + capBody s h)).toReal) / t := by
      unfold f volumeQuotient; rw [← sub_div]; congr 1; ring
    linarith
  · filter_upwards [hK, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht htpos
    have hpos : 0 < t := htpos
    exact div_le_div_of_nonneg_right (by linarith [ht.1]) hpos.le

private def boxShape78 (p : Fin 5) : Fin 4 → Shape :=
  ![profLowBox p, profGraphBox p, profLiftedBox p (taylorLength + 1), profLastBox p]

private def boxHeight78 : Fin 4 → ℕ := ![0, 1, taylorLength - 1, taylorLength]

private abbrev baseShape78 (p : Fin 5) (S : Finset (Fin 4)) : Shape := sumShape S (boxShape78 p)
private def baseHeight78 (S : Finset (Fin 4)) : ℕ := ∑ i ∈ S, boxHeight78 i
private def base78 (p : Fin 5) (S : Finset (Fin 4)) : Set ExponentSpace :=
  capBody (baseShape78 p S) (baseHeight78 S)
private def slots78 (p : Fin 5) (P : Set ExponentSpace) : Fin 4 → Set ExponentSpace :=
  Function.update (fun i => capBody (boxShape78 p i) (boxHeight78 i)) 0 P

private theorem box_chamber_78 (p : Fin 5) (i : Fin 4) : Chamber (boxShape78 p i) := by
  fin_cases p <;> fin_cases i <;> exact ⟨by decide, by decide⟩

private theorem base_chamber_78 (p : Fin 5) (S : Finset (Fin 4)) : Chamber (baseShape78 p S) :=
  sumChamber S (boxShape78 p) (box_chamber_78 p)

private theorem rest_j_lt_b_78 (p : Fin 5) (i : Fin 4) (hi : i ∈ rest) :
    (boxShape78 p i).j < (boxShape78 p i).b := by
  fin_cases p <;> fin_cases i <;> revert hi <;> decide

private theorem rest_t_pos_78 (p : Fin 5) (i : Fin 4) (hi : i ∈ rest) :
    0 < (boxShape78 p i).t := by
  fin_cases p <;> fin_cases i <;> revert hi <;> decide

private theorem variation_eq_78 (p : Fin 5) (P : Set ExponentSpace) (hP : FirstBody P)
    (hsub : P ⊆ capBody maxLowBox78 0) :
    lastMixedVolume78 p P =
      ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) *
        capFirstVariation (baseShape78 p S) (baseHeight78 S)
          (totalSupport P) (indexSupport P) (topSupport P) := by
  have hmixed_eq (Q : Set ExponentSpace) : lastMixedVolume78 p Q = mixedVolume4 (slots78 p Q) := by
    unfold lastMixedVolume78; congr 1; funext i; fin_cases i <;> rfl
  have hslots_nonempty (Q : Set ExponentSpace) (hQ : FirstBody Q) (i : Fin 4) : 0 ∈ slots78 p Q i := by
    by_cases hi : i = 0
    · simpa [slots78, hi] using hQ.zero_mem
    · simp [slots78, Function.update_of_ne hi, capBody]
  have hvol_poly : ∃ q : MvPolynomial (Fin 4) ℝ, q.IsHomogeneous 4 ∧
      ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) →
        q.eval w = (volume (∑ i, w i • slots78 p P i)).toReal := by
    classical
    have hslot (i : Fin 4) :
        ∃ v : Finset ExponentSpace, slots78 p P i = convexHull ℝ (v : Set ExponentSpace) := by
      by_cases hi : i = 0
      · subst i
        obtain ⟨s, hs, hr⟩ := hP.polytope
        exact ⟨hs.toFinset, by simpa [slots78] using hr⟩
      · rw [slots78, Function.update_of_ne hi]
        exact cap_polytope _ _ (box_chamber_78 p i)
    choose v hv using hslot
    obtain ⟨q, hq, he⟩ := positivePolynomial K1_13_5_4_2_5_2_1_1.proof
      K1_13_5_4_2_5_2_1_2.proof (slots78 p P) v hv
    refine ⟨q, hq, closedOrthant (slots78 p P) ?_ (hslots_nonempty P hP) ?_ q he⟩
    · intro i; rw [hv i]; exact convex_convexHull _ _
    · intro w; rw [← labelHull_eq (slots78 p P) v hv w]; exact (Set.finite_range _).isCompact_convexHull ℝ
  have hpolar_slots (t : ℝ) (S : Finset (Fin 4)) :
      (∑ i, weights t S i • slots78 p P i) = ∑ i ∈ S, slots78 p (t • P) i := by
    calc
      _ = ∑ i ∈ S, (![t, 1, 1, 1] : Fin 4 → ℝ) i • slots78 p P i := by
        rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
          (f := fun i => weights t S i • slots78 p P i)]
        · exact Finset.sum_congr rfl (fun i hi => by simp [weights, hi])
        · intro i _ hi
          simp [weights, hi, Set.zero_smul_set (Set.nonempty_of_mem (hslots_nonempty P hP i))]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        fin_cases i <;> simp [slots78]
  have hmixed_scale (t : ℝ) (ht : 0 ≤ t) :
      lastMixedVolume78 p (t • P) = t * lastMixedVolume78 p P := by
    obtain ⟨q, hq, heval⟩ := hvol_poly
    have hw (s : ℝ) (hs : 0 ≤ s) (S : Finset (Fin 4)) (i : Fin 4) : 0 ≤ weights s S i := by
      unfold weights; apply ite_nonneg _ (le_refl (0 : ℝ))
      fin_cases i; exact hs; all_goals exact zero_le_one
    have hpol (s : ℝ) (hs : 0 ≤ s) (S : Finset (Fin 4)) :
        q.eval (weights s S) = (volume (∑ i ∈ S, slots78 p (s • P) i)).toReal := by
      rw [heval _ (hw s hs S), hpolar_slots]
    simpa only [hmixed_eq, mixedVolume4, hpol _ ht, hpol 1 zero_le_one, one_smul]
      using polar_linear q hq t
  have hsum_slots (Q : Set ExponentSpace) {S : Finset (Fin 4)} (h0 : 0 ∉ S) :
      (∑ i ∈ S, slots78 p Q i) = base78 p S := by
    change _ = capBody (sumShape S (boxShape78 p)) (∑ i ∈ S, boxHeight78 i)
    rw [← sum_capBody _ _ _ (box_chamber_78 p)]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
    simp [slots78, Function.update_of_ne hne]
  have hmixed_inc (t : ℝ) :
      lastMixedVolume78 p (t • P) =
        ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) *
          ((volume (t • P + base78 p S)).toReal - (volume (base78 p S)).toReal) := by
    rw [hmixed_eq, mixedVolume4, univ_eq_insert,
      Finset.sum_powerset_insert zero_notMem_rest, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hsubS := Finset.mem_powerset.mp hS
    have h0 : (0 : Fin 4) ∉ S := fun h => zero_notMem_rest (hsubS h)
    have hs : S.card ≤ 3 := (Finset.card_le_card hsubS).trans (show rest.card ≤ 3 by decide)
    rw [Finset.sum_insert h0, Finset.card_insert_of_notMem h0,
      hsum_slots _ h0, show slots78 p (t • P) 0 = t • P by simp [slots78]]
    have e₁ : 4 - S.card = (3 - S.card) + 1 := by omega
    have e₂ : 4 - (S.card + 1) = 3 - S.card := by omega
    rw [e₁, e₂, pow_succ]; ring
  have htend (S : Finset (Fin 4)) (hS : S ⊆ rest) :
      Tendsto (volumeQuotient P (base78 p S)) (𝓝[Set.Ioi 0] (0 : ℝ))
        (𝓝 (capFirstVariation (baseShape78 p S) (baseHeight78 S)
          (totalSupport P) (indexSupport P) (topSupport P))) := by
    by_cases he : S = ∅
    · subst S
      have h0 : volumeQuotient P (base78 p ∅) = (fun _ : ℝ => 0) := by
        funext t
        have hbase : base78 p ∅ = 0 := by simp [base78, sumShape, baseHeight78, capBody_zero]
        have hPz : volume (t • P) = 0 := by
          apply volume_zero_height
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
          simp [Pi.smul_apply, hP.zero_height y hy]
        rw [volumeQuotient, hbase, add_zero, hPz, show (0 : Set ExponentSpace) = {0} by rfl]
        simp
      rw [h0]
      simp [capFirstVariation, sumShape, baseHeight78]
    · have hn := Finset.nonempty_iff_ne_empty.mpr he
      apply volume_variation_78 P hP hsub _ _ (base_chamber_78 p S)
      · exact Finset.sum_lt_sum_of_nonempty hn (fun i hi => rest_j_lt_b_78 p i (hS hi))
      · exact Finset.sum_pos (fun i hi => rest_t_pos_78 p i (hS hi)) hn
  have hlim := tendsto_finsetSum rest.powerset (fun S hS =>
    (htend S (Finset.mem_powerset.mp hS)).const_mul ((-1 : ℝ) ^ (3 - S.card)))
  have heq : (fun _ : ℝ => lastMixedVolume78 p P) =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)]
      (fun t : ℝ => ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) *
        volumeQuotient P (base78 p S) t) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
    have ht' : 0 < t := ht
    have hquot : lastMixedVolume78 p (t • P) / t = lastMixedVolume78 p P := by
      rw [hmixed_scale t ht'.le]; exact mul_div_cancel_left₀ _ ht'.ne'
    calc
      lastMixedVolume78 p P = lastMixedVolume78 p (t • P) / t := hquot.symm
      _ = _ := by simp only [hmixed_inc, Finset.sum_div, volumeQuotient, mul_div_assoc]
  exact tendsto_const_nhds_iff.mp (hlim.congr' heq.symm)

private def varCoeffs78 (s : Shape) (h : ℕ) : ℕ × ℕ × ℕ :=
  (2 * h * s.t * (s.j - s.t),
    h * s.t * (2 * (s.b - s.j) + s.t),
    h * (s.j - 2 * s.t) * (2 * s.b - s.j))

private def varRow78 (p : Fin 5) (S : Finset (Fin 4)) : ℕ × ℕ × ℕ :=
  varCoeffs78 (baseShape78 p S) (baseHeight78 S)

private def alternate78 {A : Type*} [AddGroup A] (F : Finset (Fin 4) → A) : A :=
  F (insert 1 (insert 2 (insert 3 ∅))) -
    F (insert 1 (insert 2 ∅)) - F (insert 1 (insert 3 ∅)) - F (insert 2 (insert 3 ∅)) +
    F (insert 1 ∅) + F (insert 2 ∅) + F (insert 3 ∅) - F ∅

private def coord78 (x : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![x.1, x.2.1, x.2.2]

private theorem mixed_receipt_78 (p : Fin 5) (i : Fin 3) :
    alternate78 (fun S => (coord78 (varRow78 p S) i : ℤ)) =
      2 * (coord78 (profMixedCoeffs p) i : ℤ) := by
  fin_cases p <;> fin_cases i <;> decide

private theorem mixed_formula_78 (p : Fin 5) (P : Set ExponentSpace) (hP : FirstBody P)
    (hsub : P ⊆ capBody maxLowBox78 0) :
    lastMixedVolume78 p P = (profMixedCoeffs p).1 * totalSupport P +
      (profMixedCoeffs p).2.1 * indexSupport P + (profMixedCoeffs p).2.2 * topSupport P := by
  rw [variation_eq_78 p P hP hsub]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  have htwice (S : Finset (Fin 4)) (B J T : ℝ) :
      2 * capFirstVariation (baseShape78 p S) (baseHeight78 S) B J T =
        (varRow78 p S).1 * B + (varRow78 p S).2.1 * J + (varRow78 p S).2.2 * T := by
    have hs := base_chamber_78 p S
    have hB : (baseShape78 p S).j ≤ (baseShape78 p S).b := hs.1
    have hJ : 2 * (baseShape78 p S).t ≤ (baseShape78 p S).j := hs.2
    have ht : (baseShape78 p S).t ≤ (baseShape78 p S).j := by omega
    have hb : (baseShape78 p S).j ≤ 2 * (baseShape78 p S).b := by omega
    simp only [capFirstVariation, varRow78, varCoeffs78, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub hB, Nat.cast_sub hJ, Nat.cast_sub ht, Nat.cast_sub hb]
    ring
  have halt (F : Finset (Fin 4) → ℝ) :
      (∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) * F S) = alternate78 F := by
    unfold rest alternate78
    simp only [
      Finset.sum_powerset_insert (a := (1 : Fin 4)) (s := insert 2 (insert 3 ∅)) (by decide),
      Finset.sum_powerset_insert (a := (2 : Fin 4)) (s := insert 3 ∅) (by decide),
      Finset.sum_powerset_insert (a := (3 : Fin 4)) (s := ∅) (by decide),
      Finset.powerset_empty, Finset.sum_singleton]
    norm_num [Finset.card_insert_of_notMem, Finset.mem_insert]
    ring
  generalize totalSupport P = B
  generalize indexSupport P = J
  generalize topSupport P = T
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (2 : ℝ), htwice]
  rw [halt]
  have hc (i : Fin 3) :
      alternate78 (fun S => (coord78 (varRow78 p S) i : ℝ)) =
        2 * (coord78 (profMixedCoeffs p) i : ℝ) := by
    unfold alternate78
    have h := mixed_receipt_78 p i
    unfold alternate78 at h
    have hr := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at hr
    exact hr
  have hB := hc 0; have hJ := hc 1; have hT := hc 2
  change alternate78 (fun S => ((varRow78 p S).1 : ℝ)) = 2 * ((profMixedCoeffs p).1 : ℝ) at hB
  change alternate78 (fun S => ((varRow78 p S).2.1 : ℝ)) = 2 * ((profMixedCoeffs p).2.1 : ℝ) at hJ
  change alternate78 (fun S => ((varRow78 p S).2.2 : ℝ)) = 2 * ((profMixedCoeffs p).2.2 : ℝ) at hT
  unfold alternate78 at hB hJ hT ⊢
  linear_combination B * hB + J * hJ + T * hT

private theorem mixed_volume_bound_78 (p : Fin 5) {f : Row 3} (hf : f ≠ 0)
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t) :
    lastMixedVolume78 p (downBody (liftRow (genericRow f))) ≤ (profMixedBudget p : ℝ) := by
  let P := downBody (liftRow (genericRow f))
  have hP : FirstBody P := firstBody_row hf
  have hsubP : P ⊆ capBody (profLowBox p) 0 := by
    intro x hx
    have h := downBody_subset (row_support f) hx
    refine ⟨h.1, h.2.1.trans (Nat.cast_le.mpr hb), h.2.2.1.trans (Nat.cast_le.mpr hj),
      h.2.2.2.1.trans (Nat.cast_le.mpr ht), h.2.2.2.2⟩
  have hsubMax : P ⊆ capBody maxLowBox78 0 := by
    intro x hx
    have h := hsubP hx
    refine ⟨h.1, h.2.1.trans (by fin_cases p <;> norm_num [profLowBox, maxLowBox78]),
      h.2.2.1.trans (by fin_cases p <;> norm_num [profLowBox, maxLowBox78]),
      h.2.2.2.1.trans (by fin_cases p <;> norm_num [profLowBox, maxLowBox78]), h.2.2.2.2⟩
  have hsupB (L : ExponentSpace → ℝ) {x : ℝ} (hx : ∀ q ∈ P, L q ≤ x) : sSup (L '' P) ≤ x :=
    csSup_le ((Set.nonempty_of_mem hP.zero_mem).image L) (by rintro _ ⟨q, hq, rfl⟩; exact hx q hq)
  rw [mixed_formula_78 p P hP hsubMax]
  have hB : totalSupport P ≤ ((profLowBox p).b : ℝ) := hsupB _ (fun _ hq => (hsubP hq).2.1)
  have hJ : indexSupport P ≤ ((profLowBox p).j : ℝ) := hsupB _ (fun _ hq => (hsubP hq).2.2.1)
  have hT : topSupport P ≤ ((profLowBox p).t : ℝ) := hsupB _ (fun _ hq => (hsubP hq).2.2.2.1)
  have hprice : ((profMixedCoeffs p).1 : ℝ) * ((profLowBox p).b : ℝ) +
      ((profMixedCoeffs p).2.1 : ℝ) * ((profLowBox p).j : ℝ) +
      ((profMixedCoeffs p).2.2 : ℝ) * ((profLowBox p).t : ℝ) = (profMixedBudget p : ℝ) := by
    unfold profMixedBudget
    rcases h : profMixedCoeffs p with ⟨b, j, r⟩
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [← hprice]
  gcongr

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

private theorem mixed_sections_78 (p : Fin 5) {f : Row 3} (hf : Irreducible f)
    (hb : f.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree f ≤ (profLowBox p).j)
    (ht : f.degreeOf 2 ≤ (profLowBox p).t)
    (T : LiftedChart78 p f) :
    Nonempty (MixedSections78 p f T) := by
  classical
  have hcurve (P) (hP : P ∈ factorCurves78 f) : IsSectionCurve78 p f P := section_curve_78 p hf hP
  obtain ⟨S⟩ := genericSection_exists_78 p f hcurve
  let e : Ideal (GeoRow 3) → ℕ := fun P => (componentLength f P).toNat
  let d : Ideal (GeoRow 3) → ℕ := fun P => (S.points P).card
  have hdeg (P) (hP : P ∈ factorCurves78 f) : (d P : ℚ) = sectionDegree78 p f P := S.card_eq P hP
  have hcost : (∑ P ∈ factorCurves78 f, e P * d P) ≤ profMixedBudget p := by
    apply (Nat.cast_le (α := ℝ)).mp
    let J := fourCutIdeal (liftRow (genericRow f)) (graph f) T.cut S.polynomial
    let pts := (factorCurves78 f).biUnion S.points
    have hloc (P) (hP : P ∈ factorCurves78 f) (y) (hy : y ∈ S.points P) :
        pointIdeal y ∈ J.minimalPrimes ∧ componentLength f P ≤ pointLength J y :=
      local_length_78 p hf T S.proper hP (S.roots P hP y hy).1 (S.roots P hP y hy).2
    have hmin : ∀ y ∈ pts, pointIdeal y ∈ J.minimalPrimes := by
      intro y hy
      obtain ⟨P, hP, hyP⟩ := Finset.mem_biUnion.mp hy
      exact (hloc P hP y hyP).1
    have hdisj : Set.PairwiseDisjoint (↑(factorCurves78 f)) S.points := by
      intro P hP P' hP' hne
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact S.off_other_curves P hP P' hP' hne y hy (S.roots P' hP' y hy').1
    have hnat : (∑ P ∈ factorCurves78 f, e P * d P) ≤ ∑ y ∈ pts, (pointLength J y).toNat := by
      change _ ≤ ∑ y ∈ (factorCurves78 f).biUnion S.points, (pointLength J y).toNat
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_le_sum
      intro P hP
      calc
        _ = ∑ _ ∈ S.points P, e P := by simp [d, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun y hy =>
          ENat.toNat_le_toNat (hloc P hP y hy).2
            (localLength_lt_top (hmin y (Finset.mem_biUnion.mpr ⟨P, hP, hy⟩))).ne
    exact ((Nat.cast_le (α := ℝ)).mpr hnat).trans
      ((sparse_bound_78 p _ _ _ _ (lift_generic_ne_zero hf.ne_zero) T.graph_box T.cut_box
        S.support pts hmin).trans (mixed_volume_bound_78 p hf.ne_zero hb hj ht))
  refine ⟨⟨e, d, fun P hP => componentLength_toNat_78 hP,
    fun P hP => componentLength_toNat_pos_78 hP, hcost, ?_, ?_⟩⟩
  · intro P hP hn
    obtain ⟨hfin, hcard⟩ := points_le_sectionDegree_78 p hP (hcurve P hP) T hn
    exact ⟨hfin, Nat.cast_le.mp (hcard.trans_eq (hdeg P hP).symm)⟩
  · intro P hP _
    have hC := hcurve P hP
    have hpos : 0 < d P := by
      have h : (0 : ℚ) < (d P : ℚ) := by rw [hdeg P hP]; exact affineDegree_pos hC.1.ne_top
      exact_mod_cast h
    have hone : 1 ≤ sectionDegree78 p f P := by
      rw [← hdeg P hP]; exact_mod_cast (Nat.succ_le_of_lt hpos)
    obtain ⟨Q, hprime, hdim, hbd, hrec⟩ :=
      coefficient_image_degree_78 p hb hj ht P T hC hone
    exact ⟨Q, hprime, hdim, hpos, hbd.trans_eq (hdeg P hP).symm, hrec⟩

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

private theorem simple_saturation_78 (f : Row 3) (P : Ideal (GeoRow 3))
    [P.IsPrime] (h : componentLength f P = 1) (x : Row 3) (hx : genericRow x ∈ P) :
    ∃ s : Row 3, genericRow s ∉ P ∧ s * x ∈ Ideal.span {f, oldCut f} := by
  have hmax : (oldCutIdeal f).map (algebraMap (GeoRow 3) (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    classical
    unfold componentLength at h
    rw [dite_eq_left ‹P.IsPrime›, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
      ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff] at h
    exact h
  let q := P.comap (algebraMap (Row 3) (GeoRow 3))
  have _ : q.IsPrime := Ideal.comap_isPrime _ _
  have _ : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have _ : Module.Flat (Row 3) (GeoRow 3) := flat_rowToGeo
  have _ : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P (algebraMap (Row 3) (GeoRow 3)) rfl)
    infer_instance
  have _ : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal (Row 3) := Ideal.span {f, oldCut f}
  have hJ : J.map (algebraMap (Row 3) (GeoRow 3)) = oldCutIdeal f := by
    simp only [J, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, rowToGeo_eq, oldCutIdeal]
  have hJB : (J.map (algebraMap (Row 3) A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (Row 3) A B,
      IsScalarTower.algebraMap_eq (Row 3) (GeoRow 3) B, ← Ideal.map_map, hJ]
    exact hmax
  have hxB : algebraMap A B (algebraMap (Row 3) A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply (Row 3) A B,
      IsScalarTower.algebraMap_apply (Row 3) (GeoRow 3) B, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (by rwa [rowToGeo_eq])
  rw [← hJB] at hxB
  have hxA : algebraMap (Row 3) A x ∈ J.map (algebraMap (Row 3) A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (J.map (algebraMap (Row 3) A))]
    exact hxB
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA
  refine ⟨s, ?_, hsx⟩
  change algebraMap (Row 3) (GeoRow 3) s ∉ P at hs
  rwa [rowToGeo_eq] at hs

private theorem tangent_stable_78 {f : Row 3} {P : Ideal (GeoRow 3)} (hp : P.IsPrime)
    (hle : oldCutIdeal f ≤ P) (hsep : genericRow (separant f) ∉ P)
    (hInv : SimpleInvariant78 f P) : TangentStable f P := by
  let _ := hp
  have hf : genericRow f ∈ P := hle (Ideal.subset_span (by simp))
  have hc : genericRow (oldCut f) ∈ P := hle (Ideal.subset_span (by simp))
  have hsucc (j : ℕ) (hj : genericRow (compatibilityNumerator f j) ∈ P) :
      genericRow (compatibilityNumerator f (j + 1)) ∈ P ↔
        genericRow (separant f) * genericRow (tangentNumerator f (compatibilityNumerator f j)) ∈ P := by
    have hterm :
        genericRow (((2 * j + 1 : ℕ) : Row 3) * compatibilityNumerator f j *
          tangentNumerator f (separant f)) ∈ P := by
      simp only [genericRow, map_mul]
      exact P.mul_mem_right _ (P.mul_mem_left _ hj)
    change (MvPolynomial.map genericCoeff) (_ - _) ∈ P ↔ _
    unfold genericRow at hterm ⊢
    rw [map_sub, P.sub_mem_iff_left hterm, map_mul]
  have hcut := (hp.mem_or_mem ((hsucc (taylorLength - 3) hc).mp hInv.2)).resolve_left hsep
  have hgen : ∀ z ∈ (Ideal.span {f, oldCut f} : Ideal (Row 3)),
      genericRow (tangentNumerator f z) ∈ P := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [tangentNumerator_add, tangentNumerator_mul, tangentNumerator_mul, tangent_self,
      mul_zero, add_zero]
    simp only [genericRow, map_add, map_mul]
    exact P.add_mem (P.mul_mem_left _ hf)
      (P.add_mem (P.mul_mem_left _ hc) (P.mul_mem_left _ hcut))
  intro x hx
  obtain ⟨s, hs, hsx⟩ := simple_saturation_78 f P hInv.1 x hx
  have hd := hgen (s * x) hsx
  rw [tangentNumerator_mul] at hd
  simp only [genericRow, map_add, map_mul] at hd
  change genericRow (tangentNumerator f s) * genericRow x +
    genericRow s * genericRow (tangentNumerator f x) ∈ P at hd
  have hz := P.sub_mem hd (P.mul_mem_left (genericRow (tangentNumerator f s)) hx)
  rw [add_sub_cancel_left] at hz
  exact (hp.mem_or_mem hz).resolve_left hs

private theorem trajectory_natDegree_78 {A : Type*} [CommRing A] (k : Geom →+* A) (f : Row 3)
    (hb : f.totalDegree ≤ 98) (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000)
    (U : Polynomial A) (hU : U.natDegree ≤ 133671) :
    (trajectory k f U).natDegree < K1.p := by
  classical
  rw [trajectory, MvPolynomial.eval₂_eq]
  have hle : (∑ m ∈ f.support, (f.coeff m).map k * ∏ i ∈ m.support,
      Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤ 2000000000 + 98 * 133671 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_mul_le).trans ?_
    have hc : ((f.coeff m).map k).natDegree ≤ 2000000000 :=
      Polynomial.natDegree_map_le.trans (hx m hm)
    have hp : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤ 98 * 133671 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ m.support, m i * 133671 := Finset.sum_le_sum fun i _ =>
          Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le _ _).trans
            ((Nat.sub_le _ _).trans hU))
        _ = (∑ i ∈ m.support, m i) * 133671 := (Finset.sum_mul ..).symm
        _ ≤ 98 * 133671 := Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hb)
    exact Nat.add_le_add hc hp
  exact hle.trans_lt (by decide)

private theorem stable_taylor_78 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hb : f.totalDegree ≤ 98) (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000)
    (hc : oldCutIdeal f ≤ P) (h : TangentStable f P)
    {y : Fin 3 → GeometricX} (hy : y ∈ regularLocus f P) :
    extendedAtJet f (taylorAt f (pointEval y)) = 0 := by
  have hU : (localTaylor f P).natDegree ≤ 133671 := by
    rw [localTaylor, Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [centred, coeff_jetPolynomial]
    split_ifs with hj'
    · exfalso; change j < 133672 at hj'; omega
    · rfl
  have hOne : delta h (1 : Chart f P) = 0 := by
    simpa only [map_one] using delta_constants h (1 : Geom)
  have hShift : Polynomial.taylor (chartEval f P (MvPolynomial.C Polynomial.X)) (localTaylor f P) =
      centred f P := by
    rw [localTaylor, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]
  have hidentity := fresh_identity (delta h) hOne (delta_mul h) (constants (chartEval f P))
    (delta_constants h) _ (delta_centre h) f (localTaylor f P) (centred f P) hShift
    (centred_step h hc) (initial_residual hc)
    (trajectory_natDegree_78 _ f hb hx _ hU)
    (fun n hn hp => by
      rw [← map_natCast (constants (chartEval f P))]
      exact (natCast_geom_ne_zero hn hp).isUnit.map _)
  rw [← specialize_trajectory hy, hidentity, Polynomial.map_zero]

private theorem simpleInvariant_curve_78 {f : Row 3} (hf : Irreducible f)
    (hb : f.totalDegree ≤ 98) (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves78 f) (hs : SimpleInvariant78 f P) :
    ∃ Q : CoefficientIdeal, ActualSolutionCurve f Q ∧
      ∀ S : Polynomial Geom, S.natDegree ≤ 133671 → jetPoint S ∈ regularLocus f P →
        coefficientPoint S ∈ zeroLocus GeometricX Q := by
  obtain ⟨hmin, hsep⟩ := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2
  have hp := hmin.isPrime
  have hle := hmin.le
  have hstable := tangent_stable_78 hp hle hsep hs
  have hdim := retained_dimension_78 hf hP
  obtain ⟨hprime, hcurve⟩ := K1_13_5_4_3_4.proof f P hp hsep hdim
  have hTaylor := fun y hy => stable_taylor_78 hb hx hle hstable (y := y) hy
  let Q := curveIdeal f P
  refine ⟨Q, ⟨hprime, hcurve, ?_, ?_⟩, ?_⟩
  · intro b hb'
    exact solves_on_closure f P hTaylor b hb'
  · obtain ⟨y, hy⟩ := regularLocus_nonempty f P hp hsep
    let b := reconstructAt f y
    have hbQ : b ∈ zeroLocus GeometricX Q := zeroLocus_vanishingIdeal_le _ ⟨y, hy, rfl⟩
    refine ⟨b, hbQ, ?_⟩
    rw [coefficientPolynomial_reconstructAt]
    intro hzero
    apply hy.2
    rw [← eval_trajectory_at_centre f, hzero, Polynomial.eval_zero]
  · intro S hS hy
    have hfP : genericRow f ∈ P := hle (Ideal.subset_span (by simp))
    have he : MvPolynomial.eval (jetPoint S) (genericRow f) = 0 := hy.1 _ hfP
    have hn : MvPolynomial.eval (jetPoint S) (genericRow (separant f)) ≠ 0 := hy.2
    rw [eval_genericRow_at_point] at he hn
    have hr : RegularAt 2 f S :=
      ⟨genericCoeff_injective (he.trans genericCoeff.map_zero.symm),
        fun h => hn (by rw [show K1_13.atJet (separant f) S = 0 from h, map_zero])⟩
    have hmem : reconstructAt f (jetPoint S) ∈ zeroLocus GeometricX Q :=
      zeroLocus_vanishingIdeal_le _ ⟨jetPoint S, hy, rfl⟩
    rwa [reconstructAt_mark f S hS hr] at hmem

private theorem donorCharts_78 : K1_13_5_4_4.c1 :=
  K1_13_5_4_4_1.of_children K1_13_5_4_4_1_1.proof K1_13_5_4_4_1_2.proof

private theorem invariant_degree_sum_78 (p : Fin 5) {f : Row 3} (hf : Irreducible f)
    (hw : ¬ Whole f) (hb : f.totalDegree ≤ (profLowBox p).b)
    (C : Finset CoefficientIdeal) (hC : ∀ Q ∈ C, ActualSolutionCurve f Q) :
    ∃ d : CoefficientIdeal → ℕ,
      (∀ Q ∈ C, 0 < d Q ∧ affineDegree Q ≤ (d Q : ℚ)) ∧
      (∑ Q ∈ C, d Q) ≤ profInvariantBudget p := by
  classical
  have hcomp (Q : CoefficientIdeal) (hQ : ActualSolutionCurve f Q) :
      (freshImage Q).IsPrime ∧ (affineHilbertPolynomial (freshImage Q)).natDegree = 1 ∧
        freshDivisor f ≤ freshImage Q ∧ affineDegree Q ≤ affineDegree (freshImage Q) := by
    have hc := (donorCharts_78 f).1 Q hQ
    obtain ⟨hdim, hdeg⟩ := K1_13_5_4_4_2.proof Q hQ.prime hQ.dimension hc.extended_prime hc.birational
    exact ⟨hc.extended_prime.comap freshProjection, hdim, hc.on_divisor, hdeg⟩
  have hreg : IsLeftRegular (Ideal.Quotient.mk (freshHypersurface f) (freshRow (oldCut f))) := by
    let _ : (Ideal.span {f} : Ideal (Row 3)).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    have hc : oldCut f ∉ (Ideal.span {f} : Ideal (Row 3)) :=
      fun h => hw (Ideal.mem_span_singleton.mp h)
    apply regular_cut_of_flat_map freshCoeff (flat_of_injective freshCoeff freshCoeff_injective)
    · exact fun _ _ h => mul_left_cancel₀ hf.ne_zero h
    · exact fun _ _ h => mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hc) h
  have hfac (T : Finset FreshJetIdeal)
      (hT : ∀ Q ∈ T, Q.IsPrime ∧ freshDivisor f ≤ Q ∧ (affineHilbertPolynomial Q).natDegree = 1) :
      (∑ Q ∈ T, affineDegree Q) ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
    by_cases hEmpty : T = ∅
    · rw [hEmpty, sum_empty]; positivity
    have hPproper : freshHypersurface f ≠ ⊤ := by
      obtain ⟨Q, hQ⟩ := nonempty_iff_ne_empty.mpr hEmpty
      exact ne_top_of_le_ne_top (hT Q hQ).1.ne_top (le_sup_left.trans (hT Q hQ).2.1)
    have hPdim : (affineHilbertPolynomial (freshHypersurface f)).natDegree = 2 := by
      have h := natDegree_affineHilbertPolynomial_span_singleton_add_one
        (freshRow_ne_zero hf.ne_zero) hPproper
      rw [Nat.card_fin] at h
      change (affineHilbertPolynomial (freshHypersurface f)).natDegree + 1 = 3 at h
      omega
    have hcut := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
      hreg (freshRow_degree_le (oldCut f))
    rw [hPdim] at hcut
    have hJdim : (affineHilbertPolynomial (freshDivisor f)).natDegree ≤ 1 := hcut.1
    have hsub : T ⊆ (freshDivisor f).minimalPrimesFinset := by
      intro Q hQ
      obtain ⟨hp, hle, hdim⟩ := hT Q hQ
      exact Ideal.mem_minimalPrimesFinset.mpr (curve_minimal hp hle hJdim hdim)
    have hdeg : affineDegree (freshHypersurface f) ≤ (f.totalDegree : ℚ) := by
      rw [freshHypersurface, affineDegree_span_singleton (freshRow_ne_zero hf.ne_zero)]
      exact_mod_cast freshRow_degree_le f
    calc
      (∑ Q ∈ T, affineDegree Q) = ∑ Q ∈ T, (affineHilbertPolynomial Q).coeff 1 := by
        apply sum_congr rfl; intro Q hQ
        rw [affineDegree, (hT Q hQ).2.2, Polynomial.leadingCoeff, (hT Q hQ).2.2]; simp
      _ ≤ ∑ Q ∈ (freshDivisor f).minimalPrimesFinset, (affineHilbertPolynomial Q).coeff 1 := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro Q hQ _
        have hle := (Ideal.mem_minimalPrimesFinset.mp hQ).le
        exact Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
          ((natDegree_affineHilbertPolynomial_le_of_le hle).trans hJdim)
          (eventually_eval_affineHilbertPolynomial_nonneg Q)
      _ ≤ (affineHilbertPolynomial (freshDivisor f)).coeff 1 :=
        sum_coeff_affineHilbertPolynomial_minimalPrimes_le _ hJdim
      _ ≤ ((oldCut f).totalDegree : ℚ) * affineDegree (freshHypersurface f) := by
        simpa [freshDivisor, affineDegree, hPdim, mul_assoc] using hcut.2
      _ ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
        rw [Nat.cast_mul, mul_comm (f.totalDegree : ℚ)]
        exact mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)
  have hinj : Set.InjOn freshImage (C : Set CoefficientIdeal) := fun Q hQ R hR he =>
    (donorCharts_78 f).2 (hC Q hQ) (hC R hR) he
  have hsumQ : (∑ Q ∈ C, affineDegree Q) ≤ (profInvariantBudget p : ℚ) := by
    have hnat : f.totalDegree * (oldCut f).totalDegree ≤ profInvariantBudget p := by
      unfold profInvariantBudget
      exact Nat.mul_le_mul hb ((ordinary_bound_78 f).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hb 1)) 1))
    calc
      (∑ Q ∈ C, affineDegree Q) ≤ ∑ Q ∈ C, affineDegree (freshImage Q) :=
        sum_le_sum fun Q hQ => (hcomp Q (hC Q hQ)).2.2.2
      _ = ∑ R ∈ C.image freshImage, affineDegree R := (sum_image hinj).symm
      _ ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
        apply hfac
        intro R hR
        obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hR
        have hc := hcomp Q (hC Q hQ)
        exact ⟨hc.1, hc.2.2.1, hc.2.1⟩
      _ ≤ (profInvariantBudget p : ℚ) := by exact_mod_cast hnat
  have hex (Q : CoefficientIdeal) : ∃ d : ℕ, Q ∈ C → 0 < d ∧ affineDegree Q = (d : ℚ) := by
    by_cases hQ : Q ∈ C
    · have h := hC Q hQ
      obtain ⟨d, hd, he⟩ := curve_degree_nat Q h.prime h.dimension
      exact ⟨d, fun _ => ⟨hd, he⟩⟩
    · exact ⟨0, fun h => False.elim (hQ h)⟩
  let d (Q : CoefficientIdeal) := Classical.choose (hex Q)
  have hd (Q : CoefficientIdeal) (hQ : Q ∈ C) : 0 < d Q ∧ affineDegree Q = (d Q : ℚ) :=
    Classical.choose_spec (hex Q) hQ
  refine ⟨d, fun Q hQ => ⟨(hd Q hQ).1, (hd Q hQ).2.le⟩, ?_⟩
  have hcast : (∑ Q ∈ C, (d Q : ℚ)) ≤ (profInvariantBudget p : ℚ) :=
    (sum_congr rfl fun Q hQ => (hd Q hQ).2.symm).trans_le hsumQ
  exact_mod_cast hcast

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

private theorem coeffPoint_injOn_78 {w Γ s} (h : Messages6978 w Γ s) :
    Set.InjOn (fun γ => coeffPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ η hη heq
  apply h.distinct hγ hη
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  by_cases hj : j < taylorLength
  · exact embed.injective (by simpa [coeffPoint] using congrFun heq ⟨j, hj⟩)
  · change ¬ j < 133672 at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := s γ) (by
          have hdeg : (s γ).natDegree ≤ 133438 := h.degree γ hγ; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := s η) (by
          have hdeg : (s η).natDegree ≤ 133438 := h.degree η hη; omega)]

private theorem zeroDim_count_78 {w Γ s} (h : Messages6978 w Γ s) (P : Ideal CoeffRing)
    (hdim : (affineHilbertPolynomial P).natDegree = 0)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ affineDegree P := by
  classical
  let A := Γ.image (fun γ => coeffPoint (extend (s γ)))
  have hA : A.card = Γ.card := card_image_of_injOn (coeffPoint_injOn_78 h)
  have hsub : (A : Set _) ⊆ zeroLocus Geom P := by
    intro y hy; obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy; exact hpoints γ hγ
  obtain ⟨hfinite, hdegree⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := Geom) P hdim
  have hn := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset, hA] at hn
  exact (Nat.cast_le.mpr hn).trans hdegree

private theorem section_count_78 {w Γ s} (h : Messages6978 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (x a : K) (hmiss : ∃ γ ∈ Γ, (s γ).eval x ≠ a) {c : ℚ} (hc : 0 ≤ c)
    (bound : ∀ (V : Finset K), V ⊆ Γ → ∀ (Q : Ideal CoeffRing), Q.IsPrime →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      (∀ γ ∈ V, coeffPoint (extend (s γ)) ∈ zeroLocus Geom Q) →
      (V.card : ℚ) ≤ c * affineDegree Q) :
    ((Γ.filter fun γ => (s γ).eval x = a).card : ℚ) ≤ c * affineDegree P := by
  classical
  let _ := hP
  let cut := valueCut x a
  let Ps := (P ⊔ Ideal.span {cut}).minimalPrimesFinset
  let U := Γ.filter fun γ => (s γ).eval x = a
  let part (Q : Ideal CoeffRing) := U.filter fun γ => coeffPoint (extend (s γ)) ∈ zeroLocus Geom Q
  have hdegree (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree ≤ 133671 :=
    (h.degree γ hγ).trans (by decide : 133438 ≤ 133671)
  have hproper : cut ∉ P := by
    obtain ⟨γ, hγ, hv⟩ := hmiss
    intro hm
    exact hv ((valueCut_eval (hdegree γ hγ) x a).mp (hpoints γ hγ _ hm))
  have hcover : U ⊆ Ps.biUnion part := by
    intro γ hγ
    obtain ⟨hγΓ, hv⟩ := mem_filter.mp hγ
    have hp : coeffPoint (extend (s γ)) ∈ zeroLocus Geom (P ⊔ Ideal.span {cut}) :=
      mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hpoints γ hγΓ, (valueCut_eval (hdegree γ hγΓ) x a).mpr hv⟩
    obtain ⟨Q, hQ, hγQ⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ hp (by simp)
    exact mem_biUnion.mpr ⟨Q, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ, hγQ⟩⟩
  have hsum : U.card ≤ ∑ Q ∈ Ps, (part Q).card := (card_le_card hcover).trans card_biUnion_le
  have hdeg : (∑ Q ∈ Ps, affineDegree Q) ≤ affineDegree P := by
    simpa only [Ps, Nat.cast_one, one_mul] using
      principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
  change (U.card : ℚ) ≤ c * affineDegree P
  calc
    _ ≤ ∑ Q ∈ Ps, ((part Q).card : ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ Q ∈ Ps, c * affineDegree Q := by
      apply sum_le_sum; intro Q hQ
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      exact bound _ ((filter_subset _ _).trans (filter_subset _ _)) Q hmin.isPrime
        (principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin)
        (fun _ hγ => (mem_filter.mp hγ).2)
    _ ≤ c * affineDegree P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hdeg hc

private theorem curve_count_78 {w Γ s} (h : Messages6978 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 1)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ 2 * affineDegree P := by
  classical
  obtain ⟨δ, hδ, hdeg⟩ := curve_degree_nat P hP hdim
  have hcap : NodeCapacity w Γ s δ := by
    apply nodeCapacity_of_sections
    intro i hi
    have hcount := section_count_78 h hP hpoints (node i) (w i) hi (c := 1) zero_le_one
      (fun V hV Q _ hQ hp => by rw [one_mul]; exact zeroDim_count_78 (h.mono hV) Q (by omega) hp)
    rw [one_mul, hdeg] at hcount
    exact_mod_cast hcount
  have hi : Γ.card ≤ 2 * δ := curveCount_le_twice_degree_step3B h hδ hcap
  rw [hdeg]
  exact_mod_cast hi

private theorem surface_nodeCapacity_78 {w Γ s} {d : ℕ} (h : Messages6978 w Γ s)
    {P : Ideal CoeffRing} (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 2)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (hd : 2 * affineDegree P ≤ (d : ℚ)) :
    NodeCapacity w Γ s d := by
  classical
  apply nodeCapacity_of_sections
  intro i hi
  have hcount := section_count_78 h hP hpoints (node i) (w i) hi (c := 2) (by norm_num)
    (fun _ hV _ hQ hdimQ hp => curve_count_78 (h.mono hV) hQ (by omega) hp)
  exact_mod_cast hcount.trans hd

private theorem degree_trajectory_whole_78 {F : Type} [Field F] (k : Geom →+* F) {U : Polynomial F}
    (hU : U.natDegree < taylorLength) (f : Row 3) (hb : f.totalDegree ≤ 98)
    (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000) :
    (trajectory k U f).natDegree < K1.p := by
  classical
  unfold trajectory
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  have hle : (∑ m ∈ f.support, (f.coeff m).map k * ∏ i ∈ m.support,
      Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤ 2000000000 + 98 * 133671 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    have hU' : U.natDegree ≤ 133671 := Nat.le_of_lt_succ hU
    have hprod : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤ 98 * 133671 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ m.support, m i * 133671 := Finset.sum_le_sum fun i _ =>
          Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le _ _).trans
            ((Nat.sub_le _ _).trans hU'))
        _ = (∑ i ∈ m.support, m i) * 133671 := (Finset.sum_mul ..).symm
        _ ≤ 98 * 133671 := Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hb)
    exact Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_map_le.trans (hx m hm)) hprod
  exact hle.trans_lt (by decide)

private theorem separant_regular_contracted_78 (f : Row 3) (hf : Irreducible f)
    (hd : 0 < f.degreeOf 2) (hmax : f.degreeOf 2 ≤ 30) :
    freshRow (separant f) ∉ chartIdeal f := by
  change separant f ∉ (chartIdeal f).comap rowMap
  rw [chart_contract f hf hd]
  have _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom Polynomial.C_injective K1.p
  have hcast : (f.degreeOf 2 : Polynomial Geom) ≠ 0 := by
    intro h
    have hp := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (f.degreeOf 2)).mp h
    exact (not_le_of_gt (hmax.trans_lt (by decide : 30 < K1.p))) (Nat.le_of_dvd hd hp)
  have hsep : separant f ≠ 0 := MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero 2 f hcast
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hgn : g ≠ 0 := fun he => hsep (by simpa [he] using hg)
  have hdeg := MvPolynomial.degreeOf_pderiv_le_sub_one 2 f
  have h := congrArg (MvPolynomial.degreeOf (2 : Fin 3)) hg
  rw [MvPolynomial.degreeOf_mul_eq hf.ne_zero hgn] at h
  change (separant f).degreeOf 2 ≤ f.degreeOf 2 - 1 at hdeg
  omega

private theorem chart_of_whole_78 (f : Row 3) (hf : Irreducible f)
    (hd : 0 < f.degreeOf 2) (hmax : f.degreeOf 2 ≤ 30)
    (hb : f.totalDegree ≤ 98) (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000)
    (hwhole : Whole f) :
    ∃ P : Ideal CoeffRing, FreshChart P (freshRow f) (freshRow (separant f)) ∧
      ∀ S : Polynomial Geom, S.natDegree ≤ 133671 → RegularAt 2 f S →
        coeffPoint S ∈ MvPolynomial.zeroLocus Geom P := by
  let _ : (chartIdeal f).IsPrime := chart_prime f hf hd
  have hs := separant_regular_contracted_78 f hf hd hmax
  have hweight (U : Polynomial (ChartField f)) (hU : U.natDegree < taylorLength) :
      (trajectory (chartConstants f) U f).natDegree < K1.p :=
    degree_trajectory_whole_78 _ hU f hb hx
  obtain ⟨U, hU, hsol, hinit⟩ :=
    chart_trajectory f taylorLength (by decide) (by decide) hs hweight hwhole
  obtain ⟨m, v, hv⟩ := K1_13_5_5_1_1.proof f
  let k := chartConstants f
  let point : CoeffIndex → ChartField f := fun a => U.coeff a.val
  let P := RingHom.ker (coeffEval k point)
  have hbase := freshIdeal_eq_ker k point
  have himage := freshJetEval_ker f hf hd U hU hsol hinit
  have hD : onChart f (freshRow (separant f)) ≠ 0 :=
    fun h => hs ((onChart_eq_zero f _).mp h)
  have hUreg : trajectory k U (separant f) ≠ 0 := by
    intro hz
    have h := eval_trajectory k U (chartCenter f) (separant f)
    rw [hz, Polynomial.eval_zero, hinit, rowAt_chart] at h
    exact hD h.symm
  refine ⟨P, ⟨RingHom.ker_isPrime _, ?_, ?_, hs, ?_⟩, ?_⟩
  · exact fun h => hf.ne_zero (rowMap_injective (h.trans (map_zero _).symm))
  · change (freshIdeal P).comap freshProjection.toRingHom = chartIdeal f
    rw [hbase, RingHom.comap_ker]
    exact himage
  · intro a
    refine ⟨freshRow (v a), m, ?_⟩
    have hU' : (U.map (newConstants : ChartField f →+* NewField (ChartField f))).natDegree <
        taylorLength := Polynomial.natDegree_map_le.trans_lt hU
    have hsol' : trajectory (newConstants.comp k) (U.map newConstants) f = 0 := by
      rw [← map_trajectory, hsol, Polynomial.map_zero]
    have hs' : rowAt (newConstants.comp k) newCenter
        (jetAt newCenter (U.map newConstants)) (separant f) ≠ 0 := by
      rw [newTrajectory_eval]
      exact fun h => hUreg ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have h := hv (NewField (ChartField f)) (newConstants.comp k) (U.map newConstants) newCenter
      hU' hsol' hs' a
    rw [newTrajectory_eval, newTrajectory_eval, Polynomial.coeff_map,
      ← freshJetEval_row k U hU, ← freshJetEval_row k U hU] at h
    exact fresh_recovered_mem k U a m _ _ h
  · intro S hS hreg
    let e : FreshJetRing →+* ChartField f := onChart f
    let g : FreshJetRing →+* FreshField :=
      MvPolynomial.eval (jetAt freshCenter (S.map freshConstants))
    let b : Geom →+* FreshJetRing := MvPolynomial.C.comp freshConstants
    have hg (q : Row 3) : g (freshRow q) = algebraMap (Polynomial Geom) FreshField (atJet q S) := by
      rw [← actual_eval, actual_eval_fresh]; rfl
    have hreg' : g (freshRow (separant f)) ≠ 0 := by
      rw [hg]
      exact fun h => hreg.2 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have hker : RingHom.ker e ≤ RingHom.ker g := by
      rw [show RingHom.ker e = chartIdeal f by ext q; exact onChart_eq_zero f q]
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, hg, hreg.1, map_zero]
    have hS' : (S.map freshConstants).natDegree < taylorLength :=
      Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_of_le hS)
    have hsolS : trajectory freshConstants (S.map freshConstants) f = 0 := by
      simpa only [trajectory_actual, hreg.1, Polynomial.map_zero, RingHom.comp_id] using
        (map_trajectory (RingHom.id Geom) freshConstants S f).symm
    have hrecU (a : CoeffIndex) :
        e (freshRow (separant f)) ^ m * point a = e (freshRow (v a)) := by
      have hc := hv (ChartField f) k U (chartCenter f) hU hsol (by rwa [hinit, rowAt_chart]) a
      rwa [hinit, rowAt_chart] at hc
    have hrecS (a : CoeffIndex) :
        g (freshRow (separant f)) ^ m * freshConstants (S.coeff a.val) = g (freshRow (v a)) := by
      have hc := hv FreshField freshConstants (S.map freshConstants) freshCenter hS' hsolS
        (by rwa [actual_eval_fresh]) a
      rwa [actual_eval_fresh, Polynomial.coeff_map] at hc
    have hle := eval_kernel_le_of_cleared b e g hker (freshRow (separant f)) m
      (fun a => freshRow (v a)) hD hreg' point (freshConstants ∘ coeffPoint S) hrecU hrecS
    intro q hq
    have hz := hle hq
    change MvPolynomial.eval₂Hom (g.comp b) (freshConstants ∘ coeffPoint S) q = 0 at hz
    have hqmap : MvPolynomial.eval₂Hom (g.comp b) (freshConstants ∘ coeffPoint S) =
        freshConstants.comp (MvPolynomial.aeval (coeffPoint S)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [b, g]
      · intro a; simp
    rw [hqmap] at hz
    exact freshConstants.injective (hz.trans (map_zero _).symm)

private theorem supported_height_78 (Q : Ideal CoeffRing) (L : Fin 2 → FreshJetRing)
    (hQ : Q.IsPrime) (hhom : Q.IsHomogeneous (homogeneousSubmodule CoeffIndex Geom))
    (hdim : (affineHilbertPolynomial Q).natDegree = 2)
    (hL : FiniteJetPair L (jetImage (freshIdeal Q))) :
    2 * affineDegree Q ≤ (133671 : ℚ) * (genericFiberDimension L (freshIdeal Q) : ℚ) := by
  have h1 := K1_13_5_5_2_1_1.of_children K1_13_5_5_2_1_1_1.proof
    K1_13_5_5_2_1_1_2.proof K1_13_5_5_2_1_1_3.proof
  have h2 := K1_13_5_5_2_1_2.proof
  have h3 := K1_13_5_5_2_1_3.proof
  have h4 := K1_13_5_5_2_1_4.of_children K1_13_5_5_2_1_4_1.proof K1_13_5_5_2_1_4_2.proof
  have h5 := K1_13_5_5_2_1_5.proof
  have h6 := K1_13_5_5_2_1_6.proof
  obtain ⟨i, hi, hchart, hmonic, hdegree⟩ := monic_chart_aux Q hQ hhom (by omega)
  have hid : i.val ≤ 133671 := Nat.le_of_lt_succ i.isLt
  let _ : IsDomain (ChartRing Q i) := hchart
  obtain ⟨a, ha, ⟨s⟩⟩ := h2 (ChartRing Q i) (direction Q i) hmonic ((hdegree.trans hid).trans (by decide))
  obtain ⟨hdom, heval, hfinite, hcoeff⟩ := h1 Q i a hQ hhom hdim hi hchart ha
  let _ : IsDomain (FreshOpen Q i a) := hdom
  let _ : IsDomain (OpenRing Q i a) := IsLocalization.Away.isDomain _ ha
  change Factorization (openDirection Q i a) at s
  obtain ⟨q, hq0, hq, hqspan⟩ := h3 (OpenRing Q i a) (openDirection Q i a) s
  let e : Polynomial (OpenRing Q i a) →+* FreshOpen Q i a := freshEval (OpenRing Q i a)
  let x := e (openDirection Q i a)
  let b := e (commonFactor s)
  let d : Fin 3 → FreshOpen Q i a := fun j => e (q j)
  have hx : x ≠ 0 := by
    simpa only [e, x, openDirection, map_zero] using
      heval.ne (hmonic.map (algebraMap _ (OpenRing Q i a))).ne_zero
  have hb : b ≠ 0 := by
    simpa only [e, b, map_zero] using heval.ne (commonFactor_monic s).ne_zero
  have hd : d 0 ≠ 0 := by
    simpa only [d, hq0, e, map_zero] using heval.ne (trimmedValue_monic s).ne_zero
  have htrim : ∀ j, b * d j = e (Polynomial.hasseDeriv j.val (openDirection Q i a)) :=
    fun j => (e.map_mul _ _).symm.trans (congrArg e (hq j))
  have hspan : Ideal.span (Set.range d) = ⊤ := by
    have hm := congrArg (Ideal.map e) hqspan
    rwa [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hm
  let _ : Module.Finite FreshField (PrincipalQuot x) := hfinite
  have hdegree' : (openDirection Q i a).natDegree ≤ 133671 :=
    Polynomial.natDegree_map_le.trans (hdegree.trans hid)
  have hdiv := eval_divisions e s hdegree' (by decide)
  have hdeq : d 0 = e (trimmedValue s) := congrArg e hq0
  rw [← hdeq] at hdiv
  obtain ⟨hdfin, hlen⟩ := length_bound x (d 0) 133671 hx hd hdiv.1 hdiv.2
  rw [← hcoeff]
  have hlenQ : 2 * (Module.finrank FreshField (PrincipalQuot x) : ℚ) ≤
      (133671 : ℚ) * (Module.finrank FreshField (PrincipalQuot (d 0)) : ℚ) := by
    exact_mod_cast hlen
  by_cases hu : IsUnit (d 0)
  · have hzero : Module.finrank FreshField (PrincipalQuot (d 0)) = 0 := by
      have : Subsingleton (PrincipalQuot (d 0)) :=
        Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
      exact Module.finrank_zero_of_subsingleton
    exact hlenQ.trans (by rw [hzero, Nat.cast_zero, mul_zero]; positivity)
  · obtain ⟨hk, hcomparison⟩ := h4 Q i a hQ hhom hdim hi hchart ha hdom b d hb htrim
    obtain ⟨hpairfin, hrank⟩ := hcomparison L hL
    have hL' : FiniteJetPair L (coneJetIdeal d) := hk ▸ hL
    obtain ⟨M, w, hM, hMw, hinj, hw⟩ := h5 _ d L hd hu hspan hL'
    obtain ⟨hwfin, hwRank⟩ := h6 _ d L M hL' hpairfin hM hinj
    rw [hMw] at hwfin hwRank hinj
    let _ : Module.Finite PairField (pairFiber (valuePairMap (d 0) w)) := hwfin
    let _ : Module.Finite FreshField (PrincipalQuot (d 0)) := hdfin
    have hbound := pin_bound (d 0) w hw hinj
    rw [hwRank, hrank] at hbound
    exact hlenQ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (by norm_num))

private theorem chart_degree_78 (P : Ideal CoeffRing) (g d : FreshJetRing)
    (hchart : FreshChart P g d) :
    (affineHilbertPolynomial P).natDegree = 2 ∧
      2 * affineDegree P ≤ (133671 : ℚ) * (g.totalDegree : ℚ) := by
  have hdim := chart_dimension P g d hchart
  refine ⟨hdim, ?_⟩
  have h2 := K1_13_5_5_2_2.of_children K1_13_5_5_2_2_1.proof K1_13_5_5_2_2_2.proof
  have h3 := K1_13_5_5_2_3.of_children K1_13_5_5_2_3_1.proof
    K1_13_5_5_2_3_2.proof K1_13_5_5_2_3_3.proof
  obtain ⟨n, Q, hQ, hdeg, hfiber⟩ := h2 P hchart.prime hdim
  obtain ⟨L, hL, hfinite, hbudget⟩ := h3 P g d hchart
  have hcurve (i : Fin n) : 2 * affineDegree (Q i) ≤
      (133671 : ℚ) * (genericFiberDimension L (freshIdeal (Q i)) : ℚ) := by
    obtain ⟨hi, hhom, hd⟩ := hQ i
    have hle : jetImage (freshIdeal (infinityIdeal P)) ≤ jetImage (freshIdeal (Q i)) :=
      Ideal.comap_mono (Ideal.map_mono hi.le)
    exact supported_height_78 (Q i) L hi.isPrime hhom hd (hL.of_le hle)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcurve i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [hdeg]
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact_mod_cast (hfiber L hfinite).trans hbudget

private theorem whole_bound_78 {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row 3) (hf : Irreducible f) (hd : 0 < f.degreeOf 2) (hmax : f.degreeOf 2 ≤ 30)
    (hb : f.totalDegree ≤ 98) (hx : ∀ m ∈ f.support, (f.coeff m).natDegree ≤ 2000000000)
    (hwhole : Whole f) (hreg : ∀ γ ∈ Γ, RegularAt 2 f (extend (s γ))) :
    Γ.card ≤ 2 * (133671 * 98) := by
  obtain ⟨P, hp, hall⟩ := chart_of_whole_78 f hf hd hmax hb hx hwhole
  obtain ⟨hdim, hdeg⟩ := chart_degree_78 P _ _ hp
  have hfr : (freshRow f).totalDegree ≤ f.totalDegree := by
    unfold freshRow MvPolynomial.totalDegree
    exact Finset.sup_mono (support_map_subset (algebraMap (Polynomial Geom) FreshField) f)
  have hcap : NodeCapacity w Γ s (133671 * 98) := by
    apply surface_nodeCapacity_78 hm hp.prime hdim
    · intro γ hγ
      exact hall _ (Polynomial.natDegree_map_le.trans
        ((hm.degree γ hγ).trans (by decide : 133438 ≤ 133671))) (hreg γ hγ)
    · have hle : ((freshRow f).totalDegree : ℚ) ≤ (98 : ℚ) := by
        exact_mod_cast hfr.trans hb
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        hdeg.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  exact curveCount_le_twice_degree_step3B hm (by decide) hcap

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

private theorem recover_coefficients_78 (S : Polynomial Geom) (hS : S.natDegree ≤ 133671) :
    coefficientPolynomial (coefficientPoint S) = S.map (algebraMap Geom GeometricX) := by
  unfold coefficientPolynomial coefficientPoint
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Polynomial.monomial j (algebraMap Geom GeometricX (S.coeff j)))]
  conv_rhs => rw [Polynomial.as_sum_range' S taylorLength (Nat.lt_succ_of_le hS)]
  simp only [Polynomial.map_sum, Polynomial.map_monomial]

private theorem coefficientPoint_injOn_78 {w Γ s} (h : Messages6978 w Γ s) :
    Set.InjOn (fun γ => coefficientPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ δ hδ heq
  apply h.distinct hγ hδ
  apply Polynomial.map_injective embed embed.injective
  apply Polynomial.map_injective (algebraMap Geom GeometricX) (algebraMap Geom GeometricX).injective
  have hdeg : ∀ η ∈ Γ, (extend (s η)).natDegree ≤ 133671 := fun η hη =>
    Polynomial.natDegree_map_le.trans ((h.degree η hη).trans (by decide : 133438 ≤ 133671))
  rw [← recover_coefficients_78 _ (hdeg _ hγ), ← recover_coefficients_78 _ (hdeg _ hδ)]
  exact congrArg coefficientPolynomial heq

private def valueCutGeo78 (x y : GeometricX) : GeoRow taylorLength :=
  (∑ j : Fin taylorLength, MvPolynomial.C (x ^ j.val) * MvPolynomial.X j) - MvPolynomial.C y

private theorem totalDegree_valueCutGeo78 (x y : GeometricX) : (valueCutGeo78 x y).totalDegree ≤ 1 := by
  unfold valueCutGeo78
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (x ^ j.val)) (MvPolynomial.X j)

private theorem eval_valueCutGeo78 (a : Coefficients) (x y : GeometricX) :
    MvPolynomial.eval a (valueCutGeo78 x y) = (coefficientPolynomial a).eval x - y := by
  simp only [valueCutGeo78, coefficientPolynomial, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact congrArg (fun z : GeometricX => z - y) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private def constEmbed78 : K →+* GeometricX := (algebraMap Geom GeometricX).comp embed

private def nodeCutGeo78 (w : I → K) (i : I) : GeoRow taylorLength :=
  valueCutGeo78 (constEmbed78 (node i)) (constEmbed78 (w i))

private theorem eval_nodeCutGeo78_iff {w Γ s} (h : Messages6978 w Γ s) {γ : K} (hγ : γ ∈ Γ) (i : I) :
    MvPolynomial.eval (coefficientPoint (extend (s γ))) (nodeCutGeo78 w i) = 0 ↔
      (s γ).eval (node i) = w i := by
  have hdeg : (extend (s γ)).natDegree ≤ 133671 :=
    Polynomial.natDegree_map_le.trans ((h.degree γ hγ).trans (by decide : 133438 ≤ 133671))
  rw [nodeCutGeo78, eval_valueCutGeo78, recover_coefficients_78 _ hdeg, sub_eq_zero]
  unfold constEmbed78
  simp only [RingHom.comp_apply, Polynomial.eval_map_apply]
  exact (algebraMap Geom GeometricX).injective.eq_iff.trans embed.injective.eq_iff

private theorem nodeCapacity_of_coefficient_curve_78 {w Γ s} {d : ℕ} (h : Messages6978 w Γ s)
    (Q : CoefficientIdeal) (hp : Q.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1)
    (hdegree : MvPolynomial.affineDegree Q ≤ (d : ℚ))
    (hcurve : ∀ γ ∈ Γ, coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX Q) :
    NodeCapacity w Γ s d := by
  classical
  let A := fun γ => coefficientPoint (extend (s γ))
  have hinj : Set.InjOn A (Γ : Set K) := coefficientPoint_injOn_78 h
  by_cases hzero : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 0
  · have bound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) Q hzero
    have hsub : (↑(Γ.image A) : Set Coefficients) ⊆ MvPolynomial.zeroLocus GeometricX Q := by
      intro a ha; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha; exact hcurve γ hγ
    have hcard := Set.ncard_le_ncard hsub bound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hcard
    have hcard' : (Γ.card : ℚ) ≤ d := (Nat.cast_le.mpr hcard).trans (bound.2.trans hdegree)
    refine ⟨∅, by simp, fun i _ => (Finset.card_filter_le _ _).trans ?_⟩
    exact_mod_cast hcard'
  have hone : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 1 := by omega
  let persistent := Finset.univ.filter fun i => nodeCutGeo78 w i ∈ Q
  refine ⟨persistent, ?_, ?_⟩
  · intro i hi γ hγ
    exact (eval_nodeCutGeo78_iff h hγ i).mp (hcurve γ hγ (nodeCutGeo78 w i) (Finset.mem_filter.mp hi).2)
  · intro i hi
    let cut := nodeCutGeo78 w i
    have hcut : cut ∉ Q := fun hc => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    let J := Q ⊔ Ideal.span {cut}
    have hJ := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hp hcut (totalDegree_valueCutGeo78 (constEmbed78 (node i)) (constEmbed78 (w i)))
    have hjdim : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by
      rw [hone] at hJ; exact Nat.eq_zero_of_le_zero hJ.1
    have hjdeg : MvPolynomial.affineDegree J ≤ MvPolynomial.affineDegree Q := by
      rw [MvPolynomial.affineDegree_of_natDegree_eq_zero hjdim, MvPolynomial.affineDegree, hone]
      simpa [hone] using hJ.2
    have bound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) J hjdim
    let selected := Γ.filter (fun γ => (s γ).eval (node i) = w i)
    have hsub : (↑(selected.image A) : Set Coefficients) ⊆ MvPolynomial.zeroLocus GeometricX J := by
      intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hγ, he⟩ := Finset.mem_filter.mp hγ
      exact MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hcurve γ hγ, (eval_nodeCutGeo78_iff h hγ i).mpr he⟩
    have hcard := Set.ncard_le_ncard hsub bound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hcard
    have hcard' : (selected.card : ℚ) ≤ d :=
      (Nat.cast_le.mpr hcard).trans (bound.2.trans (hjdeg.trans hdegree))
    exact_mod_cast hcard'

private theorem regular_row3_bound_78 (p : Fin 5) {w Γ s} (hm : Messages6978 w Γ s)
    (q : Row 3) (hq : Irreducible q) (hpos : 0 < q.degreeOf 2)
    (hb : q.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree q ≤ (profLowBox p).j)
    (ht : q.degreeOf 2 ≤ (profLowBox p).t)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hreg : ∀ γ ∈ Γ, RegularAt 2 q (extend (s γ))) :
    Γ.card ≤ profMixedBudget p + 3 * profInvariantBudget p + 2 * (133671 * 98) := by
  classical
  have hb98 : q.totalDegree ≤ 98 := hb.trans (by fin_cases p <;> decide)
  have ht30 : q.degreeOf 2 ≤ 30 := ht.trans (by fin_cases p <;> decide)
  by_cases hw : Whole q
  · exact (whole_bound_78 hm q hq hpos ht30 hb98 hx hw hreg).trans (by omega)
  · obtain ⟨T⟩ := lifted_chart_78 p q hb hj ht
    obtain ⟨M⟩ := mixed_sections_78 p hq hb hj ht T
    let marks (P : Ideal (GeoRow 3)) := Γ.filter fun γ => jetPoint (extend (s γ)) ∈ regularLocus q P
    have hdeg (γ : K) (hγ : γ ∈ Γ) : (extend (s γ)).natDegree ≤ 133671 :=
      Polynomial.natDegree_map_le.trans ((hm.degree γ hγ).trans (by decide : 133438 ≤ 133671))
    have hreg_of (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves78 q) {S : Polynomial Geom}
        (hS : jetPoint S ∈ regularLocus q P) : RegularAt 2 q S := by
      have hp := (Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves78.mp hP).2).1.le
      have he : MvPolynomial.eval (jetPoint S) (genericRow q) = 0 :=
        hS.1 _ (hp (Ideal.subset_span (by simp)))
      have hsep := hS.2
      rw [eval_genericRow_at_point] at he hsep
      refine ⟨(map_eq_zero_iff genericCoeff genericCoeff_injective).mp he,
        fun h => hsep (by rw [show atJet (separant q) S = 0 from h, map_zero])⟩
    have hcompCard (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves78 q) (hi : ¬ SimpleInvariant78 q P) :
        (marks P).card ≤ M.length P * M.degree P := by
      have hsub : marks P ⊆ Γ := Finset.filter_subset _ _
      by_cases hlen : M.length P = 1
      · have hsimp : componentLength q P = 1 := by rw [← M.length_eq P hP, hlen, Nat.cast_one]
        have hn : genericRow (oldNext q) ∉ P := fun hn => hi ⟨hsimp, hn⟩
        obtain ⟨hfin, hcard⟩ := M.points P hP hn
        let pt := fun γ => jetPoint (n := 3) (extend (s γ))
        have hpts : ↑((marks P).image pt) ⊆ nextCutLocus q P := by
          intro y hy
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hmem, hy'⟩ := Finset.mem_filter.mp hγ
          have hrg := hreg_of P hP hy'
          exact ⟨hy', by rw [eval_genericRow_at_point, (T.actual _ (hdeg γ hmem) hrg).2.1, map_zero]⟩
        have hle := (Set.ncard_le_ncard hpts hfin).trans hcard
        rw [Set.ncard_coe_finset,
          Finset.card_image_of_injOn ((jetPoint_injOn s Γ hm.distinct).mono hsub)] at hle
        simpa [hlen] using hle
      · have htwo : 2 ≤ M.length P := by have := M.length_pos P hP; omega
        obtain ⟨Q, hprime, hdim, hd, hdegree, hrec⟩ := M.curves P hP htwo
        have hm' := hm.mono hsub
        have hcap := nodeCapacity_of_coefficient_curve_78 hm' Q hprime hdim hdegree (by
          intro γ hγ
          obtain ⟨hmem, hy'⟩ := Finset.mem_filter.mp hγ
          have hrg := hreg_of P hP hy'
          rw [← (T.actual _ (hdeg γ hmem) hrg).2.2]
          exact hrec _ hy')
        exact (curveCount_le_twice_degree_step3B hm' hd hcap).trans (Nat.mul_le_mul_right _ htwo)
    let direct := (factorCurves78 q).filter fun P => ¬ SimpleInvariant78 q P
    let isolated := direct.biUnion marks
    have hiso : isolated.card ≤ profMixedBudget p := calc
      isolated.card ≤ ∑ P ∈ direct, (marks P).card := Finset.card_biUnion_le
      _ ≤ ∑ P ∈ direct, M.length P * M.degree P := Finset.sum_le_sum fun P hP =>
        hcompCard P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ factorCurves78 q, M.length P * M.degree P :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ profMixedBudget p := M.total
    let stable := (factorCurves78 q).filter fun P => SimpleInvariant78 q P
    have heach (P : stable) := simpleInvariant_curve_78 hq hb98 hx
      (Finset.mem_filter.mp P.property).1 (Finset.mem_filter.mp P.property).2
    choose Q hQ hrec using heach
    let C := stable.attach.image Q
    have hC : ∀ R ∈ C, K1_13_5_4.ActualSolutionCurve q R := by
      intro R hR
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hR
      exact hQ P
    obtain ⟨d, hd, hsum⟩ := invariant_degree_sum_78 p hq hw hb C hC
    let invPart (R : CoefficientIdeal) := Γ.filter fun γ =>
      coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX R
    let inv := C.biUnion invPart
    have hinvCard : inv.card ≤ 2 * profInvariantBudget p := calc
      inv.card ≤ ∑ R ∈ C, (invPart R).card := Finset.card_biUnion_le
      _ ≤ ∑ R ∈ C, 2 * d R := Finset.sum_le_sum fun R hR => by
        have hA := hC R hR
        have hcap := nodeCapacity_of_coefficient_curve_78 (hm.mono (Finset.filter_subset _ _))
          R hA.prime hA.dimension.le (hd R hR).2 (fun _ hγ => (Finset.mem_filter.mp hγ).2)
        exact curveCount_le_twice_degree_step3B (hm.mono (Finset.filter_subset _ _)) (hd R hR).1 hcap
      _ = 2 * ∑ R ∈ C, d R := (Finset.mul_sum ..).symm
      _ ≤ 2 * profInvariantBudget p := Nat.mul_le_mul_left 2 hsum
    have hcov : Γ ⊆ isolated ∪ inv := by
      intro γ hγ
      have hrg := hreg γ hγ
      have hzero : jetPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX (oldCutIdeal q) := by
        apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
        apply Ideal.span_le.mpr
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        change g ∈ RingHom.ker (MvPolynomial.aeval (jetPoint (extend (s γ))))
        rw [RingHom.mem_ker]
        change MvPolynomial.eval (jetPoint (extend (s γ))) g = 0
        rcases hg with rfl | rfl
        · rw [eval_genericRow_at_point, hrg.1, map_zero]
        · rw [eval_genericRow_at_point, (T.actual _ (hdeg γ hγ) hrg).1, map_zero]
      have hsep : MvPolynomial.eval (jetPoint (extend (s γ))) (genericRow (separant q)) ≠ 0 := by
        rw [eval_genericRow_at_point]
        exact fun h => hrg.2 ((map_eq_zero_iff genericCoeff genericCoeff_injective).mp h)
      obtain ⟨P, hP, hy⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus
        (oldCutIdeal q) (genericRow (separant q)) (jetPoint (extend (s γ))) hzero hsep
      have hPf : P ∈ factorCurves78 q := mem_factorCurves78.mpr ⟨hw, hP⟩
      by_cases hs : SimpleInvariant78 q P
      · apply Finset.mem_union_right
        let a : stable := ⟨P, Finset.mem_filter.mpr ⟨hPf, hs⟩⟩
        exact Finset.mem_biUnion.mpr ⟨Q a, Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.mpr ⟨hγ, hrec a _ (hdeg γ hγ) ⟨hy, hsep⟩⟩⟩
      · apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPf, hs⟩,
          Finset.mem_filter.mpr ⟨hγ, ⟨hy, hsep⟩⟩⟩
    have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega

private theorem prof_row3_bound_78 (p : Fin 5) {w Γ s} (hm : Messages6978 w Γ s)
    (q : Row 3) (hq : Irreducible q)
    (hb : q.totalDegree ≤ (profLowBox p).b)
    (hj : indexDegree q ≤ (profLowBox p).j)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hon : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    Γ.card ≤ 20000000000000 + profMixedBudget p + 3 * profInvariantBudget p + 2 * (133671 * 98) := by
  classical
  have hb98 : q.totalDegree ≤ 98 := hb.trans (by fin_cases p <;> decide)
  have hj61 : indexDegree q ≤ 61 := hj.trans (by fin_cases p <;> decide)
  by_cases hdeg2 : q.degreeOf 2 = 0
  · obtain ⟨hne, hlb, hlj, hlev⟩ := lowerRow3ToRow2_spec hdeg2
    have hrow2 := step3B_row2_bound hm (lowerRow3ToRow2 q) (hne hq.ne_zero)
      (hlb.trans hb98) (hlj.trans hj61) (fun γ hγ => (hlev _).trans (hon γ hγ))
    omega
  · have hpos : 0 < q.degreeOf 2 := Nat.pos_of_ne_zero hdeg2
    have ht : q.degreeOf 2 ≤ (profLowBox p).t := by
      have h2 : 2 * q.degreeOf 2 ≤ indexDegree q := twice_degreeOf2_le_indexDegree q
      have hdiv : (profLowBox p).j / 2 = (profLowBox p).t := by fin_cases p <;> decide
      omega
    let Γ_sing := Γ.filter fun γ => atJet (pderiv 2 q) (extend (s γ)) = 0
    let Γ_reg := Γ.filter fun γ => atJet (pderiv 2 q) (extend (s γ)) ≠ 0
    have hcov : Γ ⊆ Γ_sing ∪ Γ_reg := by
      intro γ hγ
      by_cases h0 : atJet (pderiv 2 q) (extend (s γ)) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h0⟩)
    have hsing : Γ_sing.card ≤ 20000000000000 :=
      singular_row3_bound_78 (hm.mono (Finset.filter_subset _ _)) q hq hpos hb98 hj61
        (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩)
    have hreg : Γ_reg.card ≤ profMixedBudget p + 3 * profInvariantBudget p + 2 * (133671 * 98) :=
      regular_row3_bound_78 p (hm.mono (Finset.filter_subset _ _)) q hq hpos hb hj ht hx
        (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩)
    have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega

/-- **Step 3B `Row 3` bound (full range `b ≤ 98, j ≤ 61` → `Γ.card ≤ 21 × 10¹⁵`)**. -/
theorem step3B_row3_bound {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 3) (hq : Irreducible q)
    (hb : q.totalDegree ≤ 98) (hj : K1_13.indexDegree q ≤ 61)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 21000000000000000 := by
  have h := prof_row3_bound_78 0 hm q hq hb hj hx hon
  have hnum : 20000000000000 + profMixedBudget 0 + 3 * profInvariantBudget 0 +
      2 * (133671 * 98) ≤ 21000000000000000 := by decide
  omega

/-- **Step 3B `Row 3` small-box bound (`(b ≤ 43 ∧ j ≤ 43) ∨ j ≤ 22` → `Γ.card ≤ 4.2 × 10¹⁵`)**. -/
theorem step3B_row3_bound_small {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 3) (hq : Irreducible q)
    (hb : q.totalDegree ≤ 98) (hj : K1_13.indexDegree q ≤ 61)
    (hsmall : (q.totalDegree ≤ 43 ∧ K1_13.indexDegree q ≤ 43) ∨ K1_13.indexDegree q ≤ 22)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 4200000000000000 := by
  have _ := hj
  rcases hsmall with ⟨hb43, hj43⟩ | hj22
  · have h := prof_row3_bound_78 1 hm q hq hb43 hj43 hx hon
    have hnum : 20000000000000 + profMixedBudget 1 + 3 * profInvariantBudget 1 +
        2 * (133671 * 98) ≤ 4200000000000000 := by decide
    omega
  · have h := prof_row3_bound_78 2 hm q hq hb hj22 hx hon
    have hnum : 20000000000000 + profMixedBudget 2 + 3 * profInvariantBudget 2 +
        2 * (133671 * 98) ≤ 4200000000000000 := by decide
    omega

/-- **Step 3B `Row 3` medium-box bound (`b ≤ 93, j ≤ 43` → `Γ.card ≤ 11 × 10¹⁵`; exact `10.556 × 10¹⁵`)**. -/
theorem step3B_row3_bound_med {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 3) (hq : Irreducible q)
    (hb : q.totalDegree ≤ 93) (hj : K1_13.indexDegree q ≤ 43)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 11000000000000000 := by
  have h := prof_row3_bound_78 3 hm q hq hb hj hx hon
  have hnum : 20000000000000 + profMixedBudget 3 + 3 * profInvariantBudget 3 +
      2 * (133671 * 98) ≤ 11000000000000000 := by decide
  omega

/-- **Step 3B `Row 3` tiny-box bound (`b ≤ 93, j ≤ 15` → `Γ.card ≤ 2 × 10¹⁵`; exact `1.522 × 10¹⁵`)**. -/
theorem step3B_row3_bound_tiny {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (q : K1_13.Row 3) (hq : Irreducible q)
    (hb : q.totalDegree ≤ 93) (hj : K1_13.indexDegree q ≤ 15)
    (hx : ∀ m ∈ q.support, (q.coeff m).natDegree ≤ 2000000000)
    (hon : ∀ γ ∈ Γ, K1_13.atJet q (K1_13.extend (s γ)) = 0) :
    Γ.card ≤ 2000000000000000 := by
  have h := prof_row3_bound_78 4 hm q hq hb hj hx hon
  have hnum : 20000000000000 + profMixedBudget 4 + 3 * profInvariantBudget 4 +
      2 * (133671 * 98) ≤ 2000000000000000 := by decide
  omega

end MainStep3B

end

end Koala6978.Jet4.Case2C
