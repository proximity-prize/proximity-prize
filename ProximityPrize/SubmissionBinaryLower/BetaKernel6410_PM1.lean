import ProximityPrize.SubmissionBinaryLower.PM1FamilyWindow6419
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM1
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM1_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6410 BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] BetaKernel6410.PM1.rows positiveBeta1.rows


/-! ### Sharp leading-weighted order-three budget at mode `1` (`H_mode = 4`) -/

private theorem nodeRootClass_mode1_remainder (c : Fin 7) (H ρ m : ℤ)
    (hmid : 0 ≤ H) (hm0 : 0 ≤ m) (hrho : 0 < ρ) (hrem : 25 ≤ 1 + H)
    (hcls : nodeRootClass c 3 1 H ρ 4 m) : c = 0 ∨ c = 5 ∨ c = 6 := by
  fin_cases c
  · exact Or.inl rfl
  · rcases hcls with ⟨_, h2, _⟩; omega
  · rcases hcls with ⟨_, h2⟩; omega
  · rcases hcls with ⟨h1, h2, _⟩; omega
  · rcases hcls with ⟨h1, h2⟩; omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem nodeRootClass_mode1_highPole (c : Fin 7) (H ρ m : ℤ)
    (hmid : 0 ≤ H) (hm0 : 0 ≤ m) (hpole : 7 ≤ ρ)
    (hcls : nodeRootClass c 3 1 H ρ 4 m) : c = 0 ∨ c = 2 ∨ c = 5 ∨ c = 6 := by
  fin_cases c
  · exact Or.inl rfl
  · rcases hcls with ⟨_, h2, _⟩; omega
  · exact Or.inr (Or.inl rfl)
  · rcases hcls with ⟨h1, h2, _⟩; omega
  · rcases hcls with ⟨h1, _⟩; omega
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem positive_mode1_alive_bucket {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 1)
    (i : I) (hi : i ∈ nodeRoots data) (hk : D.k i = 3)
    (ha : nodeLeading D i = 1) (hrho : 0 < nodeROrder data i)
    (b : PositiveRootBucket) (hb : i ∈ positiveNodeGroup B.level b) (hbne : b ≠ .bounded) :
    (b = .remainder ∧ (B.base.node.tag i = 0 ∨ B.base.node.tag i = 5 ∨ B.base.node.tag i = 6)) ∨
    (b = .highPole ∧ (B.base.node.tag i = 0 ∨ B.base.node.tag i = 2 ∨ B.base.node.tag i = 5 ∨ B.base.node.tag i = 6)) ∨
    (b = .largeOrder ∧ (B.base.node.tag i ≠ 1 ∧ B.base.node.tag i ≠ 3)) := by
  have hord : B.level.modeledOrder = 4 := by rw [B.order_eq, hm]; decide
  have hspec := positive_node_group_spec B.level b i hb
  rw [hord] at hspec
  have hsh := B.base.node.fits i hi
  have hkind : nodeKindIndex (D.k i) = 0 := by rw [hk]; rfl
  have hcon : nodeContact (nodeKindIndex (D.k i)) = 3 := by rw [hkind]; decide
  have hsh0 : nodeShift (nodeKindIndex (D.k i)) = 0 := by rw [hkind]; decide
  have hcls := hsh.2.2.2.2.2.1
  rw [hcon, ha] at hcls
  have hmid : 0 ≤ nodeMiddle D i := by have := hsh.2.2.1; rw [hsh0] at this; omega
  have hm0 : 0 ≤ B.base.node.m i := hsh.2.2.2.1
  cases b with
  | bounded => exact (hbne rfl).elim
  | remainder =>
    dsimp only [positiveRootBucket] at hspec
    rw [hspec.1] at hcls
    have hrem : 25 ≤ 1 + nodeMiddle D i := by omega
    exact Or.inl ⟨rfl, nodeRootClass_mode1_remainder (B.base.node.tag i) (nodeMiddle D i)
      (nodeROrder data i) (B.base.node.m i) hmid hm0 hrho hrem hcls⟩
  | highPole =>
    dsimp only [positiveRootBucket] at hspec
    rw [hspec.1] at hcls
    have hpole : 7 ≤ nodeROrder data i := by omega
    exact Or.inr (Or.inl ⟨rfl, nodeRootClass_mode1_highPole (B.base.node.tag i) (nodeMiddle D i)
      (nodeROrder data i) (B.base.node.m i) hmid hm0 hpole hcls⟩)
  | largeOrder =>
    right; right; refine ⟨rfl, ?_, ?_⟩
    · intro hc1; rw [hc1] at hcls; rcases hcls with ⟨_, h2, _⟩; omega
    · intro hc3; rw [hc3] at hcls; rcases hcls with ⟨h1, h2, _⟩; omega

private theorem mode1_H_eligible_cols :
    ∀ j : Fin (boundedOriginalPalette 1 .H).length,
      ((boundedOriginalPalette 1 .H).get j).leading = 1 →
      0 < ((boundedOriginalPalette 1 .H).get j).order →
      j.val = 18 ∨ j.val = 21 ∨ j.val = 24 := by
  decide +kernel

private theorem mode1_H_eligible_cols_eq {m : Fin 4} (hm : m = 1)
    (j : Fin (boundedOriginalPalette m .H).length)
    (h1 : ((boundedOriginalPalette m .H).get j).leading = 1)
    (h2 : 0 < ((boundedOriginalPalette m .H).get j).order) :
    j.val = 18 ∨ j.val = 21 ∨ j.val = 24 := by
  subst hm; exact mode1_H_eligible_cols j h1 h2

private theorem sharp_eligible_high_budget_mode1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 1)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (D.n3 : ℤ) ≤ (∑ x ∈ offRootZeros data, ROrder data x) + B.foldedLeadingResidual +
      (B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨21, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ +
      (B.originalBucket .remainder 0 0).leading + (B.originalBucket .highPole 0 0).leading +
      (B.originalBucket .largeOrder 0 0).leading + (B.originalBucket .highPole 0 2).leading +
      (B.originalBucket .largeOrder 0 2).leading + (B.originalBucket .largeOrder 0 4).leading +
      (B.originalBucket .remainder 0 5).leading + (B.originalBucket .highPole 0 5).leading +
      (B.originalBucket .largeOrder 0 5).leading + (B.originalBucket .remainder 0 6).leading +
      (B.originalBucket .highPole 0 6).leading + (B.originalBucket .largeOrder 0 6).leading := by
  classical
  let on := (nodeRoots data).filter fun i => D.k i = 3
  let bounded := boundedOriginalSites B.level .H
  let T := B.boundedNode .H
  let lead : I → ℤ := fun i => ((boundedOriginalPalette B.mode .H).get (T.tag i)).leading
  let rho : I → ℤ := fun i => ((boundedOriginalPalette B.mode .H).get (T.tag i)).order
  have hsplit : (D.n3 : ℤ) ≤ (∑ x ∈ offRootZeros data, ROrder data x) + on.card := by
    let three := Finset.univ.filter fun i : I => 3 ≤ D.k i
    let off := three.filter fun i => i ∉ nodeRoots data
    have hthree : three.card = D.n3 := by unfold KerD45Data.n3; rfl
    have hon_eq : three.filter (fun i => i ∈ nodeRoots data) = on := by
      ext i; simp only [three, on, Finset.mem_filter, Finset.mem_univ, true_and]
      have := cap i
      constructor
      · intro h; exact ⟨h.2, by omega⟩
      · intro h; exact ⟨by omega, h.1⟩
    have hcard := Finset.card_filter_add_card_filter_not (s := three) (fun i => i ∈ nodeRoots data)
    rw [hon_eq, hthree] at hcard
    have koff : ∀ i ∈ three, D.k i = 3 := fun i hi => Nat.le_antisymm (cap i) (Finset.mem_filter.mp hi).2
    have hmap : off.map nativeDomainEmbedding ⊆ offRootZeros data := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨ht, hr⟩ := Finset.mem_filter.mp hi; have k := koff i ht
      exact mapped_zero_off_root data i hr (native_positive_at_three data B.base.inputs i k (primitive i k)).2
    have hoff : (off.card : ℤ) ≤ ∑ x ∈ offRootZeros data, ROrder data x := by
      have pos (x : AlgebraicClosure Fld) (hx : x ∈ off.map nativeDomainEmbedding) : (1 : ℤ) ≤ ROrder data x := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx; have k := koff i (Finset.mem_filter.mp hi).1
        have rp := (native_positive_at_three data B.base.inputs i k (primitive i k)).2
        rw [node_rOrder_mapped]; omega
      have lo := Finset.sum_le_sum pos
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_map] at lo
      refine lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hmap ?_)
      intro x hx _
      have ne : extend (algebraMap Fld (AlgebraicClosure Fld)) data.R ≠ 0 :=
        (_root_.map_ne_zero (extend (algebraMap Fld (AlgebraicClosure Fld)))).mpr data.R_ne
      have nn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr ne)
      have h := (rootMultiplicity_pos nn).mpr ((mem_roots nn).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
      rw [← pos_ord_eq_num_mult] at h; change 0 < (ROrder data x).toNat at h; omega
    have hh : (on.card : ℤ) + off.card = (D.n3 : ℤ) := by exact_mod_cast hcard
    omega
  let on_b0 := on.filter fun i => i ∈ bounded ∧ lead i ≤ 0
  let on_b1 := on.filter fun i => i ∈ bounded ∧ lead i = 1 ∧ 0 < rho i
  let on_agg := on.filter fun i => i ∉ bounded
  have hcov : on ⊆ (on_b0 ∪ on_b1) ∪ on_agg := by
    intro i hi
    by_cases hb : i ∈ bounded
    · obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hi
      obtain ⟨ha, hro⟩ := native_positive_at_three data B.base.inputs i hk (primitive i hk)
      have hfit := T.fits i hb
      have hl_le : lead i ≤ 1 := hfit.2.1.trans ha.le
      have hro_eq : rho i = nodeROrder data i := hfit.1
      by_cases hl0 : lead i ≤ 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hb, hl0⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hb, by omega, by omega⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hb⟩)
  have hon_le : (on.card : ℤ) ≤ on_b0.card + on_b1.card + on_agg.card := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le on_b0 on_b1; omega
  have hb0_le : (on_b0.card : ℤ) ≤ B.foldedLeadingResidual := by
    have he := B.exterior_fold_le LevelOneRootColumn.leading (leadingOrder D) (leadingOrder D)
      (fun x hx => (B.boundedExterior.fits x hx).2.1) (fun _ _ _ => le_rfl)
    have hpay := B.base.representedLeading_le
    unfold J0Ledger.representedLeading at hpay
    simp only [ExteriorRootAssignment.totals, NodeRootAssignment.totals] at hpay
    rw [B.base.exterior.sum_groups (fun _ => leadingOrder D), B.base.node.sum_groups (fun _ _ => nodeLeading D)] at hpay
    have hnod : B.originalFold LevelOneRootColumn.leading (nodeLeading D) + on_b0.card ≤
        ∑ i ∈ nodeRoots data, nodeLeading D i := by
      have hsub_b0 : on_b0 ⊆ bounded := fun i hi => (Finset.mem_filter.mp hi).2.1
      have hdiff_H : (∑ i ∈ bounded, lead i) + on_b0.card ≤ ∑ i ∈ bounded, nodeLeading D i := by
        have hpt : ∀ i ∈ bounded, lead i + (if i ∈ on_b0 then (1 : ℤ) else 0) ≤ nodeLeading D i := by
          intro i hi; split_ifs with h0
          · have hk := (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
            have ha := (native_positive_at_three data B.base.inputs i hk (primitive i hk)).1
            have hl0 := (Finset.mem_filter.mp h0).2.2; omega
          · rw [add_zero]; exact (T.fits i hi).2.1
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub_b0, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        exact hsum
      have h_all_k (k : Fin 3) :
          (∑ j, ((boundedOriginalPalette B.mode (nodeKindOfIndex k)).get j).leading *
            (B.boundedNode (nodeKindOfIndex k)).tally j) + (if k = 0 then (on_b0.card : ℤ) else 0) ≤
          ∑ i ∈ boundedOriginalSites B.level (nodeKindOfIndex k), nodeLeading D i := by
        unfold PositiveColumnAssignment.tally; rw [sum_by_palette]
        by_cases hk0 : k = 0
        · subst hk0; rw [ite_eq_left rfl]; exact hdiff_H
        · rw [ite_eq_right hk0, add_zero]
          exact Finset.sum_le_sum fun i hi => ((B.boundedNode (nodeKindOfIndex k)).fits i hi).2.1
      have hsum_k := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun k _ => h_all_k k)
      rw [Finset.sum_add_distrib, B.sum_bounded_original] at hsum_k
      have hite0 : (∑ k : Fin 3, if k = 0 then (on_b0.card : ℤ) else 0) = on_b0.card := by
        rw [Fin.sum_univ_three]; simp only [↓reduceIte, Fin.reduceEq, add_zero]
      rw [hite0] at hsum_k
      have hall := sum_positive_nodes B.level (nodeLeading D)
      rw [Fin.sum_univ_succ] at hall
      change (∑ i ∈ positiveNodeGroup B.level .bounded, nodeLeading D i) + _ = _ at hall
      rw [bounded_positive_node_group] at hall; unfold PositiveLedger.originalFold
      linarith only [hsum_k, hall]
    unfold PositiveLedger.foldedLeadingResidual PositiveLedger.poleLeading
    linarith only [he, hpay, hnod]
  let j18 : Fin (boundedOriginalPalette B.mode .H).length := ⟨18, by rw [hm]; decide +kernel⟩
  let j21 : Fin (boundedOriginalPalette B.mode .H).length := ⟨21, by rw [hm]; decide +kernel⟩
  let j24 : Fin (boundedOriginalPalette B.mode .H).length := ⟨24, by rw [hm]; decide +kernel⟩
  have hb1_le : (on_b1.card : ℤ) ≤ T.tally j18 + T.tally j21 + T.tally j24 := by
    have hsub : on_b1 ⊆ bounded.filter fun i => T.tag i = j18 ∨ T.tag i = j21 ∨ T.tag i = j24 := by
      intro i hi; obtain ⟨_, hb, hl1, hro⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      rcases mode1_H_eligible_cols_eq hm (T.tag i) hl1 hro with h18 | h21 | h24
      · exact Or.inl (Fin.ext h18)
      · exact Or.inr (Or.inl (Fin.ext h21))
      · exact Or.inr (Or.inr (Fin.ext h24))
    have hc := Finset.card_le_card hsub
    have hsum_t : ((bounded.filter fun i => T.tag i = j18 ∨ T.tag i = j21 ∨ T.tag i = j24).card : ℤ) ≤
        T.tally j18 + T.tally j21 + T.tally j24 := by
      have h18 := Finset.card_union_le (bounded.filter fun i => T.tag i = j18) (bounded.filter fun i => T.tag i = j21)
      have h24 := Finset.card_union_le ((bounded.filter fun i => T.tag i = j18) ∪ (bounded.filter fun i => T.tag i = j21))
        (bounded.filter fun i => T.tag i = j24)
      have heq : (bounded.filter fun i => T.tag i = j18 ∨ T.tag i = j21 ∨ T.tag i = j24) =
          ((bounded.filter fun i => T.tag i = j18) ∪ (bounded.filter fun i => T.tag i = j21)) ∪
            (bounded.filter fun i => T.tag i = j24) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hi, h1 | h2 | h3⟩
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · exact Or.inl (Or.inr ⟨hi, h2⟩)
          · exact Or.inr ⟨hi, h3⟩
        · rintro ((⟨hi, h1⟩ | ⟨hi, h2⟩) | ⟨hi, h3⟩)
          · exact ⟨hi, Or.inl h1⟩
          · exact ⟨hi, Or.inr (Or.inl h2)⟩
          · exact ⟨hi, Or.inr (Or.inr h3)⟩
      have ht18 : T.tally j18 = ((bounded.filter fun i => T.tag i = j18).card : ℤ) := rfl
      have ht21 : T.tally j21 = ((bounded.filter fun i => T.tag i = j21).card : ℤ) := rfl
      have ht24 : T.tally j24 = ((bounded.filter fun i => T.tag i = j24).card : ℤ) := rfl
      rw [heq, ht18, ht21, ht24]; omega
    exact (Int.ofNat_le.mpr hc).trans hsum_t
  -- Step 5 (LEADING-WEIGHTED): every i ∈ on_agg has nodeLeading D i = 1, so for each alive (b,c),
  -- |(on_agg ∩ grp b c)| <= sum_(i in grp b c) nodeLeading D i = (B.originalBucket b 0 c).leading!
  have hagg_le : (on_agg.card : ℤ) ≤
      (B.originalBucket .remainder 0 0).leading + (B.originalBucket .highPole 0 0).leading +
      (B.originalBucket .largeOrder 0 0).leading + (B.originalBucket .highPole 0 2).leading +
      (B.originalBucket .largeOrder 0 2).leading + (B.originalBucket .largeOrder 0 4).leading +
      (B.originalBucket .remainder 0 5).leading + (B.originalBucket .highPole 0 5).leading +
      (B.originalBucket .largeOrder 0 5).leading + (B.originalBucket .remainder 0 6).leading +
      (B.originalBucket .highPole 0 6).leading + (B.originalBucket .largeOrder 0 6).leading := by
    let grp (b : PositiveRootBucket) (c : Fin 7) : Finset I := (B.base.node.positivePart B.level b).group 0 c
    have hlead (b : PositiveRootBucket) (c : Fin 7) :
        ((on_agg ∩ grp b c).card : ℤ) ≤ (B.originalBucket b 0 c).leading := by
      dsimp only [PositiveLedger.originalBucket, NodeRootAssignment.totals, grp]
      have h1 : ((on_agg ∩ grp b c).card : ℤ) = ∑ i ∈ on_agg ∩ grp b c, (nodeLeading D i : ℤ) := by
        have heq : ∀ i ∈ on_agg ∩ grp b c, nodeLeading D i = 1 := by
          intro i hi
          have hon := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
          have hk := (Finset.mem_filter.mp hon).2
          exact (native_positive_at_three data B.base.inputs i hk (primitive i hk)).1
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun i _ _ => Int.natCast_nonneg _)
    let aliveUnion : Finset I :=
      (on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪
      (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪
      (on_agg ∩ grp .remainder 5) ∪ (on_agg ∩ grp .highPole 5) ∪ (on_agg ∩ grp .largeOrder 5) ∪
      (on_agg ∩ grp .remainder 6) ∪ (on_agg ∩ grp .highPole 6) ∪ (on_agg ∩ grp .largeOrder 6)
    have hsub : on_agg ⊆ aliveUnion := by
      intro i hi
      obtain ⟨hon, hnb⟩ := Finset.mem_filter.mp hi
      obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hon
      obtain ⟨ha, hro⟩ := native_positive_at_three data B.base.inputs i hk (primitive i hk)
      let b := positiveNodeTag B.level i
      have hb : i ∈ positiveNodeGroup B.level b := Finset.mem_filter.mpr ⟨hr, rfl⟩
      have hbne : b ≠ .bounded := by
        intro heq; rw [heq, bounded_positive_node_group] at hb
        exact hnb (Finset.mem_filter.mpr ⟨hb, by rw [hk]; rfl⟩)
      have hmem_ig : ∀ c : Fin 7, B.base.node.tag i = c → i ∈ on_agg ∩ grp b c := fun c hc =>
        Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨hb, by rw [hk]; rfl, hc⟩⟩
      rcases positive_mode1_alive_bucket B hm i hr hk ha hro b hb hbne with
        ⟨hb_eq, h0 | h5 | h6⟩ | ⟨hb_eq, h0 | h2 | h5 | h6⟩ | ⟨hb_eq, hne1, hne3⟩
      · have hm' : i ∈ on_agg ∩ grp .remainder 0 := by rw [← hb_eq]; exact hmem_ig 0 h0
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm'))))))))))
      · have hm' : i ∈ on_agg ∩ grp .remainder 5 := by rw [← hb_eq]; exact hmem_ig 5 h5
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm')))))
      · have hm' : i ∈ on_agg ∩ grp .remainder 6 := by rw [← hb_eq]; exact hmem_ig 6 h6
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hm'))
      · have hm' : i ∈ on_agg ∩ grp .highPole 0 := by rw [← hb_eq]; exact hmem_ig 0 h0
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm'))))))))))
      · have hm' : i ∈ on_agg ∩ grp .highPole 2 := by rw [← hb_eq]; exact hmem_ig 2 h2
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm'))))))))
      · have hm' : i ∈ on_agg ∩ grp .highPole 5 := by rw [← hb_eq]; exact hmem_ig 5 h5
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm'))))
      · have hm' : i ∈ on_agg ∩ grp .highPole 6 := by rw [← hb_eq]; exact hmem_ig 6 h6
        simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inr hm')
      · have hlo : ∀ c : Fin 7, B.base.node.tag i = c → i ∈ on_agg ∩ grp .largeOrder c := fun c hc => by
          rw [← hb_eq]; exact hmem_ig c hc
        generalize hc : B.base.node.tag i = c at hne1 hne3
        fin_cases c
        · simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hlo 0 hc))))))))))
        · exact (hne1 rfl).elim
        · simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hlo 2 hc))))))))
        · exact (hne3 rfl).elim
        · simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hlo 4 hc)))))))
        · simp only [aliveUnion, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr (hlo 5 hc))))
        · simp only [aliveUnion, Finset.mem_union]; exact Or.inr (hlo 6 hc)
    have hcu : (aliveUnion.card : ℤ) ≤
        (on_agg ∩ grp .remainder 0).card + (on_agg ∩ grp .highPole 0).card +
        (on_agg ∩ grp .largeOrder 0).card + (on_agg ∩ grp .highPole 2).card +
        (on_agg ∩ grp .largeOrder 2).card + (on_agg ∩ grp .largeOrder 4).card +
        (on_agg ∩ grp .remainder 5).card + (on_agg ∩ grp .highPole 5).card +
        (on_agg ∩ grp .largeOrder 5).card + (on_agg ∩ grp .remainder 6).card +
        (on_agg ∩ grp .highPole 6).card + (on_agg ∩ grp .largeOrder 6).card := by
      have hle_nat : aliveUnion.card ≤
          (on_agg ∩ grp .remainder 0).card + (on_agg ∩ grp .highPole 0).card +
          (on_agg ∩ grp .largeOrder 0).card + (on_agg ∩ grp .highPole 2).card +
          (on_agg ∩ grp .largeOrder 2).card + (on_agg ∩ grp .largeOrder 4).card +
          (on_agg ∩ grp .remainder 5).card + (on_agg ∩ grp .highPole 5).card +
          (on_agg ∩ grp .largeOrder 5).card + (on_agg ∩ grp .remainder 6).card +
          (on_agg ∩ grp .highPole 6).card + (on_agg ∩ grp .largeOrder 6).card := by
        dsimp only [aliveUnion]
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪ (on_agg ∩ grp .remainder 5) ∪ (on_agg ∩ grp .highPole 5) ∪ (on_agg ∩ grp .largeOrder 5) ∪ (on_agg ∩ grp .remainder 6) ∪ (on_agg ∩ grp .highPole 6)) (on_agg ∩ grp .largeOrder 6)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪ (on_agg ∩ grp .remainder 5) ∪ (on_agg ∩ grp .highPole 5) ∪ (on_agg ∩ grp .largeOrder 5) ∪ (on_agg ∩ grp .remainder 6)) (on_agg ∩ grp .highPole 6)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪ (on_agg ∩ grp .remainder 5) ∪ (on_agg ∩ grp .highPole 5) ∪ (on_agg ∩ grp .largeOrder 5)) (on_agg ∩ grp .remainder 6)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪ (on_agg ∩ grp .remainder 5) ∪ (on_agg ∩ grp .highPole 5)) (on_agg ∩ grp .largeOrder 5)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4) ∪ (on_agg ∩ grp .remainder 5)) (on_agg ∩ grp .highPole 5)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2) ∪ (on_agg ∩ grp .largeOrder 4)) (on_agg ∩ grp .remainder 5)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2) ∪ (on_agg ∩ grp .largeOrder 2)) (on_agg ∩ grp .largeOrder 4)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0) ∪ (on_agg ∩ grp .highPole 2)) (on_agg ∩ grp .largeOrder 2)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0) ∪ (on_agg ∩ grp .largeOrder 0)) (on_agg ∩ grp .highPole 2)
        have := Finset.card_union_le ((on_agg ∩ grp .remainder 0) ∪ (on_agg ∩ grp .highPole 0)) (on_agg ∩ grp .largeOrder 0)
        have := Finset.card_union_le (on_agg ∩ grp .remainder 0) (on_agg ∩ grp .highPole 0)
        omega
      exact_mod_cast hle_nat
    have hsub_z : (on_agg.card : ℤ) ≤ aliveUnion.card := Int.ofNat_le.mpr (Finset.card_le_card hsub)
    linarith only [hsub_z, hcu,
      hlead .remainder 0, hlead .highPole 0, hlead .largeOrder 0, hlead .highPole 2,
      hlead .largeOrder 2, hlead .largeOrder 4, hlead .remainder 5, hlead .highPole 5,
      hlead .largeOrder 5, hlead .remainder 6, hlead .highPole 6, hlead .largeOrder 6]
  linarith only [hsplit, hon_le, hb0_le, hb1_le, hagg_le]

private theorem row_sharp_n3_mode1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 1)
    (kd : KerD45KData S) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (BetaKernel6410.Row.mk [(8, -1), (9, -1), (151, -1), (154, -1), (157, -1),
      (160, -1), (166, -1), (172, -1), (202, -1), (208, -1), (244, -1), (250, -1),
      (256, -1), (262, -1), (268, -1), (274, -1), (280, -1), (674, 1)] false).Holds
      (PositivePoint1.actual B hm kd) := by
  let x := PositivePoint1.actual B hm kd
  have h8 : x 8 = ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 8 (by decide)]; rfl
  have h9 : x 9 = (B.foldedLeadingResidual : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 9 (by decide)]; rfl
  have h151 : x 151 = ((B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 151 (by decide)]; rfl
  have h154 : x 154 = ((B.boundedNode .H).tally ⟨21, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 154 (by decide)]; rfl
  have h157 : x 157 = ((B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 157 (by decide)]; rfl
  have h160 : x 160 = ((B.originalBucket .remainder 0 0).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 160 (by decide)]; rfl
  have h166 : x 166 = ((B.originalBucket .highPole 0 0).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 166 (by decide)]; rfl
  have h172 : x 172 = ((B.originalBucket .largeOrder 0 0).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 172 (by decide)]; rfl
  have h202 : x 202 = ((B.originalBucket .highPole 0 2).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 202 (by decide)]; rfl
  have h208 : x 208 = ((B.originalBucket .largeOrder 0 2).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 208 (by decide)]; rfl
  have h244 : x 244 = ((B.originalBucket .largeOrder 0 4).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 244 (by decide)]; rfl
  have h250 : x 250 = ((B.originalBucket .remainder 0 5).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 250 (by decide)]; rfl
  have h256 : x 256 = ((B.originalBucket .highPole 0 5).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 256 (by decide)]; rfl
  have h262 : x 262 = ((B.originalBucket .largeOrder 0 5).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 262 (by decide)]; rfl
  have h268 : x 268 = ((B.originalBucket .remainder 0 6).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 268 (by decide)]; rfl
  have h274 : x 274 = ((B.originalBucket .highPole 0 6).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 274 (by decide)]; rfl
  have h280 : x 280 = ((B.originalBucket .largeOrder 0 6).leading : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 280 (by decide)]; rfl
  have h674 : x 674 = (D.n3 : ℚ) := by
    dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 674 (by decide)]; rfl
  have hq : ((D.n3 : ℤ) : ℚ) ≤ ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) +
      B.foldedLeadingResidual +
      (B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨21, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ +
      (B.originalBucket .remainder 0 0).leading + (B.originalBucket .highPole 0 0).leading +
      (B.originalBucket .largeOrder 0 0).leading + (B.originalBucket .highPole 0 2).leading +
      (B.originalBucket .largeOrder 0 2).leading + (B.originalBucket .largeOrder 0 4).leading +
      (B.originalBucket .remainder 0 5).leading + (B.originalBucket .highPole 0 5).leading +
      (B.originalBucket .largeOrder 0 5).leading + (B.originalBucket .remainder 0 6).leading +
      (B.originalBucket .highPole 0 6).leading + (B.originalBucket .largeOrder 0 6).leading := by
    exact_mod_cast sharp_eligible_high_budget_mode1 B hm cap primitive
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil]
  change (-1 : ℚ) * x 8 + ((-1 : ℚ) * x 9 + ((-1 : ℚ) * x 151 + ((-1 : ℚ) * x 154 +
    ((-1 : ℚ) * x 157 + ((-1 : ℚ) * x 160 + ((-1 : ℚ) * x 166 + ((-1 : ℚ) * x 172 +
    ((-1 : ℚ) * x 202 + ((-1 : ℚ) * x 208 + ((-1 : ℚ) * x 244 + ((-1 : ℚ) * x 250 +
    ((-1 : ℚ) * x 256 + ((-1 : ℚ) * x 262 + ((-1 : ℚ) * x 268 + ((-1 : ℚ) * x 274 +
    ((-1 : ℚ) * x 280 + ((1 : ℚ) * x 674 + 0))))))))))))))))) ≤ 0
  rw [h8, h9, h151, h154, h157, h160, h166, h172, h202, h208, h244, h250, h256, h262, h268, h274, h280, h674]
  push_cast at hq ⊢
  linarith only [hq]

/-! ### Model PM1 (`BetaKernel6410.PM1`) -/

theorem native_pm1_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 2)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 52109)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 150005)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6413ThirdMarkedB.Long.AffinePassFor f denDegree true)
    (unpaidC : ¬B6412ThirdMarked.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 1 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 1 e
  have hm : B.mode = 1 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 52109 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 150005 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint1.actual B hm kd
  have hx : x 0 = 1 := PositivePoint1.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 10 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have cn0 : x 673 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 673 (by decide)]; rfl
  have cn3 : x 674 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 674 (by decide)]; rfl
  have cf1 : x 675 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 675 (by decide)]; rfl
  have cE : x 676 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 676 (by decide)]; rfl
  have cn1 : x 679 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 679 (by decide)]; rfl
  have ctau : x 682 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 682 (by decide)]; rfl
  have hfail := longPassB_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hfailC := longPass_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaidC)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM1.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm1_size10
    have hsz7 := BetaKernel6410RowMatch.pm1_size7
    by_cases hlt : i < 658
    · by_cases h110 : i = 110
      · subst h110
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 110 hi 0 (by decide) _ rfl
          (row_tan10 hx c10z (cn0.trans (Int.cast_natCast _).symm) (cf1.trans (Int.cast_natCast _).symm) ta)
      · by_cases h123 : i = 123
        · subst h123
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 123 hi 1 (by decide) _ rfl
            (row_al hx cn3 cf1 cE alphabet)
        · have hns : ([110, 123] : List ℕ).contains i = false := by simp [h110, h123]
          have h_old := PositivePoint1.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax i hlt h110 h123
          exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta1.rows BetaKernel6410.PM1.rows 0 0 658 [110, 123]
            BetaKernel6410RowMatch.match_pm1 i (Nat.zero_le i) (by omega) hi (by omega) hns
            (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 658 ≤ i := by omega
      have hlt_tot : i < 706 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 658 hi 2 (by decide) _ rfl
          (row_bm_B hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 659 hi 3 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 38 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; unfold PositiveColumnAssignment.tally; exact Int.natCast_nonneg _))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 660 hi 4 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 67 (by decide)]; rfl) (B.exterior_nonnegative .highPole 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 661 hi 5 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 85 (by decide)]; rfl) (B.exterior_nonnegative .highPole 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 662 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 73 (by decide)]; rfl) (B.exterior_nonnegative .largeOrder 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 663 hi 7 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 91 (by decide)]; rfl) (B.exterior_nonnegative .largeOrder 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 664 hi 8 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 61 (by decide)]; rfl) (B.exterior_nonnegative .remainder 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 665 hi 9 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 61 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 62 (by decide)]; rfl) (B.exterior_geometry .remainder 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 666 hi 10 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 79 (by decide)]; rfl) (B.exterior_nonnegative .remainder 2).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 667 hi 11 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 79 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 80 (by decide)]; rfl) (B.exterior_geometry .remainder 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 668 hi 12 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 165 (by decide)]; rfl) (B.original_geometry .highPole 0 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 669 hi 13 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 185 (by decide)]; rfl) (B.original_geometry .highPole 0 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 670 hi 14 (by decide) _ rfl
          (row_eq_scale (c := 4) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 182 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 183 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; have h := (B.original_sizes .highPole 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 671 hi 15 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 219 (by decide)]; rfl) (B.original_geometry .highPole 0 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 672 hi 16 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 237 (by decide)]; rfl) (B.original_geometry .highPole 0 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 673 hi 17 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 347 (by decide)]; rfl) (B.original_geometry .highPole 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 674 hi 18 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 368 (by decide)]; rfl) (B.original_geometry .highPole 1 1).2.2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 675 hi 19 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 401 (by decide)]; rfl) (B.original_geometry .highPole 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 676 hi 20 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 419 (by decide)]; rfl) (B.original_geometry .highPole 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 677 hi 21 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 528 (by decide)]; rfl) (B.original_geometry .highPole 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 678 hi 22 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 582 (by decide)]; rfl) (B.original_geometry .highPole 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 679 hi 23 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 600 (by decide)]; rfl) (B.original_geometry .highPole 2 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 680 hi 24 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 171 (by decide)]; rfl) (B.original_geometry .largeOrder 0 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 681 hi 25 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 225 (by decide)]; rfl) (B.original_geometry .largeOrder 0 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 682 hi 26 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 243 (by decide)]; rfl) (B.original_geometry .largeOrder 0 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 683 hi 27 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 353 (by decide)]; rfl) (B.original_geometry .largeOrder 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 684 hi 28 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 370 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 685 hi 29 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 371 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 686 hi 30 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 407 (by decide)]; rfl) (B.original_geometry .largeOrder 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 687 hi 31 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 425 (by decide)]; rfl) (B.original_geometry .largeOrder 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 688 hi 32 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 534 (by decide)]; rfl) (B.original_geometry .largeOrder 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 689 hi 33 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 588 (by decide)]; rfl) (B.original_geometry .largeOrder 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 690 hi 34 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 606 (by decide)]; rfl) (B.original_geometry .largeOrder 2 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 691 hi 35 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 158 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 159 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 0).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 692 hi 36 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 179 (by decide)]; rfl) (B.original_geometry .remainder 0 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 693 hi 37 (by decide) _ rfl
          (row_eq_scale (c := 4) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 176 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 177 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; have h := (B.original_sizes .remainder 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 694 hi 38 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 212 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 213 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 3).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 695 hi 39 (by decide) _ rfl
          (row_le_int_scale (c := 1) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 230 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 231 (by decide)]; rfl) (by dsimp only [PositivePoint1.nativeInput]; simpa using (B.original_geometry .remainder 0 4).1))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 696 hi 40 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 341 (by decide)]; rfl) (B.original_geometry .remainder 1 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 697 hi 41 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 362 (by decide)]; rfl) (B.original_geometry .remainder 1 1).2.2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 698 hi 42 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 395 (by decide)]; rfl) (B.original_geometry .remainder 1 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 699 hi 43 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 413 (by decide)]; rfl) (B.original_geometry .remainder 1 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 700 hi 44 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 522 (by decide)]; rfl) (B.original_geometry .remainder 2 0).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 701 hi 45 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 576 (by decide)]; rfl) (B.original_geometry .remainder 2 3).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 702 hi 46 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint1.actual_base B hm kd 594 (by decide)]; rfl) (B.original_geometry .remainder 2 4).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 703 hi 47 (by decide) _ rfl
          (row_bm hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfailC)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 704 hi 48 (by decide) _ rfl
          (row_sharp_n3_mode1 B hm kd low.orderCap (fun j _ => d.primitiveFibre j))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM1.rows BetaKernel6410RowMatch.pm1_extras BetaKernel6410RowMatch.pm1_extras_ok 705 hi 49 (by decide) _ rfl
          (row_le_nat cf1 cn1 sub)
  exact BetaKernel6410.PM1Native.exclude_from_window s kd (nativeWindow low) x hx
    (fun j => PositivePoint1.actual_table B hm kd j) cn0 cn1 cn3 hsat

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
