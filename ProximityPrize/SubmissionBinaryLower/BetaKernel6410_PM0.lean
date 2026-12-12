import ProximityPrize.SubmissionBinaryLower.BetaKernelOdeCuts6415
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_Common
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_MatchPM0
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0Connected
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM0_6410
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
attribute [local irreducible] BetaKernel6410.PM0.rows positiveBeta0.rows


/-! ### Sharp order-three budget at mode `0` (`H_mode = 2`) -/

private theorem nodeRootClass_mode0_remainder (c : Fin 7) (H ρ m : ℤ)
    (hmid : 0 ≤ H) (hm0 : 0 ≤ m) (hrho : 0 < ρ) (hrem : 21 ≤ 1 + H)
    (hcls : nodeRootClass c 3 1 H ρ 2 m) : c = 0 ∨ c = 5 := by
  fin_cases c
  · exact Or.inl rfl
  · rcases hcls with ⟨_, h2, _⟩; omega
  · rcases hcls with ⟨_, h2⟩; omega
  · rcases hcls with ⟨h1, h2, _⟩; omega
  · rcases hcls with ⟨h1, h2⟩; omega
  · exact Or.inr rfl
  · rcases hcls with ⟨h1, _, h3⟩; omega

private theorem nodeRootClass_mode0_highPole (c : Fin 7) (H ρ m : ℤ)
    (hmid : 0 ≤ H) (hm0 : 0 ≤ m) (hpole : 6 ≤ ρ)
    (hcls : nodeRootClass c 3 1 H ρ 2 m) : c = 0 ∨ c = 2 := by
  fin_cases c
  · exact Or.inl rfl
  · rcases hcls with ⟨_, h2, _⟩; omega
  · exact Or.inr rfl
  · rcases hcls with ⟨h1, _, _⟩; omega
  · rcases hcls with ⟨h1, _⟩; omega
  · rcases hcls with ⟨h1, _, _⟩; omega
  · rcases hcls with ⟨h1, _, _⟩; omega

private theorem positive_mode0_empty_bucket {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 0)
    (i : I) (hi : i ∈ nodeRoots data) (hk : D.k i = 3)
    (ha : nodeLeading D i = 1) (hrho : 0 < nodeROrder data i)
    (b : PositiveRootBucket) (hb : i ∈ positiveNodeGroup B.level b) (hbne : b ≠ .bounded) :
    (b = .remainder ∧ (B.base.node.tag i = 0 ∨ B.base.node.tag i = 5)) ∨
    (b = .highPole ∧ (B.base.node.tag i = 0 ∨ B.base.node.tag i = 2)) ∨
    (b = .largeOrder ∧ B.base.node.tag i ≠ 1) := by
  have hord : B.level.modeledOrder = 2 := by rw [B.order_eq, hm]; decide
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
    have hrem : 21 ≤ 1 + nodeMiddle D i := by omega
    exact Or.inl ⟨rfl, nodeRootClass_mode0_remainder (B.base.node.tag i) (nodeMiddle D i)
      (nodeROrder data i) (B.base.node.m i) hmid hm0 hrho hrem hcls⟩
  | highPole =>
    dsimp only [positiveRootBucket] at hspec
    rw [hspec.1] at hcls
    have hpole : 6 ≤ nodeROrder data i := by omega
    exact Or.inr (Or.inl ⟨rfl, nodeRootClass_mode0_highPole (B.base.node.tag i) (nodeMiddle D i)
      (nodeROrder data i) (B.base.node.m i) hmid hm0 hpole hcls⟩)
  | largeOrder =>
    right; right; refine ⟨rfl, ?_⟩
    intro hc1
    rw [hc1] at hcls
    rcases hcls with ⟨_, h2, _⟩
    omega

private theorem mode0_H_eligible_cols :
    ∀ j : Fin (boundedOriginalPalette 0 .H).length,
      ((boundedOriginalPalette 0 .H).get j).leading = 1 →
      0 < ((boundedOriginalPalette 0 .H).get j).order →
      j.val = 18 ∨ j.val = 22 ∨ j.val = 24 := by
  decide +kernel

private theorem mode_H_eligible_cols {m : Fin 4} (hm : m = 0)
    (j : Fin (boundedOriginalPalette m .H).length)
    (h1 : ((boundedOriginalPalette m .H).get j).leading = 1)
    (h2 : 0 < ((boundedOriginalPalette m .H).get j).order) :
    j.val = 18 ∨ j.val = 22 ∨ j.val = 24 := by
  subst hm
  exact mode0_H_eligible_cols j h1 h2

private theorem sharp_eligible_high_budget_mode0 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 0)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (D.n3 : ℤ) ≤ (∑ x ∈ offRootZeros data, ROrder data x) + B.foldedLeadingResidual +
      (B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨22, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ +
      (B.originalBucket .remainder 0 0).count + (B.originalBucket .highPole 0 0).count +
      (B.originalBucket .largeOrder 0 0).count + (B.originalBucket .highPole 0 2).count +
      (B.originalBucket .largeOrder 0 2).count + (B.originalBucket .largeOrder 0 3).count +
      (B.originalBucket .largeOrder 0 4).count + (B.originalBucket .remainder 0 5).count +
      (B.originalBucket .largeOrder 0 5).count + (B.originalBucket .largeOrder 0 6).count := by
  classical
  let on := (nodeRoots data).filter fun i => D.k i = 3
  let bounded := boundedOriginalSites B.level .H
  let T := B.boundedNode .H
  let lead : I → ℤ := fun i => ((boundedOriginalPalette B.mode .H).get (T.tag i)).leading
  let rho : I → ℤ := fun i => ((boundedOriginalPalette B.mode .H).get (T.tag i)).order
  -- Step 1: Split D.n3 ≤ offRootZeros + |on| (same as native_three_eligible_tally)
  have hsplit : (D.n3 : ℤ) ≤ (∑ x ∈ offRootZeros data, ROrder data x) + on.card := by
    let three := Finset.univ.filter fun i : I => 3 ≤ D.k i
    let off := three.filter fun i => i ∉ nodeRoots data
    have hthree : three.card = D.n3 := by
      unfold KerD45Data.n3; rfl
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
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨ht, hr⟩ := Finset.mem_filter.mp hi
      have k := koff i ht
      exact mapped_zero_off_root data i hr (native_positive_at_three data B.base.inputs i k (primitive i k)).2
    have hoff : (off.card : ℤ) ≤ ∑ x ∈ offRootZeros data, ROrder data x := by
      have pos (x : AlgebraicClosure Fld) (hx : x ∈ off.map nativeDomainEmbedding) : (1 : ℤ) ≤ ROrder data x := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        have k := koff i (Finset.mem_filter.mp hi).1
        have rp := (native_positive_at_three data B.base.inputs i k (primitive i k)).2
        rw [node_rOrder_mapped]; omega
      have lo := Finset.sum_le_sum pos
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_map] at lo
      refine lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hmap ?_)
      intro x hx _
      have ne : extend (algebraMap Fld (AlgebraicClosure Fld)) data.R ≠ 0 :=
        (_root_.map_ne_zero (extend (algebraMap Fld (AlgebraicClosure Fld)))).mpr data.R_ne
      have nn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr ne)
      have h := (rootMultiplicity_pos nn).mpr
        ((mem_roots nn).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
      rw [← pos_ord_eq_num_mult] at h
      change 0 < (ROrder data x).toNat at h; omega
    have hh : (on.card : ℤ) + off.card = (D.n3 : ℤ) := by exact_mod_cast hcard
    omega
  -- Step 2: Partition on into on_b0 (bounded, lead=0), on_b1 (bounded, lead=1, rho>0), and on_agg (unbounded)
  let on_b0 := on.filter fun i => i ∈ bounded ∧ lead i ≤ 0
  let on_b1 := on.filter fun i => i ∈ bounded ∧ lead i = 1 ∧ 0 < rho i
  let on_agg := on.filter fun i => i ∉ bounded
  -- Every i ∈ on has nodeLeading = 1 and nodeROrder > 0, so on ⊆ on_b0 ∪ on_b1 ∪ on_agg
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
    have h2 := Finset.card_union_le on_b0 on_b1
    omega
  -- Step 3: |on_b0| ≤ B.foldedLeadingResidual (exact slack between nodeLeading=1 and lead≤0!)
  have hb0_le : (on_b0.card : ℤ) ≤ B.foldedLeadingResidual := by
    have he := B.exterior_fold_le LevelOneRootColumn.leading (leadingOrder D) (leadingOrder D)
      (fun x hx => (B.boundedExterior.fits x hx).2.1) (fun _ _ _ => le_rfl)
    have hpay := B.base.representedLeading_le
    unfold J0Ledger.representedLeading at hpay
    simp only [ExteriorRootAssignment.totals, NodeRootAssignment.totals] at hpay
    rw [B.base.exterior.sum_groups (fun _ => leadingOrder D),
      B.base.node.sum_groups (fun _ _ => nodeLeading D)] at hpay
    have hnod : B.originalFold LevelOneRootColumn.leading (nodeLeading D) + on_b0.card ≤
        ∑ i ∈ nodeRoots data, nodeLeading D i := by
      have hsub_b0 : on_b0 ⊆ bounded := fun i hi => (Finset.mem_filter.mp hi).2.1
      have hdiff_H : (∑ i ∈ bounded, lead i) + on_b0.card ≤ ∑ i ∈ bounded, nodeLeading D i := by
        have hpt : ∀ i ∈ bounded, lead i + (if i ∈ on_b0 then (1 : ℤ) else 0) ≤ nodeLeading D i := by
          intro i hi
          split_ifs with h0
          · have hmem := (Finset.mem_filter.mp h0).1
            have hk := (Finset.mem_filter.mp hmem).2
            have ha := (native_positive_at_three data B.base.inputs i hk (primitive i hk)).1
            have hl0 := (Finset.mem_filter.mp h0).2.2
            omega
          · rw [add_zero]; exact (T.fits i hi).2.1
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub_b0, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        exact hsum
      have h_all_k (k : Fin 3) :
          (∑ j, ((boundedOriginalPalette B.mode (nodeKindOfIndex k)).get j).leading *
            (B.boundedNode (nodeKindOfIndex k)).tally j) + (if k = 0 then (on_b0.card : ℤ) else 0) ≤
          ∑ i ∈ boundedOriginalSites B.level (nodeKindOfIndex k), nodeLeading D i := by
        unfold PositiveColumnAssignment.tally
        rw [sum_by_palette]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_left rfl]
          exact hdiff_H
        · rw [ite_eq_right hk0, add_zero]
          exact Finset.sum_le_sum fun i hi => ((B.boundedNode (nodeKindOfIndex k)).fits i hi).2.1
      have hsum_k := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun k _ => h_all_k k)
      rw [Finset.sum_add_distrib, B.sum_bounded_original] at hsum_k
      have hite0 : (∑ k : Fin 3, if k = 0 then (on_b0.card : ℤ) else 0) = on_b0.card := by
        rw [Fin.sum_univ_three]
        simp only [↓reduceIte, Fin.reduceEq, add_zero]
      rw [hite0] at hsum_k
      have hall := sum_positive_nodes B.level (nodeLeading D)
      rw [Fin.sum_univ_succ] at hall
      change (∑ i ∈ positiveNodeGroup B.level .bounded, nodeLeading D i) + _ = _ at hall
      rw [bounded_positive_node_group] at hall
      unfold PositiveLedger.originalFold
      linarith only [hsum_k, hall]
    unfold PositiveLedger.foldedLeadingResidual PositiveLedger.poleLeading
    linarith only [he, hpay, hnod]
  -- Step 4: |on_b1| ≤ tally 18 + tally 22 + tally 24 (the exact 3 lead=1, order>0 columns of H2!)
  let j18 : Fin (boundedOriginalPalette B.mode .H).length := ⟨18, by rw [hm]; decide +kernel⟩
  let j22 : Fin (boundedOriginalPalette B.mode .H).length := ⟨22, by rw [hm]; decide +kernel⟩
  let j24 : Fin (boundedOriginalPalette B.mode .H).length := ⟨24, by rw [hm]; decide +kernel⟩
  have hb1_le : (on_b1.card : ℤ) ≤ T.tally j18 + T.tally j22 + T.tally j24 := by
    have hsub : on_b1 ⊆ bounded.filter fun i =>
        T.tag i = j18 ∨ T.tag i = j22 ∨ T.tag i = j24 := by
      intro i hi
      obtain ⟨_, hb, hl1, hro⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      have h1 : ((boundedOriginalPalette B.mode .H).get (T.tag i)).leading = 1 := hl1
      have h2 : 0 < ((boundedOriginalPalette B.mode .H).get (T.tag i)).order := hro
      rcases mode_H_eligible_cols hm (T.tag i) h1 h2 with h18 | h22 | h24
      · exact Or.inl (Fin.ext h18)
      · exact Or.inr (Or.inl (Fin.ext h22))
      · exact Or.inr (Or.inr (Fin.ext h24))
    have hc := Finset.card_le_card hsub
    have hsum_t : ((bounded.filter fun i =>
        T.tag i = j18 ∨ T.tag i = j22 ∨ T.tag i = j24).card : ℤ) ≤
        T.tally j18 + T.tally j22 + T.tally j24 := by
      have h18 := Finset.card_union_le
        (bounded.filter fun i => T.tag i = j18)
        (bounded.filter fun i => T.tag i = j22)
      have h24 := Finset.card_union_le
        ((bounded.filter fun i => T.tag i = j18) ∪ (bounded.filter fun i => T.tag i = j22))
        (bounded.filter fun i => T.tag i = j24)
      have heq : (bounded.filter fun i => T.tag i = j18 ∨ T.tag i = j22 ∨ T.tag i = j24) =
          ((bounded.filter fun i => T.tag i = j18) ∪ (bounded.filter fun i => T.tag i = j22)) ∪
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
      have ht22 : T.tally j22 = ((bounded.filter fun i => T.tag i = j22).card : ℤ) := rfl
      have ht24 : T.tally j24 = ((bounded.filter fun i => T.tag i = j24).card : ℤ) := rfl
      rw [heq, ht18, ht22, ht24]
      omega
    exact (Int.ofNat_le.mpr hc).trans hsum_t
  -- Step 5: |on_agg| ≤ sum of the 10 alive (b, 0, c) buckets!
  have hagg_le : (on_agg.card : ℤ) ≤
      (B.originalBucket .remainder 0 0).count + (B.originalBucket .highPole 0 0).count +
      (B.originalBucket .largeOrder 0 0).count + (B.originalBucket .highPole 0 2).count +
      (B.originalBucket .largeOrder 0 2).count + (B.originalBucket .largeOrder 0 3).count +
      (B.originalBucket .largeOrder 0 4).count + (B.originalBucket .remainder 0 5).count +
      (B.originalBucket .largeOrder 0 5).count + (B.originalBucket .largeOrder 0 6).count := by
    let grp (b : PositiveRootBucket) (c : Fin 7) : Finset I :=
      (B.base.node.positivePart B.level b).group 0 c
    have hcnt (b : PositiveRootBucket) (c : Fin 7) :
        (B.originalBucket b 0 c).count = ((grp b c).card : ℤ) := rfl
    simp only [hcnt]
    let aliveUnion : Finset I :=
      grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪
      grp .largeOrder 2 ∪ grp .largeOrder 3 ∪ grp .largeOrder 4 ∪ grp .remainder 5 ∪
      grp .largeOrder 5 ∪ grp .largeOrder 6
    have hsub : on_agg ⊆ aliveUnion := by
      intro i hi
      obtain ⟨hon, hnb⟩ := Finset.mem_filter.mp hi
      obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hon
      obtain ⟨ha, hro⟩ := native_positive_at_three data B.base.inputs i hk (primitive i hk)
      -- i belongs to positiveNodeGroup B.level b for some b ≠ .bounded!
      let b := positiveNodeTag B.level i
      have hb : i ∈ positiveNodeGroup B.level b := Finset.mem_filter.mpr ⟨hr, rfl⟩
      have hbne : b ≠ .bounded := by
        intro heq
        rw [heq, bounded_positive_node_group] at hb
        exact hnb (Finset.mem_filter.mpr ⟨hb, by rw [hk]; rfl⟩)
      have hmem_grp : ∀ c : Fin 7, B.base.node.tag i = c → i ∈ grp b c := by
        intro c hc
        exact Finset.mem_filter.mpr ⟨hb, by rw [hk]; rfl, hc⟩
      rcases positive_mode0_empty_bucket B hm i hr hk ha hro b hb hbne with
        ⟨hb_eq, h0 | h5⟩ | ⟨hb_eq, h0 | h2⟩ | ⟨hb_eq, hne1⟩
      · have hmem : i ∈ grp .remainder 0 := by rw [← hb_eq]; exact hmem_grp 0 h0
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))))))))
      · have hmem : i ∈ grp .remainder 5 := by rw [← hb_eq]; exact hmem_grp 5 h5
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
      · have hmem : i ∈ grp .highPole 0 := by rw [← hb_eq]; exact hmem_grp 0 h0
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))))))))
      · have hmem : i ∈ grp .highPole 2 := by rw [← hb_eq]; exact hmem_grp 2 h2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))))))
      · have hmem_lo : ∀ c : Fin 7, B.base.node.tag i = c → i ∈ grp .largeOrder c := by
          intro c hc; rw [← hb_eq]; exact hmem_grp c hc
        generalize hc : B.base.node.tag i = c at hne1
        fin_cases c
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_lo 0 hc))))))))
        · exact (hne1 rfl).elim
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_lo 2 hc))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_lo 3 hc)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_lo 4 hc))))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_lo 5 hc))
        · exact Finset.mem_union_right _ (hmem_lo 6 hc)
    have hcu : aliveUnion.card ≤
        (grp .remainder 0).card + (grp .highPole 0).card + (grp .largeOrder 0).card +
        (grp .highPole 2).card + (grp .largeOrder 2).card + (grp .largeOrder 3).card +
        (grp .largeOrder 4).card + (grp .remainder 5).card + (grp .largeOrder 5).card +
        (grp .largeOrder 6).card := by
      have h1 := Finset.card_union_le (grp .remainder 0) (grp .highPole 0)
      have h2 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0) (grp .largeOrder 0)
      have h3 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0) (grp .highPole 2)
      have h4 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2) (grp .largeOrder 2)
      have h5 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪ grp .largeOrder 2) (grp .largeOrder 3)
      have h6 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪ grp .largeOrder 2 ∪ grp .largeOrder 3) (grp .largeOrder 4)
      have h7 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪ grp .largeOrder 2 ∪ grp .largeOrder 3 ∪ grp .largeOrder 4) (grp .remainder 5)
      have h8 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪ grp .largeOrder 2 ∪ grp .largeOrder 3 ∪ grp .largeOrder 4 ∪ grp .remainder 5) (grp .largeOrder 5)
      have h9 := Finset.card_union_le (grp .remainder 0 ∪ grp .highPole 0 ∪ grp .largeOrder 0 ∪ grp .highPole 2 ∪ grp .largeOrder 2 ∪ grp .largeOrder 3 ∪ grp .largeOrder 4 ∪ grp .remainder 5 ∪ grp .largeOrder 5) (grp .largeOrder 6)
      dsimp only [aliveUnion]; omega
    have hle := (Finset.card_le_card hsub).trans hcu
    exact_mod_cast hle
  linarith only [hsplit, hon_le, hb0_le, hb1_le, hagg_le]

private theorem row_sharp_n3_mode0 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode = 0)
    (kd : KerD45KData S) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (BetaKernel6410.Row.mk [(8, -1), (9, -1), (149, -1), (153, -1), (155, -1), (156, -1),
      (162, -1), (168, -1), (198, -1), (204, -1), (222, -1), (240, -1), (246, -1), (258, -1),
      (276, -1), (666, 1)] false).Holds (PositivePoint0.actual B hm kd) := by
  let x := PositivePoint0.actual B hm kd
  have h8 : x 8 = ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 8 (by decide)]; rfl
  have h9 : x 9 = (B.foldedLeadingResidual : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 9 (by decide)]; rfl
  have h149 : x 149 = ((B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 149 (by decide)]; rfl
  have h153 : x 153 = ((B.boundedNode .H).tally ⟨22, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 153 (by decide)]; rfl
  have h155 : x 155 = ((B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 155 (by decide)]; rfl
  have h156 : x 156 = ((B.originalBucket .remainder 0 0).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 156 (by decide)]; rfl
  have h162 : x 162 = ((B.originalBucket .highPole 0 0).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 162 (by decide)]; rfl
  have h168 : x 168 = ((B.originalBucket .largeOrder 0 0).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 168 (by decide)]; rfl
  have h198 : x 198 = ((B.originalBucket .highPole 0 2).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 198 (by decide)]; rfl
  have h204 : x 204 = ((B.originalBucket .largeOrder 0 2).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 204 (by decide)]; rfl
  have h222 : x 222 = ((B.originalBucket .largeOrder 0 3).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 222 (by decide)]; rfl
  have h240 : x 240 = ((B.originalBucket .largeOrder 0 4).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 240 (by decide)]; rfl
  have h246 : x 246 = ((B.originalBucket .remainder 0 5).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 246 (by decide)]; rfl
  have h258 : x 258 = ((B.originalBucket .largeOrder 0 5).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 258 (by decide)]; rfl
  have h276 : x 276 = ((B.originalBucket .largeOrder 0 6).count : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 276 (by decide)]; rfl
  have h666 : x 666 = (D.n3 : ℚ) := by
    dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 666 (by decide)]; rfl
  have hq : ((D.n3 : ℤ) : ℚ) ≤ ((∑ z ∈ offRootZeros data, ROrder data z : ℤ) : ℚ) +
      B.foldedLeadingResidual +
      (B.boundedNode .H).tally ⟨18, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨22, by rw [hm]; decide +kernel⟩ +
      (B.boundedNode .H).tally ⟨24, by rw [hm]; decide +kernel⟩ +
      (B.originalBucket .remainder 0 0).count + (B.originalBucket .highPole 0 0).count +
      (B.originalBucket .largeOrder 0 0).count + (B.originalBucket .highPole 0 2).count +
      (B.originalBucket .largeOrder 0 2).count + (B.originalBucket .largeOrder 0 3).count +
      (B.originalBucket .largeOrder 0 4).count + (B.originalBucket .remainder 0 5).count +
      (B.originalBucket .largeOrder 0 5).count + (B.originalBucket .largeOrder 0 6).count := by
    exact_mod_cast sharp_eligible_high_budget_mode0 B hm cap primitive
  simp only [BetaKernel6410.Row.Holds, Bool.false_eq_true, ↓reduceIte, BetaKernel6410.eval,
    List.map, List.sum_cons, List.sum_nil]
  change (-1 : ℚ) * x 8 + ((-1 : ℚ) * x 9 + ((-1 : ℚ) * x 149 + ((-1 : ℚ) * x 153 +
    ((-1 : ℚ) * x 155 + ((-1 : ℚ) * x 156 + ((-1 : ℚ) * x 162 + ((-1 : ℚ) * x 168 +
    ((-1 : ℚ) * x 198 + ((-1 : ℚ) * x 204 + ((-1 : ℚ) * x 222 + ((-1 : ℚ) * x 240 +
    ((-1 : ℚ) * x 246 + ((-1 : ℚ) * x 258 + ((-1 : ℚ) * x 276 + ((1 : ℚ) * x 666 + 0))))))))))))))) ≤ 0
  rw [h8, h9, h149, h153, h155, h156, h162, h168, h198, h204, h222, h240, h246, h258, h276, h666]
  push_cast at hq ⊢
  linarith only [hq]

/-! ### Model PM0 (`BetaKernel6410.PM0`) -/

private theorem closeOdePM0 (v : Fin 49 → ℚ) (x : ℕ → ℚ) (hx : x 0 = 1)
    (hsat : Satisfies BetaKernel6410.PM0.rows x)
    (coord : ∀ j : Fin 49, x (676+j.val) = v j)
    (nonnegative : ∀ j, 0≤v j) (table : ∀ row∈bRows, RowSatLe v row)
    (o : Fin 7) (hu : ∀ row∈B6415Ode.leRows o, RowSatLe v row)
    (he : ∀ row∈B6415Ode.eqRows o, RowSatEq v row)
    (link0 : 1*x 665+(-2097152*x 676+0)=0)
    (link1 : 1*x 671+(-2097152*x 677+0)=0)
    (link2 : 1*x 666+(-2097152*x 679+0)=0)
    (link3 : 5242874*x 0+(1*x 1+(-1048575*x 724+0))=0) : False := by
  have common : Satisfies BetaKernel6410.PM0.commonCuts x := by
    intro i hi
    change i < 43 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 bRow0 _ x hx coord (by decide) (by decide) (table bRow0 (List.getElem_mem (l := bRows) (n := 0) (by decide)))
    · exact B6415Ode.lift_le 676 bRow1 _ x hx coord (by decide) (by decide) (table bRow1 (List.getElem_mem (l := bRows) (n := 1) (by decide)))
    · exact B6415Ode.lift_le 676 bRow5 _ x hx coord (by decide) (by decide) (table bRow5 (List.getElem_mem (l := bRows) (n := 5) (by decide)))
    · exact B6415Ode.lift_le 676 bRow9 _ x hx coord (by decide) (by decide) (table bRow9 (List.getElem_mem (l := bRows) (n := 9) (by decide)))
    · exact B6415Ode.lift_le 676 bRow13 _ x hx coord (by decide) (by decide) (table bRow13 (List.getElem_mem (l := bRows) (n := 13) (by decide)))
    · exact B6415Ode.lift_le 676 bRow26 _ x hx coord (by decide) (by decide) (table bRow26 (List.getElem_mem (l := bRows) (n := 26) (by decide)))
    · exact B6415Ode.lift_le 676 bRow28 _ x hx coord (by decide) (by decide) (table bRow28 (List.getElem_mem (l := bRows) (n := 28) (by decide)))
    · exact B6415Ode.lift_le 676 bRow31 _ x hx coord (by decide) (by decide) (table bRow31 (List.getElem_mem (l := bRows) (n := 31) (by decide)))
    · exact B6415Ode.lift_le 676 bRow32 _ x hx coord (by decide) (by decide) (table bRow32 (List.getElem_mem (l := bRows) (n := 32) (by decide)))
    · exact B6415Ode.lift_le 676 bRow33 _ x hx coord (by decide) (by decide) (table bRow33 (List.getElem_mem (l := bRows) (n := 33) (by decide)))
    · exact B6415Ode.lift_le 676 bRow39 _ x hx coord (by decide) (by decide) (table bRow39 (List.getElem_mem (l := bRows) (n := 39) (by decide)))
    · exact B6415Ode.lift_le 676 bRow42 _ x hx coord (by decide) (by decide) (table bRow42 (List.getElem_mem (l := bRows) (n := 42) (by decide)))
    · exact B6415Ode.lift_le 676 bRow49 _ x hx coord (by decide) (by decide) (table bRow49 (List.getElem_mem (l := bRows) (n := 49) (by decide)))
    · exact B6415Ode.lift_le 676 bRow50 _ x hx coord (by decide) (by decide) (table bRow50 (List.getElem_mem (l := bRows) (n := 50) (by decide)))
    · exact B6415Ode.lift_le 676 bRow53 _ x hx coord (by decide) (by decide) (table bRow53 (List.getElem_mem (l := bRows) (n := 53) (by decide)))
    · exact B6415Ode.lift_le 676 bRow57 _ x hx coord (by decide) (by decide) (table bRow57 (List.getElem_mem (l := bRows) (n := 57) (by decide)))
    · exact B6415Ode.lift_le 676 bRow58 _ x hx coord (by decide) (by decide) (table bRow58 (List.getElem_mem (l := bRows) (n := 58) (by decide)))
    · exact B6415Ode.lift_le 676 bRow59 _ x hx coord (by decide) (by decide) (table bRow59 (List.getElem_mem (l := bRows) (n := 59) (by decide)))
    · exact B6415Ode.lift_le 676 bRow62 _ x hx coord (by decide) (by decide) (table bRow62 (List.getElem_mem (l := bRows) (n := 62) (by decide)))
    · exact B6415Ode.lift_le 676 bRow69 _ x hx coord (by decide) (by decide) (table bRow69 (List.getElem_mem (l := bRows) (n := 69) (by decide)))
    · exact B6415Ode.lift_le 676 bRow73 _ x hx coord (by decide) (by decide) (table bRow73 (List.getElem_mem (l := bRows) (n := 73) (by decide)))
    · exact B6415Ode.lift_le 676 bRow75 _ x hx coord (by decide) (by decide) (table bRow75 (List.getElem_mem (l := bRows) (n := 75) (by decide)))
    · exact B6415Ode.lift_le 676 bRow79 _ x hx coord (by decide) (by decide) (table bRow79 (List.getElem_mem (l := bRows) (n := 79) (by decide)))
    · change -1 * x 679 + 0 ≤ 0
      rw [show x 679 = v 3 from coord 3]
      linarith only [nonnegative 3]
    · change -1 * x 680 + 0 ≤ 0
      rw [show x 680 = v 4 from coord 4]
      linarith only [nonnegative 4]
    · change -1 * x 686 + 0 ≤ 0
      rw [show x 686 = v 10 from coord 10]
      linarith only [nonnegative 10]
    · change -1 * x 687 + 0 ≤ 0
      rw [show x 687 = v 11 from coord 11]
      linarith only [nonnegative 11]
    · change -1 * x 693 + 0 ≤ 0
      rw [show x 693 = v 17 from coord 17]
      linarith only [nonnegative 17]
    · change -1 * x 696 + 0 ≤ 0
      rw [show x 696 = v 20 from coord 20]
      linarith only [nonnegative 20]
    · change -1 * x 702 + 0 ≤ 0
      rw [show x 702 = v 26 from coord 26]
      linarith only [nonnegative 26]
    · change -1 * x 705 + 0 ≤ 0
      rw [show x 705 = v 29 from coord 29]
      linarith only [nonnegative 29]
    · change -1 * x 707 + 0 ≤ 0
      rw [show x 707 = v 31 from coord 31]
      linarith only [nonnegative 31]
    · change -1 * x 708 + 0 ≤ 0
      rw [show x 708 = v 32 from coord 32]
      linarith only [nonnegative 32]
    · change -1 * x 709 + 0 ≤ 0
      rw [show x 709 = v 33 from coord 33]
      linarith only [nonnegative 33]
    · change -1 * x 710 + 0 ≤ 0
      rw [show x 710 = v 34 from coord 34]
      linarith only [nonnegative 34]
    · change -1 * x 712 + 0 ≤ 0
      rw [show x 712 = v 36 from coord 36]
      linarith only [nonnegative 36]
    · change -1 * x 715 + 0 ≤ 0
      rw [show x 715 = v 39 from coord 39]
      linarith only [nonnegative 39]
    · change -1 * x 720 + 0 ≤ 0
      rw [show x 720 = v 44 from coord 44]
      linarith only [nonnegative 44]
    · change -1 * x 722 + 0 ≤ 0
      rw [show x 722 = v 46 from coord 46]
      linarith only [nonnegative 46]
    · exact link0
    · exact link1
    · exact link2
    · exact link3
  fin_cases o
  · apply BetaKernel6410.PM0.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_eq 676 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.PM0.Ode1.infeasible x hx hsat common
    intro i hi
    change i < 3 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow0 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow2 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow8 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM0.Ode2.infeasible x hx hsat common
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow1 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow9 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM0.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM0.Ode0.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_eq 676 B6415Ode.odeRow5 _ x hx coord (by decide) (by decide) (he _ (by simp [B6415Ode.eqRows]))
  · apply BetaKernel6410.PM0.Ode5.infeasible x hx hsat common
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow11 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow6 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))
  · apply BetaKernel6410.PM0.Ode3.infeasible x hx hsat common
    intro i hi
    change i < 1 at hi
    interval_cases i
    · exact B6415Ode.lift_le 676 B6415Ode.odeRow10 _ x hx coord (by decide) (by decide) (hu _ (by simp [B6415Ode.leRows]))

theorem native_level_one_excluded_6410 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    {f : Model u₀ u₁ seed} {z : Fld} {P : Fld[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d)
    (geom : B6407SmallGateOrdinary.Geometry f) (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {s : KerD45Syzygy d.D} (p0 : s.P0 = 0) {p Q r : Fld[X]}
    (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (F : NativeRootLevel data) (level : F.j = 1)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 45446)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 126717)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D = denDegree)
    (unpaid : ¬B6414ThirdMarkedA.Long.AffinePassFor f denDegree true) : False := by
  have e : F.modeledOrder = positiveModeOrder 0 := by
    unfold NativeRootLevel.modeledOrder; rw [level]; decide
  let B := PositiveLedger.native data G (fun i => (low.orderCap i).trans (by decide)) F 0 e
  have hm : B.mode = 0 := rfl
  have gate := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle s G.middle gate
  have sub : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOne_le_n1 d.D
  have ta : 6 * (d.D.n0 : ℤ) + 3 * ((d.D.n1 : ℤ) - J0Ledger.finiteOneCount d.D) ≤ 45446 := by
    have h := Int.ofNat_le.mpr tangent
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at h
    exact h
  have al : (J0Ledger.finiteOneCount d.D : ℤ) + 2 * J0Ledger.exceptionalCount d.D + 6 * d.D.n3 ≤ 126717 := by
    exact_mod_cast alphabet
  have tax := j0_native_tax d low geom s p0 G.middle
  let kd := mkKerD45KData s p0 m21
  let x := PositivePoint0.actual B hm kd
  have hx : x 0 = 1 := PositivePoint0.actual_zero B hm kd
  have c1 : x 1 = (j0Weight d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 1 (by decide)]; rfl
  have c10 : x 10 = (d.D.n0 : ℚ) + d.D.n1 := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 10 (by decide)]; rfl
  have c10z : x 10 = ((d.D.n0 : ℤ) : ℚ) + ((d.D.n1 : ℤ) : ℚ) := by rw [c10, Int.cast_natCast, Int.cast_natCast]
  have cn0 : x 665 = (d.D.n0 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 665 (by decide)]; rfl
  have cn3 : x 666 = (d.D.n3 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 666 (by decide)]; rfl
  have cf1 : x 667 = (J0Ledger.finiteOneCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 667 (by decide)]; rfl
  have cE : x 668 = (J0Ledger.exceptionalCount d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 668 (by decide)]; rfl
  have cn1 : x 671 = (d.D.n1 : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 671 (by decide)]; rfl
  have ctau : x 674 = (J0Ledger.taxDegree d.D : ℚ) := by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 674 (by decide)]; rfl
  have hfail := longPassA_to_native d low (J0Ledger.taxDegree d.D) (stable ▸ unpaid)
  have hsat : BetaKernel6410.Satisfies BetaKernel6410.PM0.rows x := by
    intro i hi
    have hsz10 := BetaKernel6410RowMatch.pm0_size10
    have hsz7 := BetaKernel6410RowMatch.pm0_size7
    by_cases hlt : i < 647
    · by_cases h113 : i = 113
      · subst h113
        exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 113 hi 0 (by decide) _ rfl
          (row_tan10 hx c10z (cn0.trans (Int.cast_natCast _).symm) (cf1.trans (Int.cast_natCast _).symm) ta)
      · by_cases h129 : i = 129
        · subst h129
          exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 129 hi 1 (by decide) _ rfl
            (row_al hx cn3 cf1 cE alphabet)
        · have hns : ([113, 129] : List ℕ).contains i = false := by simp [h113, h129]
          have h_old := PositivePoint0.native_old_holds B hm (nativeWindow low) p0 m21 low.orderCap
            (fun j _ => d.primitiveFibre j) ta al tax i hlt h113 h129
          exact BetaKernel6410RowMatch.holds_of_matchSlice positiveBeta0.rows BetaKernel6410.PM0.rows 0 0 647 [113, 129]
            BetaKernel6410RowMatch.match_pm0 i (Nat.zero_le i) (by omega) hi (by omega) hns
            (by rw [show 0 + (i - 0) = i by omega]; exact h_old)
    · have hge : 647 ≤ i := by omega
      have hlt_tot : i < 719 := by omega
      interval_cases i
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 647 hi 2 (by decide) _ rfl
          (row_bm_A hq hx c1 (cn0.trans (Int.cast_natCast _).symm) (cn3.trans (Int.cast_natCast _).symm)
            (cE.trans (Int.cast_natCast _).symm) (cn1.trans (Int.cast_natCast _).symm)
            (ctau.trans (Int.cast_natCast _).symm) (j0Weight_nonneg d.D) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (Int.natCast_nonneg _) ta al (deriv_int d low deriv) tax (Int.ofNat_le.mpr (finiteOne_le_n1 d.D)) hfail)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 648 hi 3 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 147 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; unfold PositiveColumnAssignment.tally; exact Int.natCast_nonneg _))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 649 hi 4 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 180 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 181 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 650 hi 5 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 198 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 199 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 2).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 651 hi 6 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 378 (by decide)]; rfl) (B.original_geometry .highPole 1 2).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 652 hi 7 (by decide) _ rfl
          (row_5m (c := 3) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 413 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 414 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 415 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 416 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 417 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .highPole 1 4).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 1 = 1 := (by decide); have hns : nodeShift 1 = 1 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 653 hi 8 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 609 (by decide)]; rfl) (B.original_geometry .highPole 2 5).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 654 hi 9 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 187 (by decide)]; rfl) (B.original_geometry .largeOrder 0 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 655 hi 10 (by decide) _ rfl
          (row_B_eq_a4m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 204 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 206 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 207 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 208 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .largeOrder 0 2).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hns : nodeShift 0 = 0 := (by decide); rw [hns] at h; linarith only [h.2]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 656 hi 11 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 368 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 657 hi 12 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 174 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 175 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 0 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 658 hi 13 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 192 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 193 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 0 2).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 659 hi 14 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 372 (by decide)]; rfl) (B.original_geometry .remainder 1 2).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 660 hi 15 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 603 (by decide)]; rfl) (B.original_geometry .remainder 2 5).2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 661 hi 16 (by decide) _ rfl
          (row_sharp_n3_mode0 B hm kd low.orderCap (fun j _ => d.primitiveFibre j))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 662 hi 17 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 162 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 163 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 0).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 663 hi 18 (by decide) _ rfl
          (row_det0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 182 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 185 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .highPole 0 1).2.2.2.2.2.2.1; have hd : nodeDetAllowance 0 = 0 := (by decide); rw [hd] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 664 hi 19 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 216 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 217 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 3).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 665 hi 20 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 234 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 235 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 4).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 666 hi 21 (by decide) _ rfl
          (row_5m (c := 6) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 234 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 235 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 236 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 237 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 238 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .highPole 0 4).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 0 = 5 := (by decide); have hns : nodeShift 0 = 0 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 667 hi 22 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 252 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 253 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 0 5).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 668 hi 23 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 341 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 342 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 1 0).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 669 hi 24 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 360 (by decide)]; rfl) (B.original_geometry .highPole 1 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 670 hi 25 (by decide) _ rfl
          (row_det0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 361 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 364 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .highPole 1 1).2.2.2.2.2.2.1; have hd : nodeDetAllowance 1 = 0 := (by decide); rw [hd] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 671 hi 26 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 395 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 396 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 1 3).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 672 hi 27 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 413 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 414 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 1 4).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 673 hi 28 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 519 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 520 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 2 0).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 674 hi 29 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 538 (by decide)]; rfl) (B.original_geometry .highPole 2 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 675 hi 30 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 573 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 574 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 2 3).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 676 hi 31 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 591 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 592 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 2 4).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 677 hi 32 (by decide) _ rfl
          (row_5m (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 591 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 592 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 593 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 594 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 595 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .highPole 2 4).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 2 = 0 := (by decide); have hns : nodeShift 2 = 1 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 678 hi 33 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 609 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 610 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .highPole 2 5).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 679 hi 34 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 168 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 169 (by decide)]; rfl) (B.original_geometry .largeOrder 0 0).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 680 hi 35 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 186 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 187 (by decide)]; rfl) (B.original_geometry .largeOrder 0 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 681 hi 36 (by decide) _ rfl
          (row_det0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 188 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 191 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .largeOrder 0 1).2.2.2.2.2.2.1; have hd : nodeDetAllowance 0 = 0 := (by decide); rw [hd] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 682 hi 37 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 222 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 223 (by decide)]; rfl) (B.original_geometry .largeOrder 0 3).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 683 hi 38 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 226 (by decide)]; rfl) (B.original_geometry .largeOrder 0 3).2.2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 684 hi 39 (by decide) _ rfl
          (row_pl0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 222 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 224 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 226 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 227 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .largeOrder 0 3).2.2.2.2.2.2.2.2 (by decide)).1; have hc : nodeContact 0 = 3 := (by decide); rw [hc] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 685 hi 40 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 240 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 241 (by decide)]; rfl) (B.original_geometry .largeOrder 0 4).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 686 hi 41 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 347 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 348 (by decide)]; rfl) (B.original_geometry .largeOrder 1 0).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 687 hi 42 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 365 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 366 (by decide)]; rfl) (B.original_geometry .largeOrder 1 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 688 hi 43 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 383 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 384 (by decide)]; rfl) (B.original_geometry .largeOrder 1 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 689 hi 44 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 401 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 402 (by decide)]; rfl) (B.original_geometry .largeOrder 1 3).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 690 hi 45 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 419 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 420 (by decide)]; rfl) (B.original_geometry .largeOrder 1 4).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 691 hi 46 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 437 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 438 (by decide)]; rfl) (B.original_geometry .largeOrder 1 5).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 692 hi 47 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 455 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 456 (by decide)]; rfl) (B.original_geometry .largeOrder 1 6).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 693 hi 48 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 525 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 526 (by decide)]; rfl) (B.original_geometry .largeOrder 2 0).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 694 hi 49 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 543 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 544 (by decide)]; rfl) (B.original_geometry .largeOrder 2 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 695 hi 50 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 561 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 562 (by decide)]; rfl) (B.original_geometry .largeOrder 2 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 696 hi 51 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 579 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 580 (by decide)]; rfl) (B.original_geometry .largeOrder 2 3).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 697 hi 52 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 597 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 598 (by decide)]; rfl) (B.original_geometry .largeOrder 2 4).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 698 hi 53 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 615 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 616 (by decide)]; rfl) (B.original_geometry .largeOrder 2 5).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 699 hi 54 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 617 (by decide)]; rfl) (B.original_geometry .largeOrder 2 5).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 700 hi 55 (by decide) _ rfl
          (row_le_int_fwd (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 633 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 634 (by decide)]; rfl) (B.original_geometry .largeOrder 2 6).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 701 hi 56 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 635 (by decide)]; rfl) (B.original_geometry .largeOrder 2 6).2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 702 hi 57 (by decide) _ rfl
          (row_det0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 176 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 179 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .remainder 0 1).2.2.2.2.2.2.1; have hd : nodeDetAllowance 0 = 0 := (by decide); rw [hd] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 703 hi 58 (by decide) _ rfl
          (row_g52_0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 248 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 251 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .remainder 0 5).2.2.2.2.2.2.2.1; dsimp only [NodeRootTotals.geometry] at h; have hc : nodeContact 0 = 3 := (by decide); rw [hc] at h; linarith only [h.2.1]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 704 hi 59 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 267 (by decide)]; rfl) (B.original_geometry .remainder 0 6).2.2.2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 705 hi 60 (by decide) _ rfl
          (row_5m (c := 6) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 264 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 265 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 266 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 267 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 268 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .remainder 0 6).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 0 = 5 := (by decide); have hns : nodeShift 0 = 0 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 706 hi 61 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 335 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 336 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 1 0).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 707 hi 62 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 354 (by decide)]; rfl) (B.original_geometry .remainder 1 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 708 hi 63 (by decide) _ rfl
          (row_det0 (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 355 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 358 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_geometry .remainder 1 1).2.2.2.2.2.2.1; have hd : nodeDetAllowance 1 = 0 := (by decide); rw [hd] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 709 hi 64 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 389 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 390 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 1 3).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 710 hi 65 (by decide) _ rfl
          (row_nonneg_int (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 532 (by decide)]; rfl) (B.original_geometry .remainder 2 1).2.2.1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 711 hi 66 (by decide) _ rfl
          (row_eq_scale (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 603 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 604 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.original_sizes .remainder 2 5).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 712 hi 67 (by decide) _ rfl
          (row_5m (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 621 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 622 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 623 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 624 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 625 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := ((B.original_geometry .remainder 2 6).2.2.2.2.2.2.2.2 (by decide)).2; have hnw : nodeWronskian 2 = 0 := (by decide); have hns : nodeShift 2 = 1 := (by decide); rw [hnw, hns] at h; linarith only [h]))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 713 hi 68 (by decide) _ rfl
          (row_eq_scale_rev (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 65 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 66 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.exterior_sizes .highPole 1).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 714 hi 69 (by decide) _ rfl
          (row_eq_scale_rev (c := 2) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 83 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 84 (by decide)]; rfl) (by dsimp only [PositivePoint0.nativeInput]; have h := (B.exterior_sizes .highPole 2).1; rw [B.order_eq, hm] at h; norm_num [positiveModeOrder] at h; exact h))
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 715 hi 70 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 53 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 54 (by decide)]; rfl) (B.exterior_geometry .largeOrder 0).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 716 hi 71 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 71 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 72 (by decide)]; rfl) (B.exterior_geometry .largeOrder 1).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 717 hi 72 (by decide) _ rfl
          (row_le_int_rev (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 89 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 90 (by decide)]; rfl) (B.exterior_geometry .largeOrder 2).1)
      · exact BetaKernel6410RowMatch.holds_of_checkExtras_at BetaKernel6410.PM0.rows BetaKernel6410RowMatch.pm0_extras BetaKernel6410RowMatch.pm0_extras_ok 718 hi 73 (by decide) _ rfl
          (row_e5m (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 41 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 43 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 44 (by decide)]; rfl) (by dsimp only [x]; rw [PositivePoint0.actual_base B hm kd 45 (by decide)]; rfl) (B.exterior_geometry .remainder 0).2.2.2.1)
  -- 64.15 native ODE
  have coord (j : Fin 49) : x (676+j.val) = pointB s kd j := PositivePoint0.actual_table B hm kd j
  have table := realizeB_at s kd (nativeWindow low)
  clear_value x
  obtain ⟨o, hu, he⟩ := B6415Ode.native s kd (nativeWindow low)
  apply closeOdePM0 _ x hx hsat coord table.1 table.2 o hu he
  · rw [cn0, show x 676 = pointB s kd 0 from coord 0, show pointB s kd 0 = (d.D.n0 : ℚ)/(B6401Params.N : ℚ) from geometryCoord0 s kd]
    norm_num [B6401Params.N] <;> ring
  · rw [cn1, show x 677 = pointB s kd 1 from coord 1, show pointB s kd 1 = (d.D.n1 : ℚ)/(B6401Params.N : ℚ) from geometryCoord1 s kd]
    norm_num [B6401Params.N] <;> ring
  · rw [cn3, show x 679 = pointB s kd 3 from coord 3, show pointB s kd 3 = (d.D.n3 : ℚ)/(B6401Params.N : ℚ) from geometryCoord3 s kd]
    norm_num [B6401Params.N] <;> ring
  · rw [hx, c1, show x 724 = pointB s kd 48 from coord 48]
    have last : pointB s kd 48=(d.D.W_F:ℚ)/1048575 := geometryCoord9 s kd
    rw [last]
    simp only [j0Weight, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
