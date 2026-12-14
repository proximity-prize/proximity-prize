import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_RemTail81_27
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000.Rem

open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI
  cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

private theorem tailRemAll_check : spv tailRemAll = 1000552681965178800 := by
  unfold tailRemAll
  rw [spv_sumSP_rem]
  change (∑ q ∈ Ico 28800 32161, spv (tailGradeSP q)) = _
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 32160) (by decide : 32160 ≤ 32161), tailpiece28]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 32040) (by decide : 32040 ≤ 32160), tailpiece27]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31920) (by decide : 31920 ≤ 32040), tailpiece26]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31800) (by decide : 31800 ≤ 31920), tailpiece25]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31680) (by decide : 31680 ≤ 31800), tailpiece24]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31560) (by decide : 31560 ≤ 31680), tailpiece23]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31440) (by decide : 31440 ≤ 31560), tailpiece22]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31320) (by decide : 31320 ≤ 31440), tailpiece21]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31200) (by decide : 31200 ≤ 31320), tailpiece20]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 31080) (by decide : 31080 ≤ 31200), tailpiece19]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30960) (by decide : 30960 ≤ 31080), tailpiece18]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30840) (by decide : 30840 ≤ 30960), tailpiece17]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30720) (by decide : 30720 ≤ 30840), tailpiece16]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30600) (by decide : 30600 ≤ 30720), tailpiece15]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30480) (by decide : 30480 ≤ 30600), tailpiece14]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30360) (by decide : 30360 ≤ 30480), tailpiece13]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30240) (by decide : 30240 ≤ 30360), tailpiece12]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30120) (by decide : 30120 ≤ 30240), tailpiece11]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 30000) (by decide : 30000 ≤ 30120), tailpiece10]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29880) (by decide : 29880 ≤ 30000), tailpiece9]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29760) (by decide : 29760 ≤ 29880), tailpiece8]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29640) (by decide : 29640 ≤ 29760), tailpiece7]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29520) (by decide : 29520 ≤ 29640), tailpiece6]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29400) (by decide : 29400 ≤ 29520), tailpiece5]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29280) (by decide : 29280 ≤ 29400), tailpiece4]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29160) (by decide : 29160 ≤ 29280), tailpiece3]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 29040) (by decide : 29040 ≤ 29160), tailpiece2]
  rw [← sum_Ico_consecutive (fun q => spv (tailGradeSP q)) (by decide : 28800 ≤ 28920) (by decide : 28920 ≤ 29040), tailpiece1]
  rw [tailpiece0]
  decide

theorem tail_sum_le24000 :
    (∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) ≤ 41689695081882450 := by
  have h24 : 24 * (↑(∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) : ℤ) ≤
      spv tailRemAll := by
    have hsplit : (∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) =
        ∑ q ∈ Ico 28800 32161, ∑ a ∈ range (37920 - q), boundAt24000 q a :=
      sum_fin_prod_suffix (by decide : 28800 ≤ 32161) debit24000 boundAt24000 (fun q => 37920 - q)
        (fun q _ _ => by omega)
        (fun x y hx => by
          unfold debit24000 boundAt24000
          rw [ite_eq_right (by unfold plateau24000; dsimp; omega), dite_eq_left ⟨x.isLt, y.isLt⟩])
        (fun q _ hq2 a ha1 ha2 => by
          unfold boundAt24000; rw [dite_eq_left ⟨hq2, ha2⟩]
          exact bound_eq_zero_of_ge (⟨q, hq2⟩, ⟨a, ha2⟩) (by dsimp; omega))
    rw [hsplit]
    unfold tailRemAll
    rw [spv_sumSP_rem, show 28800 + 3361 = 32161 by decide, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_Ico.mp hq
    have hgc : gradeCap24000 q = capF q := by
      rw [capF_eq]; unfold gradeCap24000 cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega
    have hcap_bds : 8197 ≤ cap24000 q ∧ cap24000 q ≤ 11692 := by
      unfold cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega
    set a1 := a1Tail24000 q; set a2 := a2Tail24000 q
    have ha2_bds : 1 ≤ a2 ∧ a2 ≤ 1722 ∧ a2 ≤ 37920 - q := by
      dsimp [a2]; unfold a2Tail24000; rw [capF_eq]; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega
    have ha1_bds : 1 ≤ a1 ∧ a1 ≤ a2 := by
      dsimp [a1]; unfold a1Tail24000; exact ⟨le_rfl, ha2_bds.1⟩
    unfold tailGradeSP
    dsimp only
    simp only [Nat.sub_eq]
    rw [spv_add, spv_sub, spv_scale,
      show activeRunNat24000 (capF q) (cappedSP (capF q) 13920) 0 a2 =
          activeRunNat24000 (gradeCap24000 q) (cappedSP (gradeCap24000 q) 13920) 0 a2 by rw [hgc],
      show targetRunNat24000 q (capF q) a2 (37920 - q - a2) =
          targetRunNat24000 q (gradeCap24000 q) a2 (37920 - q - a2) by rw [hgc],
      spv_activeRunNat24000, spv_targetRunNat24000,
      ← activeRun24000_eq q 0 a2 (Or.inl (by omega)),
      ← targetRun24000_eq q a2 (37920 - q - a2) (by omega) (by omega)]
    rw [show ((24 : ℕ) : ℤ) = 24 from rfl, ← mul_sub, ← mul_add, Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 24)
    -- Rewrite spv (sumKl1SP q a1 a2) as sum over Ico a1 a2!
    have hkl : spv (sumKl1SP q a1 a2) = ∑ a ∈ Ico a1 a2,
        (cumulative ((q : ℤ) - 24000 + 4 * a) 13920
         - cumulative ((q : ℤ) - 28321 + 4 * a) 957
         + cumulative ((q : ℤ) - 28321 + 4 * a) (956 - a)
         - cumulative ((q : ℤ) - 24000 + 4 * a) (37919 - q - a)
         + cumulative ((q : ℤ) - 24000 + 3 * a) (37919 - q - 4 * a)
         - cumulative ((q : ℤ) - 24000 + 3 * a) (13919 - a)) := by
      unfold sumKl1SP
      dsimp only
      rw [spv_sub, spv_add, spv_sub, spv_add, spv_sub,
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide)]
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [zero_mul, add_zero, show ∀ x y : ℤ, x + -1 * y = x - y from fun _ _ => by ring,
        show ∀ x y : ℤ, x + -4 * y = x - 4 * y from fun _ _ => by ring]
    rw [hkl]
    -- Split LHS `range (37920 - q)` into `[0, a1) + [a1, a2) + [a2, 37920 - q)`
    -- and RHS `range a2` into `[0, a1) + [a1, a2)`!
    have hact_split : ∑ a ∈ range a2, activeFee24000 q (0 + a) =
        (∑ a ∈ Ico 0 a1, activeFee24000 q a) + (∑ a ∈ Ico a1 a2, activeFee24000 q a) := by
      simp only [Nat.zero_add]; rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    rw [hact_split, add_sub_assoc, ← sum_sub_distrib,
      range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a2) ha2_bds.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine sum_le_sum fun a ha => ?_
      have ha2 := (mem_Ico.mp ha).2
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_active (⟨q, hq2⟩, ⟨a, by omega⟩)
    · refine sum_le_sum fun a ha => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp ha
      have h4a : 4 * a < 24000 + cap24000 q - q := by
        dsimp [a2] at h2; unfold a2Tail24000 at h2; rw [capF_eq] at h2
        simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at h2; omega
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_active_sub_kl1 hq1 (by omega) (by omega) h4a
    · rw [sum_Ico_eq_sum_range]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_target (⟨q, hq2⟩, ⟨a2 + a, by omega⟩)
  rw [tailRemAll_check] at h24
  omega

end Koala6978.Jet4.Row4Bank24000.Rem
