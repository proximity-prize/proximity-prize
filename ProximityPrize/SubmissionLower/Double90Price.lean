import ProximityPrize.SubmissionLower.Link09Rank24Plateau
import ProximityPrize.SubmissionLower.GradHead
import ProximityPrize.SubmissionLower.GradTail
import ProximityPrize.SubmissionLower.Double90Sum

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000.Double90
open Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Contact83Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
private def stripMask (q : ℕ) : ℤ := if q < 12000 then 0 else spv (stripSP q)
private theorem strip_total : (∑ q ∈ Ico 0 13920, stripMask q) = 4286102691844152 := by
  rw [← sum_Ico_consecutive _ (by decide : 0 ≤ (12000 : ℕ)) (by decide : 12000 ≤ (13920 : ℕ))]
  have e : ∑ q ∈ Ico 0 12000, stripMask q = 0 := sum_eq_zero fun q hq => by
    unfold stripMask
    rw [ite_eq_left (mem_Ico.mp hq).2]
  rw [e, zero_add, ← stripSP_total]
  exact sum_congr rfl fun q hq => ite_eq_right (not_lt_of_ge (mem_Ico.mp hq).1)
private theorem strip_price (q : ℕ) (hq : q < 13920) :
    24 * (∑ i ∈ range (37920 - q - acHead24000 q), (reducedAt q (acHead24000 q + i) : ℤ)) + stripMask q ≤
      24 * ∑ i ∈ range (37920 - q - acHead24000 q), targetFee24000 q (acHead24000 q + i) := by
  set a := acHead24000 q with ha
  have gen (i : ℕ) (hi : i < 37920 - q - a) : (reducedAt q (a+i) : ℤ) ≤ targetFee24000 q (a+i) := by
    refine (Int.ofNat_le.mpr (less _ _ hq)).trans ?_
    unfold boundAt24000
    rw [dite_eq_left (by omega)]
    exact bound_le_target (⟨q, by omega⟩, ⟨a + i, by omega⟩)
  unfold stripMask
  by_cases h : q < 12000
  · rw [ite_eq_left h, add_zero]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => gen i (mem_range.mp hi)) (by decide)
  rw [ite_eq_right h]
  obtain ⟨hl,hu,ht,ht'⟩ := ac_strip q (by omega) hq
  obtain ⟨hab,hbc,hend,hend'⟩:=stripwidths q (by omega) hq
  have hc:widthC q ≤ 37920-q-a:=by omega
  have spl (f : ℕ → ℤ) : ∑ i ∈ range (37920-q-a), f i =
      (∑ i ∈ range (widthA q), f i) +
      (∑ i ∈ range (widthB q-widthA q), f (widthA q+i)) +
      (∑ i ∈ range (widthC q-widthB q), f (widthB q+i)) +
      (∑ i ∈ Ico (widthC q) (37920-q-a), f i) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (by omega:0≤widthC q) hc,
      ← sum_Ico_consecutive _ (by omega:0≤widthB q) hbc,
      ← sum_Ico_consecutive _ (by omega:0≤widthA q) hab, ←range_eq_Ico]
    rw [sum_Ico_eq_sum_range (m:=widthA q),sum_Ico_eq_sum_range (m:=widthB q)]
  have paid (b n k c : ℕ) (hk:k≤1100) (hn:b+n≤widthC q)
      (hs:denominator (13920-4*k) + denominator (13920-3*k) - denominator 13920 - denominator (13920-7*k) = -(c:ℤ)):
      24*(∑ i∈range n,(reducedAt q (a+(b+i)):ℤ))+spv (pieceSP q (a+b) k n c) ≤
      24*∑ i∈range n,targetFee24000 q (a+(b+i)):=by
    rw [pieceSP_eq _ _ _ _ _ hk (by omega) hs,←mul_add,←sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by decide:(0:ℤ)≤24)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [←Nat.add_assoc,←Nat.cast_add]
    exact strip_block q _ k hk (by omega) hq (by omega) (by omega) (by omega) (by omega)
  have f1:=paid 0 (widthA q) 1100 24377870000 (by decide) (by omega) (by decide)
  simp only [zero_add,add_zero] at f1
  have f2:=paid (widthA q) (widthB q-widthA q) 750 12710812500 (by decide) (by omega) (by decide)
  have f3:=paid (widthB q) (widthC q-widthB q) 400 4007520000 (by decide) (by omega) (by decide)
  have f4:=sum_le_sum (s:=Ico (widthC q) (37920-q-a)) fun i hi => gen i (mem_Ico.mp hi).2
  rw [spl,spl]
  unfold stripSP
  dsimp only
  simp only [spv_add,Nat.add_eq,Nat.sub_eq]
  rw [←ha]
  have helper {a b c d x y z u v w t:ℤ} (ha : 24*a+x ≤ 24*u) (hb : 24*b+y ≤ 24*v)
      (hc : 24*c+z ≤ 24*w) (hd : d≤t) :
      24*(a+b+c+d)+(x+(y+z)) ≤ 24*(u+v+w+t) := by omega
  exact helper f1 f2 f3 f4

theorem head_sum_le24000 :
    (∑ i : BlockIndex24000, if i.1.val < 13920 then reduced i else 0) ≤ 8017142005197028168 := by
  have h24 : 24 * (↑(∑ i : BlockIndex24000, if i.1.val < 13920 then reduced i else 0) : ℤ) + 4286102691844152 ≤
      spv headRemAll := by
    have hsplit : (∑ i : BlockIndex24000, if i.1.val < 13920 then reduced i else 0) =
        ∑ q ∈ Ico 0 13920, ∑ a ∈ range (37920 - q), reducedAt q a :=
      sum_fin_prod_prefix (by decide : 13920 ≤ 32161) reduced reducedAt (fun q => 37920 - q)
        (fun q _ => by omega)
        (fun x y hx => by
          unfold reducedAt
          rw [dite_eq_left ⟨x.isLt, y.isLt⟩])
        (fun q hq a ha1 ha2 => by
          refine Nat.eq_zero_of_le_zero ((less q a (by omega)).trans ?_)
          unfold boundAt24000; rw [dite_eq_left ⟨by omega, ha2⟩]
          exact le_of_eq (bound_eq_zero_of_ge (⟨q, by omega⟩, ⟨a, ha2⟩) (by dsimp; omega)))
    rw [hsplit]
    unfold headRemAll
    rw [spv_sumSP_rem, Nat.zero_add, Nat.cast_sum, mul_sum]
    rw [← strip_total, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hq4 : q < 13920 := (mem_Ico.mp hq).2
    have hgc : gradeCap24000 q = q := by unfold gradeCap24000 cap24000; simp only [show q < 28800 by omega, ite_true]; omega
    obtain ⟨hac1, hac2⟩ := acHead24000_bounds q
    set ac := acHead24000 q
    unfold headGradeSP
    dsimp only
    simp only [Nat.sub_eq]
    have hact_eq : spv (cond (Nat.beq ac 0) (0, 0) (activeRunNat24000 q (cappedSP q 13920) 0 ac)) =
        spv (activeRunNat24000 (gradeCap24000 q) (cappedSP (gradeCap24000 q) 13920) 0 ac) := by
      by_cases hac0 : ac = 0
      · rw [hac0]
        have hb : Nat.beq 0 0 = true := rfl
        rw [hb, Bool.cond_true, spv_activeRunNat24000, ← activeRun24000_eq q 0 0 (Or.inl (by decide))]
        simp [spv]
      · have hb : Nat.beq ac 0 = false := Bool.eq_false_iff.mpr fun e => hac0 (Nat.eq_of_beq_eq_true e)
        rw [hb, Bool.cond_false, hgc]
    rw [spv_add, hact_eq,
      show targetRunNat24000 q q ac (37920 - q - ac) =
          targetRunNat24000 q (gradeCap24000 q) ac (37920 - q - ac) by rw [hgc],
      spv_activeRunNat24000, spv_targetRunNat24000,
      ← activeRun24000_eq q 0 ac (Or.inl (by omega)),
      ← targetRun24000_eq q ac (37920 - q - ac) (by omega) (by omega)]
    rw [Nat.cast_sum, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le ac) hac2, mul_add, add_assoc]
    refine add_le_add ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 24)
      rw [← range_eq_Ico]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      refine (Int.ofNat_le.mpr (less _ _ hq4)).trans ?_
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      simpa only [Nat.zero_add] using bound_le_active (⟨q, by omega⟩, ⟨a, by omega⟩)
    · rw [sum_Ico_eq_sum_range]
      exact strip_price q hq4
  rw [headRemAll_check] at h24
  omega
end Koala6978.Jet4.Row4Bank24000.Double90
end

