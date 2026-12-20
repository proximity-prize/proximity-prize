import ProximityPrize.SubmissionLower.GradKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

theorem ac_strip (q : ℕ) (hq : 11500 ≤ q) (hq' : q < 13920) :
    10000 ≤ acHead24000 q ∧ acHead24000 q ≤ 12510 ∧
    24000 ≤ q + acHead24000 q ∧ q + acHead24000 q ≤ 24100 := by
  have neg (t : ℕ) (h : t ≤ 11500) : Nat.blt q t = false :=
    Bool.eq_false_iff.mpr fun e => (not_lt_of_ge (h.trans hq)) (Nat.blt_eq.mp e)
  unfold acHead24000
  simp only [neg 4321 (by decide), neg 4980 (by decide), neg 5600 (by decide),
    neg 11500 (by decide), Bool.cond_false, kMinN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, (show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ => rfl)]
  omega

def stripWidth (q : ℕ) : ℕ :=
  if q < 12000 then 20 else if q < 12500 then 36 else if q < 13000 then 62 else
  if q < 13500 then 98 else 139

theorem stripWidth_le (q : ℕ) : stripWidth q ≤ 139 := by
  unfold stripWidth
  split_ifs <;> decide

def stripSP (q : ℕ) : SP :=
  let a := acHead24000 q
  spAdd (spScale (Nat.mul 24 (stripWidth q)) (49497303311,74979535961))
    (spAdd (spSub (targetWindowNatZ24000 20000 13919 a (stripWidth q))
        (targetWindowNatZ24000 20000 12719 a (stripWidth q)))
      (spSub (targetWindowNatZ24000 20000 37919 (Nat.add q a) (stripWidth q))
        (targetWindowNatZ24000 20000 36119 (Nat.add q a) (stripWidth q))))

theorem stripSP_eq (q : ℕ) (hq : 11500 ≤ q) (hq' : q < 13920) :
    spv (stripSP q) = 24 * ∑ i ∈ range (stripWidth q), stripGain q (acHead24000 q + (i : ℤ)) := by
  obtain ⟨hl,hu,ht,ht'⟩ := ac_strip q hq hq'
  have hw := stripWidth_le q
  have step (u : ℤ) (lo : (stripWidth q) ≤ u) (hi : u ≤ 20000) :
      targetWindow24000 20000 u (stripWidth q) = 24 * ∑ i ∈ range (stripWidth q), denominator (u - (i : ℤ)) := by
    unfold targetWindow24000
    rw [← prefix_range24000]
    congr 1
    refine sum_congr rfl fun i hi' => ?_
    have := mem_range.mp hi'
    exact cshort _ _ (by decide) (by omega) (by omega)
  unfold stripSP
  dsimp only
  rw [spv_add, spv_scale, spv_add, spv_sub, spv_sub]
  simp only [spv_targetWindowNatZ24000, Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat]
  rw [step (13919-acHead24000 q) (by omega) (by omega),
    step (12719-acHead24000 q) (by omega) (by omega),
    step (37919-((q:ℤ)+acHead24000 q)) (by omega) (by omega),
    step (36119-((q:ℤ)+acHead24000 q)) (by omega) (by omega)]
  have l : denominator 12120 = 49497303311 := by decide
  have r : denominator 13920 = 74979535961 := by decide
  simp only [stripGain, l, r, sub_add_eq_sub_sub, sum_add_distrib, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, spv]
  push_cast
  ring

theorem stripSP_total : (∑ q ∈ Ico 11500 13920, spv (stripSP q)) = 820728010905600 := by
  rw [← show 11500 + 2420 = 13920 from rfl, ← spv_sumSP_rem]
  decide +kernel
end Koala6978.Jet4.Row4Bank24000.Rem
