import ProximityPrize.SubmissionLower.Double90Grad

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Row4Bank24000.Double90
open Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

theorem ac_strip (q : ℕ) (hq : 12500 ≤ q) (hq' : q < 13920) :
    10000 ≤ acHead24000 q ∧ acHead24000 q ≤ 11600 ∧
    24000 ≤ q + acHead24000 q ∧ q + acHead24000 q ≤ 24100 := by
  have neg (t : ℕ) (h : t ≤ 12500) : Nat.blt q t = false :=
    Bool.eq_false_iff.mpr fun e => (not_lt_of_ge (h.trans hq)) (Nat.blt_eq.mp e)
  unfold acHead24000
  simp only [neg 4321 (by decide), neg 4980 (by decide), neg 5600 (by decide),
    neg 11500 (by decide), Bool.cond_false, kMinN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, (show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ => rfl)]
  omega

def stripSP (q : ℕ) : SP :=
  let a := acHead24000 q
  spAdd (spScale 10320 (0,8512920000))
    (spAdd (spSub (spSub (targetWindowNatZ24000 20000 13919 a 430)
        (targetWindowNatZ24000 20000 12719 a 430))
      (spSub (targetWindowNatZ24000 20000 12719 a 430)
        (targetWindowNatZ24000 20000 11519 a 430)))
      (spSub (spSub (targetWindowNatZ24000 20000 37919 (Nat.add q a) 430)
        (targetWindowNatZ24000 20000 35519 (Nat.add q a) 430))
       (spSub (targetWindowNatZ24000 20000 36119 (Nat.add q a) 430)
        (targetWindowNatZ24000 20000 33719 (Nat.add q a) 430))))

theorem stripSP_eq (q : ℕ) (hq : 12500 ≤ q) (hq' : q < 13920) :
    spv (stripSP q) = 24 * ∑ i ∈ range 430, stripGain q (acHead24000 q + (i : ℤ)) := by
  obtain ⟨hl,hu,ht,ht'⟩ := ac_strip q hq hq'
  have step (u : ℤ) (hi : u ≤ 20000) :
      targetWindow24000 20000 u 430 = 24 * ∑ i ∈ range 430, denominator (u - (i : ℤ)) := by
    unfold targetWindow24000
    rw [← prefix_range24000]
    congr 1
    refine sum_congr rfl fun i hi' => ?_
    exact cshort _ _ (by decide) (by omega)
  unfold stripSP
  dsimp only
  simp only [spv_add, spv_scale, spv_sub, spv_targetWindowNatZ24000, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat]
  rw [step (13919-acHead24000 q) (by omega), step (12719-acHead24000 q) (by omega),
    step (11519-acHead24000 q) (by omega),
    step (37919-((q:ℤ)+acHead24000 q)) (by omega),
    step (35519-((q:ℤ)+acHead24000 q)) (by omega),
    step (36119-((q:ℤ)+acHead24000 q)) (by omega),
    step (33719-((q:ℤ)+acHead24000 q)) (by omega)]
  have l : denominator 11520 + denominator 12120 - denominator 13920 - denominator 9720 = -8512920000 := by decide
  simp only [stripGain, l, sub_add_eq_sub_sub, sum_add_distrib, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, spv]
  push_cast
  ring

set_option maxHeartbeats 15000000 in
theorem stripSP_total : (∑ q ∈ Ico 12500 13920, spv (stripSP q)) = 2996500617112320 := by
  rw [← show 12500 + 1420 = 13920 from rfl, ← spv_sumSP_rem]
  decide +kernel
end Koala6978.Jet4.Row4Bank24000.Double90

