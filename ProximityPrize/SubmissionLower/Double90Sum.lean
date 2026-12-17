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

theorem ac_strip (q : ℕ) (hq : 12000 ≤ q) (hq' : q < 13920) :
    10000 ≤ acHead24000 q ∧ acHead24000 q ≤ 12100 ∧
    24000 ≤ q + acHead24000 q ∧ q + acHead24000 q ≤ 24100 := by
  have neg (t : ℕ) (h : t ≤ 12000) : Nat.blt q t = false :=
    Bool.eq_false_iff.mpr fun e => (not_lt_of_ge (h.trans hq)) (Nat.blt_eq.mp e)
  unfold acHead24000
  simp only [neg 4321 (by decide), neg 4980 (by decide), neg 5600 (by decide),
    neg 11500 (by decide), Bool.cond_false, kMinN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, (show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ => rfl)]
  omega

def widthA (q:ℕ) : ℕ := Nat.div (Nat.sub q 12700) 7
def widthB (q:ℕ) : ℕ := Nat.div (Nat.sub q 11760) 5
def widthC (q:ℕ) : ℕ := Nat.div (Nat.mul 2 (Nat.sub q 10850)) 9

theorem stripwidths (q:ℕ) (hq:12000 ≤ q) (hq':q<13920) :
    widthA q ≤ widthB q ∧ widthB q ≤ widthC q ∧
    acHead24000 q + widthC q ≤ 12300 ∧ q + acHead24000 q + widthC q ≤ 24800 := by
  have neg (t : ℕ) (h : t ≤ 12000) : Nat.blt q t = false :=
    Bool.eq_false_iff.mpr fun e => (not_lt_of_ge (h.trans hq)) (Nat.blt_eq.mp e)
  unfold acHead24000 widthA widthB widthC
  simp only [neg 4321 (by decide), neg 4980 (by decide), neg 5600 (by decide),
    neg 11500 (by decide), Bool.cond_false, kMinN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, (show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ => rfl)]
  omega

def pieceSP (q a k n c : ℕ) : SP :=
  spAdd (spScale (Nat.mul 24 n) (0,c))
    (spAdd (spSub (spSub (targetWindowNatZ24000 20000 13919 a n)
        (targetWindowNatZ24000 20000 (Nat.sub 13919 (Nat.mul 2 k)) a n))
      (spSub (targetWindowNatZ24000 20000 (Nat.sub 13919 (Nat.mul 2 k)) a n)
        (targetWindowNatZ24000 20000 (Nat.sub 13919 (Nat.mul 4 k)) a n)))
      (spSub (spSub (targetWindowNatZ24000 20000 37919 (Nat.add q a) n)
        (targetWindowNatZ24000 20000 (Nat.sub 37919 (Nat.mul 4 k)) (Nat.add q a) n))
       (spSub (targetWindowNatZ24000 20000 (Nat.sub 37919 (Nat.mul 3 k)) (Nat.add q a) n)
        (targetWindowNatZ24000 20000 (Nat.sub 37919 (Nat.mul 7 k)) (Nat.add q a) n))))

theorem pieceSP_eq (q a k n c : ℕ) (hk:k ≤ 1100) (low:24000≤q+a)
    (hc:denominator (13920-4*k) + denominator (13920-3*k) - denominator 13920 - denominator (13920-7*k) = -(c:ℤ)) :
    spv (pieceSP q a k n c) = 24 * ∑ i ∈ range n, stripGain q (a + (i : ℤ)) k := by
  have step (u : ℤ) (hi : u ≤ 20000) :
      targetWindow24000 20000 u n = 24 * ∑ i ∈ range n, denominator (u - (i : ℤ)) := by
    unfold targetWindow24000
    rw [← prefix_range24000]
    congr 1
    refine sum_congr rfl fun i hi' => ?_
    exact cshort _ _ (by decide) (by omega)
  unfold pieceSP
  simp only [spv_add, spv_scale, spv_sub, spv_targetWindowNatZ24000, Nat.add_eq, Nat.sub_eq, Nat.mul_eq,
    Nat.cast_add, Nat.cast_sub (by omega: 2*k ≤ 13919), Nat.cast_sub (by omega: 4*k ≤ 13919),
    Nat.cast_sub (by omega: 4*k ≤ 37919),Nat.cast_sub (by omega: 3*k ≤ 37919),
    Nat.cast_sub (by omega: 7*k ≤ 37919),Nat.cast_mul,Nat.cast_ofNat]
  rw [step (13919-a) (by omega), step (13919-2*k-a) (by omega), step (13919-4*k-a) (by omega),
    step (37919-((q:ℤ)+a)) (by omega),step (37919-4*k-((q:ℤ)+a)) (by omega),
    step (37919-3*k-((q:ℤ)+a)) (by omega),step (37919-7*k-((q:ℤ)+a)) (by omega)]
  simp only [stripGain, hc, sub_add_eq_sub_sub, sum_add_distrib, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, spv]
  push_cast
  ring

def stripSP (q : ℕ) : SP :=
  let a := acHead24000 q
  spAdd (pieceSP q a 1100 (widthA q) 24377870000)
    (spAdd (pieceSP q (Nat.add a (widthA q)) 750 (Nat.sub (widthB q) (widthA q)) 12710812500)
      (pieceSP q (Nat.add a (widthB q)) 400 (Nat.sub (widthC q) (widthB q)) 4007520000))

set_option maxHeartbeats 15000000 in
theorem stripSP_total : (∑ q ∈ Ico 12000 13920, spv (stripSP q)) = 4286102691844152 := by
  rw [← show 12000 + 1920 = 13920 from rfl, ← spv_sumSP_rem]
  decide +kernel
end Koala6978.Jet4.Row4Bank24000.Double90
