import ProximityPrize.SubmissionLower.GradPrep

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open Contact83Wide50EulerPrimary (oldCountI targetCountI oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

private theorem dne (x : ℤ) (hx : x < 0) : denominator x = 0 := by
  rw [denominator, ite_eq_left hx]
private theorem cne (d u : ℤ) (h : u < 0) : cumulative d u = 0 := by
  unfold cumulative
  rw [ite_eq_left (by simp [h])]
private theorem cmain (d u : ℤ) (hd : 1 ≤ d) (hu : 0 ≤ u) (hh : u ≤ 2*d) :
    cumulative d u = denominator u - denominator (u-d-1) - denominator (u-d-2) -
      denominator (u-d-3) := by
  unfold cumulative
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), min_eq_left (by omega : u ≤ 3*d)]
  dsimp only
  rw [dne (u - 2*d-3) (by omega), dne (u - 2*d-4) (by omega), dne (u - 2*d-5) (by omega),
    dne (u - 3*d-6) (by omega)]
  ring
theorem cshort (d u : ℤ) (hd : 1 ≤ d) (hu : 0 ≤ u) (hh : u ≤ d) :
    cumulative d u = denominator u := by
  rw [cmain d u hd hu (by omega), dne (u-d-1) (by omega), dne (u-d-2) (by omega),
    dne (u-d-3) (by omega)]
  ring

private def strip (q a n : ℤ) : Flag :=
  ⟨q-3*n,13920-a-2*n,13920-3*n,4320-n,37920-q-a-3*n⟩

private theorem strip_kernel (q a n : ℤ)
    (hq : 11500 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12690)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24280)
    (hn : 0 ≤ n) (hn' : n ≤ 600) :
    kernelLower (strip q a n) =
      cumulative (q-3*n) (13920-3*n) - denominator 957 -
      denominator (13919-a-2*n) - cumulative (q-3*n) (37919-q-a-3*n) := by
  have hc : (decide (q - 3*n < 0) || decide (13920-3*n < 0) || decide (4320-n < 0)) = false := by
    simp [show ¬ q - 3*n < 0 by omega, show ¬ 13920-3*n < 0 by omega,show ¬ 4320-n < 0 by omega]
  have hrem : min (q-3*n) ((37920-q-a-3*n-1-(13920-a-2*n)+(q-3*n))/4)+1 = 6000-n := by omega
  unfold kernelLower oldCount targetCount strip
  dsimp only
  rw [hc, ite_eq_right Bool.false_ne_true, ite_eq_right (by omega : ¬ 37920-q-a-3*n-1-(13920-a-2*n)+(q-3*n) < 0), hrem]
  rw [show 13920-a-2*n-1 = 13919-a-2*n by ring, show 37920-q-a-3*n-1 = 37919-q-a-3*n by ring]
  rw [min_eq_right (by omega : 13919-a-2*n ≤ 13920-3*n)]
  unfold cappedCount
  simp only [ite_eq_right (by omega : ¬4320-n<0)]
  rw [show 13920-3*n-3*(4320-n+1) = 957 by ring]
  rw [cshort (q-3*n-(4320-n)-1) 957 (by omega) (by omega) (by omega)]
  rw [cne (q-3*n-(4320-n)-1) (13919-a-2*n-3*(4320-n+1)) (by omega)]
  rw [cne (q-3*n-(6000-n)) (37919-q-a-3*n-3*(6000-n)) (by omega)]
  rw [cshort (q-3*n) (13919-a-2*n) (by omega) (by omega) (by omega)]
  rw [cshort (q-3*n-(6000-n)) (13919-a-2*n) (by omega) (by omega) (by omega)]
  ring

def stripGain (q a : ℤ) : ℤ :=
  denominator 12120 - denominator 13920 +
    (denominator (13919-a) - denominator (12719-a)) +
    (denominator (37919-q-a) - denominator (36119-q-a))

theorem strip_gain (q a : ℤ)
    (hq : 11500 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12690)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24280) :
    kernelLower (strip q a 600) - kernelLower (strip q a 0) = stripGain q a := by
  rw [strip_kernel q a 600 hq hq' ha ha' hmid hmid' (by decide) (by decide),
      strip_kernel q a 0 hq hq' ha ha' hmid hmid' (by decide) (by decide)]
  rw [cmain (q-3*600) (13920-3*600) (by omega) (by omega) (by omega),
      cmain (q-3*600) (37919-q-a-3*600) (by omega) (by omega) (by omega),
      cmain (q-3*0) (13920-3*0) (by omega) (by omega) (by omega),
      cmain (q-3*0) (37919-q-a-3*0) (by omega) (by omega) (by omega)]
  unfold stripGain
  ring_nf

theorem strip_block (q a : ℕ)
    (hq : 11500 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12690)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24280) :
    (boundAt24000 q a : ℤ) + stripGain q a ≤ targetFee24000 q a := by
  unfold boundAt24000; rw [dite_eq_left (by omega)]
  let i : BlockIndex24000 := (⟨q, by omega⟩, ⟨a, by omega⟩)
  change (bound24000 (cap24000 q) i (power24000 i) : ℤ) + _ ≤ _
  have hF_eq : initialFlag24000 (cap24000 q) i = rowFlag24000 q a := initialFlag24000_eq i
  have hord : ¬ (initialFlag24000 (cap24000 q) i).order ≤ 0 := by rw [hF_eq]; unfold rowFlag24000; dsimp only; omega
  unfold bound24000
  dsimp only
  rw [ite_eq_right hord]
  have hmin_le : (min (oldCount (activeFlag24000 (cap24000 q) i))
      (oldCount (initialFlag24000 (cap24000 q) i) -
        max 0 (max (kernelLower (initialFlag24000 (cap24000 q) i))
          (kernelLower (residualFlag (initialFlag24000 (cap24000 q) i) (power24000 i)))))).toNat ≤
      oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
    rw [hF_eq]
    have hact_nn : 0 ≤ oldCount (activeFlag24000 (cap24000 q) i) := by
      change 0 ≤ oldCount (activeFlag24000 (cap24000 i.1.val) i)
      rw [activeFlag24000_eq, oldCount_eq]; exact (Int.natCast_nonneg _).trans (bound_le_active i)
    have h1 : kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) ≤
        max 0 (max (kernelLower (rowFlag24000 q a)) (kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : min (oldCount (activeFlag24000 (cap24000 q) i))
        (oldCount (rowFlag24000 q a) -
          max 0 (max (kernelLower (rowFlag24000 q a)) (kernelLower (residualFlag (rowFlag24000 q a) (power24000 i))))) ≤
        oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
      exact (min_le_right _ _).trans (by omega)
    have hnonneg_rhs : 0 ≤ oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
      have hcols := K1_13_2_2_3.proof K1_13_2_2_2.proof
      have hrows := K1_13_2_2_4.proof K1_13_2_2_2.proof
      obtain ⟨f, hf⟩ := K1_13_2_2_5.proof (rowFlag24000 q a) (power24000 i)
      have hle_ker := LinearMap.finrank_le_finrank_of_injective (f := f) hf
      have hk1 := K1_13_2_2.lower_le_kernel (residualFlag (rowFlag24000 q a) (power24000 i))
        (hcols _) (hrows _)
      have hker_le := Submodule.finrank_le (LinearMap.ker (K1_13_2_2.flagContact (rowFlag24000 q a)))
      rw [K1_13_2_2.finrank_oldSpace] at hker_le
      have hFcol := hcols (rowFlag24000 q a)
      omega
    omega

  have horig : rowFlag24000 q a = strip q a 0 := by
    unfold rowFlag24000 strip cap24000
    simp [show q < 28800 by omega, min_eq_left (by omega : (q : ℤ) ≤ 13920)]
  have hres : residualFlag (rowFlag24000 q a) (power24000 i) = strip q a 600 := by
    have hp : power24000 i = (fun j => if j.val = 10 then 600 else 0) := by
      unfold power24000; dsimp [i]; rw [ite_eq_left hq']
    rw [horig,hp]
    unfold strip residualFlag K1_13_2.factorFlag
    simp [Fin.sum_univ_succ]
    <;> ring
  have hold : kernelLower (rowFlag24000 q a) =
      oldCount (rowFlag24000 q a) - targetFee24000 q a := by
    unfold kernelLower targetFee24000
    rw [← targetCount_eq]
    rw [horig]
    unfold strip
    simp
  rw [hres] at hmin_le
  have hgain := strip_gain q a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← horig,hold] at hgain
  omega

end Koala6978.Jet4.Row4Bank24000.Rem
