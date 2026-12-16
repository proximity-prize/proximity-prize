import ProximityPrize.SubmissionLower.GradPrep
import ProximityPrize.SubmissionLower.Double90Rank

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Row4Bank24000.Double90
open Koala6978.Jet4.Row4Bank24000.Rem
open K1_13 (Geom)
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
theorem cshort (d u : ℤ) (hd : 1 ≤ d) (hh : u ≤ d) :
    cumulative d u = denominator u := by
  by_cases hu : 0 ≤ u
  · rw [cmain d u hd hu (by omega), dne (u-d-1) (by omega), dne (u-d-2) (by omega),
    dne (u-d-3) (by omega)]
    ring
  rw [cne d u (by omega),dne u (by omega)]

def tag (q a : ℤ) : Flag := ⟨q,13920-a,13920,4320,37920-q-a⟩
private theorem kernel (q a : ℤ) (r s:ℕ)
    (hq : 11600 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12900)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24960)
    (hr : 4 * (r:ℤ) ≤ 3 * (q - 10088)) (hs : 8 * (s:ℤ) ≤ 3 * (q - 10088)) :
    K (rem (tag q a) r s) =
      let w : ℤ := 2*r+3*s
      denominator (13920-w) - denominator (13920-q-1) - denominator (13920-q-2) -
      denominator (13920-q-3) - denominator (957-2*r) - denominator (13919-a-r-2*s) -
      (denominator (37919-q-a-w) - denominator (37919-q-a-q-1) -
      denominator (37919-q-a-q-2) - denominator (37919-q-a-q-3)) := by
  let d : ℤ := q-2*r-3*s
  let u : ℤ := 13920-2*r-3*s
  let l : ℤ := 13920-a-r-2*s
  let v : ℤ := 37920-q-a-2*r-3*s
  let c : ℤ := 4320-s
  let z : ℤ := 6000-3*(r:ℤ)/4-s
  have hrem : min d ((v-1-l+d)/4)+1 = z := by omega
  change oldCount ⟨d,l,u,c,v⟩ - targetCount ⟨d,l,u,c,v⟩ = _
  unfold oldCount targetCount
  dsimp only
  rw [ite_eq_right (by omega : ¬ v-1-l+d < 0), hrem, min_eq_right (by omega : l-1 ≤ u)]
  unfold cappedCount
  simp only [ite_eq_right (by omega : ¬c<0)]
  rw [cshort (d-c-1) (u-3*(c+1)) (by omega) (by omega)]
  rw [cne (d-c-1) (l-1-3*(c+1)) (by omega)]
  rw [cne (d-z) (v-1-3*z) (by omega)]
  rw [cshort d (l-1) (by omega) (by omega), cshort (d-z) (l-1) (by omega) (by omega)]
  rw [cmain d u (by omega) (by omega) (by omega),
    cmain d (v-1) (by omega) (by omega) (by omega)]
  unfold d u l v c
  ring_nf

def stripGain (q a r s : ℤ) : ℤ :=
  (denominator (13920-2*r) + denominator (13920-3*s) - denominator 13920 -
    denominator (13920-2*r-3*s)) +
  ((denominator (13919-a) - denominator (13919-a-r)) -
    (denominator (13919-a-2*s) - denominator (13919-a-r-2*s))) +
  ((denominator (37919-q-a) - denominator (37919-q-a-2*r)) -
    (denominator (37919-q-a-3*s) - denominator (37919-q-a-2*r-3*s)))

theorem strip_gain (q a:ℤ) (r s : ℕ)
    (hq : 11600 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12900)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24960)
    (hr : 4 * (r:ℤ) ≤ 3 * (q - 10088)) (hs : 8 * (s:ℤ) ≤ 3 * (q - 10088)) :
    K (rem (tag q a) r 0) + K (rem (tag q a) 0 s) -
    K (rem (tag q a) r s) - K (tag q a) = stripGain q a r s := by
  have zr : tag q a = rem (tag q a) 0 0 := by simp [rem,tag]
  have z := kernel q a 0 0 hq hq' ha ha' hmid hmid' (by omega) (by omega)
  rw [← zr] at z
  rw [kernel q a r 0 hq hq' ha ha' hmid hmid' hr (by omega),
      kernel q a 0 s hq hq' ha ha' hmid hmid' (by omega) hs,
      kernel q a r s hq hq' ha ha' hmid hmid' hr hs, z]
  unfold stripGain
  ring_nf

noncomputable section

def reduced (i:BlockIndex24000) : ℕ :=
  if i.1.val < 13920 then Module.finrank Geom (LinearMap.range (originBlock24000 (cap24000 i.1.val) i))
  else debit24000 i

theorem reduced_le (i:BlockIndex24000) : reduced i ≤ debit24000 i := by
  unfold reduced
  split
  · exact block_rank24000 i
  · exact le_rfl

def reducedAt (q a:ℕ) : ℕ :=
  if h : q < 32161 ∧ a < 37920 then reduced (⟨q,h.1⟩,⟨a,h.2⟩)
  else 0

theorem less (q a:ℕ) (hq:q<13920) : reducedAt q a ≤ boundAt24000 q a := by
  unfold reducedAt boundAt24000
  split
  · rename_i h
    have e:=reduced_le (⟨q,h.1⟩,⟨a,h.2⟩)
    unfold debit24000 at e
    dsimp only at e
    rw [ite_eq_right (by unfold plateau24000; dsimp; omega)] at e
    exact e
  · exact le_rfl

theorem strip_block (q a r s : ℕ)
    (hq : 11600 ≤ q) (hq' : q < 13920) (ha : 10000 ≤ a) (ha' : a ≤ 12900)
    (hmid : 24000 ≤ q+a) (hmid' : q+a ≤ 24960)
    (hr : 4 * r ≤ 3 * (q - 10088)) (hs : 8 * s ≤ 3 * (q - 10088)) :
    (reducedAt q a : ℤ) + stripGain q a r s ≤ targetFee24000 q a := by
  let i : BlockIndex24000 := (⟨q, by omega⟩,⟨a, by omega⟩)
  have he := paired_bound (cap24000 q) i r s
  have hF : initialFlag24000 (cap24000 q) i = tag q a := by
    change initialFlag24000 (cap24000 i.1.val) i = _
    rw [initialFlag24000_eq]
    unfold rowFlag24000 tag cap24000
    simp [i,show q < 28800 by omega, min_eq_left (by omega : (q : ℤ) ≤ 13920)]
  dsimp only at he
  rw [hF] at he
  have ht : targetFee24000 q a = targetCount (tag q a) := by
    unfold targetFee24000
    rw [← targetCount_eq]
    unfold rowFlag24000 tag cap24000
    simp [show q < 28800 by omega, min_eq_left (by omega : (q : ℤ) ≤ 13920)]
  have hg := strip_gain q a r s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [ht]
  unfold reducedAt
  rw [dite_eq_left (by omega)]
  change (reduced i:ℤ) + _ ≤ _
  unfold reduced
  rw [ite_eq_left (show i.1.val < 13920 from hq')]
  change (Module.finrank Geom (LinearMap.range (originBlock24000 (cap24000 q) i)):ℤ) + _ ≤ _
  unfold K at he hg
  omega
end
end Koala6978.Jet4.Row4Bank24000.Double90

