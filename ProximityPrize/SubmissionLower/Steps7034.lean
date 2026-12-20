import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


def steps (s n : ℕ) : ℕ := ∑ i ∈ range n, (s - 2*i)
def moment (s n : ℕ) : ℕ := ∑ i ∈ range n, i*(s-2*i)
def tips (s n : ℕ) : ℕ := ∑ i ∈ range n, (s-2*i)*(s-2*i-1)
def cutAt (s n : ℕ) : ℕ := min n ((s+1)/2)

lemma steps_cut (s n : ℕ) : steps s (cutAt s n) = steps s n := by
  refine sum_subset (range_mono (min_le_left n _)) fun i _ hi => ?_
  rw [mem_range] at *
  unfold cutAt at *
  omega

lemma moment_cut (s n : ℕ) : moment s (cutAt s n) = moment s n := by
  unfold moment
  apply sum_subset (range_mono (min_le_left n _))
  intro i hi h
  rw [mem_range] at hi h
  rw [Nat.sub_eq_zero_of_le (show s ≤ 2*i by omega),mul_zero]

lemma steps_eq (s n : ℕ) (hn : n ≤ (s+1)/2) :
    (steps s n : ℤ) = (n : ℤ)*(s+1-n) := by
  induction n with
  | zero => simp [steps]
  | succ k ih =>
    specialize ih (by omega)
    rw [steps,sum_range_succ,Nat.cast_add,Nat.cast_sub (by omega),←steps,ih]
    push_cast;ring

lemma moment_eq (s n : ℕ) (hn : n ≤ (s+1)/2) :
    6*(moment s n : ℤ) = (n : ℤ)*(n-1)*(3*s+2-4*n) := by
  induction n with
  | zero => simp [moment]
  | succ k ih =>
    specialize ih (by omega)
    rw [moment,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),←moment]
    push_cast
    linarith only [ih]

lemma tips_eq (s n : ℕ) :
    (tips s n : ℤ) = ((s : ℤ)-1)*steps s n - 2*(moment s n : ℤ) := by
  induction n with
  | zero => simp [tips,steps,moment]
  | succ k ih =>
    rw [tips,steps,moment,sum_range_succ,sum_range_succ,sum_range_succ,←tips,←steps,←moment,
        Nat.cast_add,Nat.cast_add,Nat.cast_add,ih]
    by_cases hl : s ≤ 2*k
    · rw [Nat.sub_eq_zero_of_le hl]
      push_cast;ring
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ s-2*k by omega)]
    simp only [Nat.cast_mul,Nat.cast_sub (show 2*k ≤ s by omega),Nat.cast_one,Nat.cast_ofNat]
    ring

lemma tips_diff (s n : ℕ) : tips s n = tips (s-1) n + 2 * steps (s-1) n := by
  rw [tips,tips,steps,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show s-1-2*i=s-2*i-1 by omega]
  rcases ha : s-2*i with _ | u
  · simp
  simp only [Nat.add_sub_cancel]
  rcases u with _ | v
  · simp
  simp only [Nat.add_sub_cancel]
  ring

lemma step_formula (s n : ℕ) :
    (steps s n : ℤ) = (cutAt s n : ℤ)*(s+1-cutAt s n) := by
  exact (congrArg Nat.cast (steps_cut s n).symm).trans (steps_eq _ _ (min_le_right _ _))

lemma moment_formula (s n : ℕ) :
    6*(moment s n : ℤ) = (cutAt s n : ℤ)*(cutAt s n-1)*(3*s+2-4*cutAt s n) := by
  conv_lhs => rw [←moment_cut s n]
  exact moment_eq _ _ (min_le_right _ _)

lemma layer_simple (s q j : ℕ) :
    triLayerRank s q j j 0 = steps (s-(q-min q j)) (min q j+1) := by
  rw [triLayerRank]
  simp only [Nat.min_zero,min_eq_left (min_le_right q j),zero_add,add_zero,
    sum_range_one,Nat.cast_zero,sub_zero,mul_zero]
  unfold steps
  refine sum_congr rfl fun i _ => ?_
  omega

lemma head_sum (s j : ℕ) :
    (triRank s j j j 0 : ℤ) = ((j : ℤ)+1)*steps s (j+1) - moment s (j+1) := by
  have hs (u : ℕ) : triRank s u u u 0 = ∑ q ∈ range (u+1), steps s (q+1) := by
    rw [triRank]
    refine sum_congr rfl fun q hq => ?_
    rw [layer_simple,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hq)),Nat.sub_self,Nat.sub_zero]
  rw [hs]
  induction j with
  | zero => simp [steps,moment]
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_add,ih]
    have a : steps s (j+1+1) = steps s (j+1) + (s-2*(j+1)) := sum_range_succ _ _
    have b : moment s (j+1+1) = moment s (j+1) + (j+1)*(s-2*(j+1)) := sum_range_succ _ _
    rw [a,b]
    push_cast
    ring



lemma rank_tail (s d j : ℕ) (hj : j ≤ d) :
    2 * triRank s d j j 0 + tips (s-(d-j)) (j+1) =
      2 * triRank s j j j 0 + tips s (j+1) := by
  induction d, hj using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    have ha : triRank s (d+1) j j 0 =
        triRank s d j j 0 + steps (s-(d-j)-1) (j+1) := by
      rw [triRank,sum_range_succ,layer_simple,min_eq_right (by omega : j ≤ d+1),
        show s-(d+1-j) = s-(d-j)-1 from by omega];rfl
    rw [ha,show s-(d+1-j) = s-(d-j)-1 from by omega]
    have ht := tips_diff (s-(d-j)) (j+1)
    omega

def sFast (s n : ℕ) : ℤ := (cutAt s n : ℤ)*(s+1-cutAt s n)
def mFast (s n : ℕ) : ℤ := (cutAt s n : ℤ)*(cutAt s n-1)*(3*s+2-4*cutAt s n)
def tFast (s n : ℕ) : ℤ := 3*((s : ℤ)-1)*sFast s n-mFast s n
def rank6 (s d j : ℕ) : ℤ :=
  6*(j+1 : ℤ)*sFast s (j+1) - mFast s (j+1) + tFast s (j+1) - tFast (s-(d-j)) (j+1)
def rank2 (s d j : ℕ) : ℕ := (rank6 s d j).toNat / 6

lemma tips_fast (s n : ℕ) : 3*(tips s n : ℤ) = tFast s n := by
  rw [tips_eq,tFast,sFast,mFast,←step_formula,←moment_formula]
  ring

lemma rank2_eq (s d j : ℕ) (hj : j ≤ d) : rank2 s d j = triRank s d j j 0 := by
  have ht := congrArg (Nat.cast : ℕ → ℤ) (rank_tail s d j hj)
  push_cast at ht
  have he : rank6 s d j = 6*(triRank s d j j 0 : ℤ) := by
    rw [rank6,sFast,mFast,←step_formula,←moment_formula,←tips_fast,←tips_fast]
    linarith only [ht,head_sum s j]
  rw [rank2,he,show (6 : ℤ)*triRank s d j j 0 = ((6*triRank s d j j 0 : ℕ) : ℤ) by push_cast;rfl,
    Int.toNat_natCast,Nat.mul_div_cancel_left _ (by decide)]


end
end Koala7034
