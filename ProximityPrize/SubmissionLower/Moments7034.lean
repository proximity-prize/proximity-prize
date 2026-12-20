import ProximityPrize.SubmissionLower.Steps7034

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


lemma simple_count (q j : ℕ) : triLayerCount q j j 0 = min q j + 1 := by
  simp [triLayerCount,min_eq_left (min_le_right q j)]

lemma simple_index (q j : ℕ) : triLayerIndex q j j 0 = min q j * (min q j + 1) / 2 := by
  simp [triLayerIndex,min_eq_left (min_le_right q j)]

lemma twice_half (j : ℕ) : 2*(j*(j+1)/2) = j*(j+1) := by
  rcases Nat.even_or_odd j with he|ho
  · obtain ⟨k,rfl⟩ := he
    rw [←two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨k,rfl⟩ := ho
  rw [show 2*k+1+1 = 2*(k+1) by ring,←mul_assoc,mul_comm _ 2,mul_assoc,
    Nat.mul_div_cancel_left _ (by decide)]

lemma cap_counts (j : ℕ) :
    2*triCount j j j 0 = (j+1)*(j+2) ∧
    3*triDegreeSum j j j 0 = j*(j+1)*(j+2) ∧
    6*triIndexSum j j j 0 = j*(j+1)*(j+2) := by
  have hh (q j : ℕ) (h : q ≤ j) :
      triLayerCount q j j 0 = q+1 ∧ triLayerIndex q j j 0 = q*(q+1)/2 :=
    by rw [simple_count,simple_index,min_eq_left h];simp
  have he (j : ℕ) : triCount j j j 0 = ∑ q ∈ range (j+1), (q+1) :=
    sum_congr rfl fun q h => (hh q j (by simpa using h)).1
  have hd (j : ℕ) : triDegreeSum j j j 0 = ∑ q ∈ range (j+1), q*(q+1) :=
    sum_congr rfl fun q h => congrArg (q*·) (hh q j (by simpa using h)).1
  have hi (j : ℕ) : triIndexSum j j j 0 = ∑ q ∈ range (j+1), q*(q+1)/2 :=
    sum_congr rfl fun q h => (hh q j (by simpa using h)).2
  rw [he,hd,hi]
  induction j with
  | zero => simp
  | succ j h =>
    rw [sum_range_succ,sum_range_succ (f := fun q => q*(q+1)),
      sum_range_succ (f := fun q => q*(q+1)/2)]
    refine ⟨?_,?_,?_⟩
    · rw [mul_add,h.1];ring
    · rw [mul_add,h.2.1];ring
    · rw [mul_add,h.2.2,show 6*((j+1)*(j+1+1)/2) = 3*((j+1)*(j+1+1)) by
        rw [show (6 : ℕ)=3*2 from rfl,mul_assoc,twice_half]]
      ring

def c2 (d j : ℕ) := (j+1)*(j+2+2*(d-j))
def d6 (d j : ℕ) := (j+1)*(2*j*(j+2)+3*(d-j)*(2*j+(d-j)+1))
def i6 (d j : ℕ) := (j+1)*j*(j+2+3*(d-j))
def rFast (d j : ℕ) := c2 d j / 2
def dFast (d j : ℕ) := d6 d j / 6
def iFast (d j : ℕ) := i6 d j / 6

lemma all_counts (d j : ℕ) (hj : j ≤ d) :
    2*triCount d j j 0 = c2 d j ∧ 6*triDegreeSum d j j 0 = d6 d j ∧
    6*triIndexSum d j j 0 = i6 d j := by
  induction d,hj using Nat.le_induction with
  | base =>
    obtain ⟨hr,hd,hi⟩ := cap_counts j
    simp only [c2,d6,i6,Nat.sub_self,mul_zero,zero_mul,add_zero,hr,hi,true_and]
    constructor
    · rw [show (6 : ℕ)=2*3 from rfl,mul_assoc,hd];ring
    ring
  | succ d h ih =>
    obtain ⟨hr,hd,hi⟩ := ih
    have h1 : triLayerCount (d+1) j j 0 = j+1 := by rw [simple_count,min_eq_right (by omega)]
    have h2 : triLayerIndex (d+1) j j 0 = j*(j+1)/2 := by rw [simple_index,min_eq_right (by omega)]
    have ha : d+1-j = d-j+1 := by omega
    rw [triCount,triDegreeSum,triIndexSum,sum_range_succ,sum_range_succ (f := fun q => q*triLayerCount q j j 0),
      sum_range_succ (f := fun q => triLayerIndex q j j 0),←triCount,←triDegreeSum,←triIndexSum,h1,h2]
    refine ⟨?_,?_,?_⟩
    · rw [mul_add,hr,c2,c2,ha];ring
    · rw [mul_add,hd,d6,d6,ha,show d+1=d-j+1+j by omega];ring
    · rw [mul_add,hi,i6,i6,ha,show 6*(j*(j+1)/2)=3*(j*(j+1)) by
        rw [show (6 : ℕ)=3*2 from rfl,mul_assoc,twice_half]]
      ring

lemma stats_exact (d j : ℕ) (hj : j ≤ d) :
    rFast d j = triCount d j j 0 ∧ dFast d j = triDegreeSum d j j 0 ∧
      iFast d j = triIndexSum d j j 0 := by
  obtain ⟨a,b,c⟩ := all_counts d j hj
  unfold rFast dFast iFast
  omega


end
end Koala7034
