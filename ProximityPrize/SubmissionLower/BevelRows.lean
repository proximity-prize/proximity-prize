import ProximityPrize.SubmissionLower.MixedChain
import ProximityPrize.SubmissionLower.DoubleMomentCount
import ProximityPrize.SubmissionLower.DoubleMomentDepth
import ProximityPrize.SubmissionLower.DoubleMomentDegree
import ProximityPrize.SubmissionLower.DoubleMomentPoles
import ProximityPrize.SubmissionLower.DoubleRowTwo
import ProximityPrize.SubmissionLower.DoubleGuard
import ProximityPrize.SubmissionLower.CroppedPages

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {L δ i' h' k' : ℕ}

structure WindowFit (a w z q₀ : ℕ) : Prop where
  cap : Clipped.Fits a w z
  large : 2*z+2≤q₀
  small : 2*q₀≤w
  short : w≤2*q₀+z

def fitD (a w z q₀ : ℕ) :=
  fitsTest a w z && decide (2*z+2≤q₀ ∧ 2*q₀≤w ∧ w≤2*q₀+z)

theorem fitD_sound (h : fitD a w z q₀=true) : WindowFit a w z q₀ := by
  simp only [fitD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fits_sound h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def countD (a w z q₀ r₀ b u t : ℕ) :=
  DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def rowSeries (f : ℕ → ℕ) (w u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => f (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := max r (stop w u q j)
    Contact.loop (fun n =>
      let t := r+n
      f t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      rowSeries f w u q s j y xs

theorem rowSeries_eq (f : ℕ → ℕ) (hq : 0<q) (hr : r≤w+1) (i x : ℕ) (xs : List Node) :
    rowSeries f w u q r i x xs =
      ∑ t ∈ Ico r (w+1),f t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    have hi : r≤max r (stop w u q j) := le_max_left _ _
    have he : stop w u q j≤w+1 := min_le_left ..
    have hs : max r (stop w u q j)≤w+1 := max_le hr he
    rw [rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn; omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hb,ht⟩ := mem_Ico.mp ht
      have hj := (le_max_right r (stop w u q j)).trans hb
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

end Aster71.Swell
end
