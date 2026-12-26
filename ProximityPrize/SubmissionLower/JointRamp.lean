import ProximityPrize.SubmissionLower.JointBridge
import ProximityPrize.SubmissionLower.Arc030
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp (m z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j)

theorem reverse_ranges (m z n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
      (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j) =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem reverse_eq (m z n r f u : ℕ) (hr : r ≤ f) :
    reverseRamp m z n r f u =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 90-(b+2*c+3*d)
  let f := 39-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (174-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (174-(b+c+d)),Tickets.Joint.fee 90 25 39 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed
end
