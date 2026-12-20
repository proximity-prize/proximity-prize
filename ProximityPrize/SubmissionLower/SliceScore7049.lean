import ProximityPrize.SubmissionLower.Plucker25PComb
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

/-- Different homogeneous grades may use different degree cutoffs. -/
def value (B L w t u g k d : ℕ) :=
  (B + 1) * gradeU d w t u L g k - gradeG d w t u L g k

def best (B L D w t u g k : ℕ) : ℕ :=
  (Finset.range (D + 1)).sup (value B L w t u g k)

def total (B L D w t u g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (w + L), best B L D w t u g k

theorem fixed_le (B L D w t u g : ℕ) :
    (B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤ total B L D w t u g := by
  rw [Nat.sub_le_iff_le_add, pluckerU, pluckerG, total, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Nat.sub_le_iff_le_add.mp
  exact Finset.le_sup (f := value B L w t u g k) (Finset.mem_range.mpr (lt_add_one D))

end
end Koala7000.Plucker.Sliced
