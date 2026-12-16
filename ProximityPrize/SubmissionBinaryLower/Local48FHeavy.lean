import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


section
variable {r s D u : ℤ}

theorem heavy48F (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a-2*u)%8=0)
    (pm : a+e-i< r+4*s → (a+e-i-r)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (hH : 0 ≤ H ∧ H+i≤1) (angle : (3*r+D+4*H-4*d-2*y)%8=0)

    (loss : 24*D-9*r+30*u+7*a+12*d-y-4*(a%2)-3*i-24*b+2*s+2*H<0) :
    False := by
  have blo : -i≤ d := by clear * - ha fee hy hi; omega
  have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by clear * - se; omega
  have apr : a%2≤ a := by clear * - ha; omega
  have db : b≤ D := by clear * - hi du bs boost; omega
  rcases cut with h|h
  · have cap : d≤1 ∧ a≤8 ∧ u=0 ∧ D=b ∧ -2≤ r ∧ r≤8 := by
      clear * - ha fee hi hy bs du h loss blo apr se hH db; omega
    clear * - cap h loss hi hy bs fee ha se hH even flat pm node angle ss blo
    by_cases ii : i=0 <;> by_cases yy : y=0 <;>
      first | grind (liaSteps := 1400) -ring | interval_cases d <;> grind (liaSteps := 1900) -ring
  · have cap : a≤1 ∧ D=b ∧ u=0 ∧ -2≤4*d-3*r ∧ 4*d-3*r≤2 := by
      clear * - ha hi hy bs du h loss apr se db hH; omega
    have p : (a+e-i-r)%2=0 ∨ r+4*s≤ a+e-i := by
      by_cases lt : a+e-i< r+4*s
      · exact Or.inl (pm lt)
      · exact Or.inr (le_of_not_gt lt)
    clear pm
    by_cases ii : i=0 <;> by_cases yy : y=0 <;>
      first | grind (liaSteps := 1800) -ring | rcases ss with ns|ns|ns|ns <;> grind (liaSteps := 2400) -ring
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
