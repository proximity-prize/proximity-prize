-- SpotPlans
import ProximityPrize.SubmissionLower.Slateord7_15
import ProximityPrize.SubmissionLower.Slateord7_13
set_option linter.all false

namespace Aster71.Bevel.Spot
section
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Swell Biv
variable {k : Type} [Field k] {a b c d h i j l p r u w z L g₀ g₁ g₂ i' : ℕ}

/-- Each height, altitude and slope may use its own admissible interpolation shape. -/
def RangePlan (b u r i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤971 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w z p l d c, Swell.Spot.CardD b u a w z p r l d c ∧
      FundsB b u a w z p 2 r l d c g L h

theorem RangePlan.ofCoverage (q : Swell.Spot.CardD b u a w z p r l d c)
    (cv : Coverage b u a w z p 2 r l d c i j g₀ g₁) :
    RangePlan b u r i j g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  exact ⟨a,w,z,p,l,d,c,q,cv h L g hh hd hl hr hg hk⟩

theorem RangePlan.join (h₀ : RangePlan b u r i j g₀ g₁)
    (h₁ : RangePlan b u r j i' g₀ g₁) :
    RangePlan b u r i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem RangePlan.stack (h₀ : RangePlan b u r i j g₀ g₁)
    (h₁ : RangePlan b u r i j (g₁+1) g₂) :
    RangePlan b u r i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

theorem RangePlan.choose (hm : RangePlan b u r (131071*b) ((b+u)*178373+1) 0 u)
    (hh : h≤971) (hd : (131071+h)*b≤L) (hr : L≤(b+u)*178373) (H : Form k)
    (hb : H.totalDegree=b) (hu : Raw.index H=u) :
    ∃ a w z p l d c, Swell.Spot.CardD b u a w z p r l d c ∧
      ∃ L₀ L₁ m e δ,topSlope H≤L₁ ∧ (topSlope H=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
        allowed (131071+h) L m e ∧ Flexible b u L h l a w z p L₀ 2 r L₁ m e δ c := by
  have ⟨hs,ht⟩ := slope_range H
  rw [hb] at hs
  rw [hb,hu] at ht
  obtain ⟨a,w,z,p,l,d,c,q,hx⟩ := hm h L (topSlope H-b) hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
  refine ⟨a,w,z,p,l,d,c,q,?_⟩
  rwa [FundsB,Nat.add_sub_of_le hs] at hx

def PlanD (b u r : ℕ) :=
  RangePlan b u r (131071*b) ((b+u)*178373+1) 0 u
end
end Aster71.Bevel.Spot
