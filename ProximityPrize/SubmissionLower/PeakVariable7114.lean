import ProximityPrize.SubmissionLower.Slateord5_16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanB (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178324 → g≤u →
    ∃ a w l d c,Card b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planB {b u : ℕ} (hp : PlanB b u) : FlexiblePlanB b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩

def FlexibleCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : Card b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u j k g₀ g₁) :
    FlexibleCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u i j (g₁+1) g₂) :
    FlexibleCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleCoverage.complete {b u : ℕ}
    (p : FlexibleCoverage b u (131071*b) ((b+u)*178324+1) 0 u) :
    FlexiblePlanB b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
end
