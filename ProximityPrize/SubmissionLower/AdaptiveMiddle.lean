import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option autoImplicit false

namespace Koala7014.ReverseCheck

open Koala7000.IsolatedJet22J (p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 addCap4 leCap4)
open Koala7000.StaticDiff (b7000)
open Koala7000.MiddleBanks (WindowCert)

/-- One choice of caps after the two static factors have been removed. -/
def SplitPrice (W : WindowCert) (budget : ℕ) (s₀ m₀ s₁ m₁ : Cap4) : Prop :=
    ∃ (a b f g : Cap4) (limit : ℕ),
      let V := movingWindow W a b
      leCap4 s₀ f ∧ leCap4 s₁ g ∧
      leCap4 m₀ (rowClass4 V.h0).1 ∧ leCap4 m₁ (rowClass4 V.h1).1 ∧
      Chamber4 f ∧ Chamber4 g ∧ f.1 < p7000 ∧ g.1 < p7000 ∧
      fixedCostNat (b7000 + V.hi) V.ones f g + limit ≤
        budget + fixedCostNat (b7000 + V.hi) V.ones (rowClass4 V.h0).1 (rowClass4 V.h1).1 ∧
      reverseGuardsBool V = true ∧
      ∀ {n2 : ℕ} {Xstar : Cap4}, n2 ≤ maxN2 V → Chamber4 Xstar →
        leCap4 (x9Lb n2) Xstar →
        leCap4 Xstar (curOfOnes V.ones ⟨1, by decide⟩).1 →
        reverseExprN2 (priceAt V Xstar) n2 Xstar ≤ (limit : ℤ)

/-- The second donor can supply both cuts. In that case its static factor is
charged only once, and the clean set does not need to exclude the first locus. -/
def reuseWindow (W : WindowCert) : WindowCert := { W with h0 := W.h1 }

def AdaptiveCover (W : WindowCert) (budget : ℕ) : Prop :=
  ∀ (s₀ m₀ s₁ m₁ : Cap4),
    Chamber4 s₀ → Chamber4 m₀ → Chamber4 s₁ → Chamber4 m₁ →
    leCap4 (addCap4 s₀ m₀) (rowClass4 W.h0).1 →
    leCap4 (addCap4 s₁ m₁) (rowClass4 W.h1).1 →
    SplitPrice W budget s₀ m₀ s₁ m₁ ∨
    SplitPrice (reuseWindow W) budget (0,0,0,0) m₁ s₁ m₁

theorem PriceCover.adaptive {W : WindowCert} {budget : ℕ} (h : PriceCover W budget) :
    AdaptiveCover W budget := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  exact Or.inl (h s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁)

end Koala7014.ReverseCheck
