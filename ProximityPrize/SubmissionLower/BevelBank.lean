import ProximityPrize.SubmissionLower.BevelGridThree
import ProximityPrize.SubmissionLower.BevelMarch

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def planD (b a w z p r : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
  stride := if r=2 then 2 else 6
  valid := fun i j => if r=2 then
    twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
    else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
  breaks := cuts

def OrderedD (b a w z p r : ℕ) := ∀ t : ℕ,
    (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card ≤ (rowC a w z p r 0 t).card

theorem planD_sound (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r)) (ho : OrderedD b a w z p r) :
    (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)) := by
  constructor
  · simp only [planD]
    split <;> decide
  · intro t
    simp only [planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
  · intro i j hh
    rcases hr with rfl|rfl
    · simp only [planD,ite_true,Bool.and_eq_true] at hh ⊢
      exact (two_series ha hh.1).sub (two_series ht hh.2)
    simp only [planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

theorem bankD (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r))
    (hs : (planD b a w z p r cuts).full w 0 i x xs=some c)
    (ho : OrderedD b a w z p r) :
    (∑ t ∈ range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t) ≤ c := by
  have he := RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
  rw [←range_eq_Ico] at he
  simp only [bdr,show 6*radius 6=6 by decide,show ∀ t:ℕ,6*t/6=t by intro t;omega]
  exact he

end Aster71.Swell
end
