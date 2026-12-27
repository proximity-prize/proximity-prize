import ProximityPrize.SubmissionLower.Arc009
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
namespace Aster71.Tickets
variable {a b c s e f k : ℕ}

/-- The extra cap is on the sum of the two highest jet exponents.
Only a double or a triple can require one unit of this cap. -/
def pairedGain (a b c s e f : ℕ) :=
  let r := min e f
  min (gain a b c s r)
    (min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2))

theorem paired_slots (h : Fits a b c s (min e f) k)
    (hA : k ≤ a+f+min e f) (hS : k ≤ s+f+min e f)
    (hB : 2*k ≤ 2*s+b+f+min e f) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := min (min e f) (k/3)
  have hj : j ≤ e := by unfold j; omega
  have hf : j ≤ f := by unfold j; omega
  have hg : 3*j ≤ k := by unfold j; omega
  have ha : k ≤ 2*a+j := by unfold j; omega
  have hs : k ≤ 2*s+j := by unfold j; omega
  have hb : k ≤ s+b+j := by unfold j; omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j; omega
  have hx : k ≤ a+f+j := by unfold j; omega
  have hy : k ≤ s+f+j := by unfold j; omega
  have hz : 2*k ≤ 2*s+b+f+j := by unfold j; omega
  let n := min ((k-3*j)/2) (f-j)
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,by unfold n; omega,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem paired_gain_ok (a b c s e f : ℕ) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s (pairedGain a b c s e f) j n l u := by
  apply paired_slots
  · have ho : pairedGain a b c s e f ≤ gain a b c s (min e f) := min_le_left ..
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := gain_fits a b c s (min e f)
    constructor <;> omega
  all_goals unfold pairedGain; dsimp only; omega
end Aster71.Tickets
