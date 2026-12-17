import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Boost87

/-!
Exact retained pricing tables, allocation 01. Each leaf checks one natural
price and one charge comparison. The dissection proofs need no recursion
over a coordinate range. Prefix cases specify the number of preceding
layers, allowing direct comparison to Part27.rootBox.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

namespace Koala6979.Proof08
noncomputable section

theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 80 ∧ 10 < e ∧ ((e ≤ floor85 i ∧ (e ≤ 14 ∨ j < 11 ∨ 11 < i)) ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 244 = n)
    (h:310 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i n):Covers p a i b j:=
  EscapeTile h (by rw [eq]; exact hf)

theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

end
end Koala6979.Proof08
