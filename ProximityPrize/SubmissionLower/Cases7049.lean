import ProximityPrize.SubmissionLower.Menu7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

open Appendix
lemma all_difficult (P : ℕ → ℕ → ℕ → Prop)
    (case1_2_1 : P 1 2 1)
    (case2_2_1 : P 2 2 1)
    (case3_2_1 : P 3 2 1)
    (case4_2_1 : P 4 2 1)
    (case5_2_1 : P 5 2 1)
    (case6_2_1 : P 6 2 1)
    (case7_2_1 : P 7 2 1)
    (case8_2_1 : P 8 2 1)
    (case5_3_1 : P 5 3 1)
    (case6_3_1 : P 6 3 1)
    (case7_3_1 : P 7 3 1)
    (case8_3_1 : P 8 3 1)
    (case9_3_1 : P 9 3 1)
    (case10_3_1 : P 10 3 1)
    (case11_3_1 : P 11 3 1)
    (case9_4_1 : P 9 4 1)
    (case10_4_1 : P 10 4 1)
    (case11_4_1 : P 11 4 1)
    (case12_4_1 : P 12 4 1)
    (case13_4_1 : P 13 4 1)
    (case9_4_2 : P 9 4 2)
    (case10_4_2 : P 10 4 2)
    (case11_4_2 : P 11 4 2)
    (case12_4_2 : P 12 4 2)
    (case13_4_2 : P 13 4 2) :
    ∀ d r i, difficult d r i → 1 ≤ i → r-i ≤ d → P d r i := by
  intro d r i ht hp hd
  rcases ht with ⟨rfl,rfl,he⟩|⟨rfl,rfl,he,hf⟩|⟨rfl,he,hf,hg⟩
  · have : 1 ≤ d := by omega
    interval_cases d <;> assumption
  · interval_cases d <;> assumption
  · interval_cases i <;> interval_cases d <;> assumption

lemma permit_of {off top D R I : ℕ} {v : Class4}
    (hc : lo ≤ max W.lo (edge d r i + 1) ∧ W.hi ≤ hi ∧ d ≤ D ∧ r ≤ R ∧ i ≤ I ∧
      a ≤ 800 ∧ Bonus W a ∧ leClass4 v ((d,0,i,r),0) ∧ (r = 2 → k+s ≤ top))
    (hn : Sharp (fitWindow W 0 0 off) f D R I s) (ha : Slab lo hi D R I 1 a k)
    (ht : Shuttle W v (k+s)) : Permit W off f top d r i := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hc
  exact ⟨lo,hi,D,R,I,a,k,s,v,h1,h2,h3,h4,h5,h6,h7,h8,h9,hn,ha,ht⟩


end
end Koala7049
