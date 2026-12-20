import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Koala7000.Anchor25Q25Branch

theorem sum_le_split_price {I : Type*} [Fintype I] [DecidableEq I]
    (nodes : Finset I) (v : I → ℕ) (cost : ℕ → ℤ) (inside outside : ℕ → ℕ)
    (N T budget : ℕ) (chargeIn chargeOut beta : ℤ)
    (hN : Fintype.card I = N) (hT : nodes.card = T)
    (hBeta : 0 ≤ beta)
    (hBudget : (∑ j ∈ nodes, inside (v j)) + (∑ j ∈ nodesᶜ, outside (v j)) ≤ budget)
    (hInner : ∀ j ∈ nodes, cost (v j) - beta * (inside (v j) : ℤ) ≤ chargeIn)
    (hOuter : ∀ j ∈ nodesᶜ, cost (v j) - beta * (outside (v j) : ℤ) ≤ chargeOut) :
    ∑ j : I, cost (v j) ≤ (T : ℤ) * chargeIn + ((N - T : ℕ) : ℤ) * chargeOut + beta * budget := by
  have hComp : nodesᶜ.card = N - T := by
    rw [Finset.card_compl, hN, hT]
  have hIn : ∑ j ∈ nodes, cost (v j) ≤
      (T : ℤ) * chargeIn + beta * (∑ j ∈ nodes, (inside (v j) : ℤ)) := calc
    _ ≤ ∑ j ∈ nodes, (chargeIn + beta * (inside (v j) : ℤ)) :=
      Finset.sum_le_sum fun j hj => sub_le_iff_le_add.mp (hInner j hj)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hT, Finset.mul_sum]
  have hOut : ∑ j ∈ nodesᶜ, cost (v j) ≤
      ((N - T : ℕ) : ℤ) * chargeOut + beta * (∑ j ∈ nodesᶜ, (outside (v j) : ℤ)) := calc
    _ ≤ ∑ j ∈ nodesᶜ, (chargeOut + beta * (outside (v j) : ℤ)) :=
      Finset.sum_le_sum fun j hj => sub_le_iff_le_add.mp (hOuter j hj)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hComp, Finset.mul_sum]
  have hBudgetZ : (∑ j ∈ nodes, (inside (v j) : ℤ)) +
      (∑ j ∈ nodesᶜ, (outside (v j) : ℤ)) ≤ (budget : ℤ) := by exact_mod_cast hBudget
  have hSplit : ∑ j : I, cost (v j) = (∑ j ∈ nodes, cost (v j)) +
      (∑ j ∈ nodesᶜ, cost (v j)) := (Finset.sum_add_sum_compl nodes (fun j => cost (v j))).symm
  have hPaid := mul_le_mul_of_nonneg_left hBudgetZ hBeta
  rw [mul_add] at hPaid
  linarith only [hIn, hOut, hSplit, hPaid]

#print axioms sum_le_split_price

end Koala7000.Anchor25Q25Branch
