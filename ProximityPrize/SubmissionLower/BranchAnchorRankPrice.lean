import ProximityPrize.SubmissionLower.BranchAnchorCost
import ProximityPrize.SubmissionLower.BranchAnchorInterpolation

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.BranchAnchorD4

open Koala7000.TriNodeRank (triRank triCount triDegreeSum triIndexSum triDegSqSum)

theorem rankCost_eq (row : Piece) (a v : Nat) (hwD : (bank row).w ≤ (bank row).D)
    (hwD2 : (bank row).w - 2 ≤ (bank row).D - 4) (hs : row.s < 1024) :
    let bk := bank row
    let dep := row.s - row.c*v
    rankCost row a v =
      ((bk.A+1 : Nat) : ℤ) * (triRank dep bk.D bk.w bk.w bk.u : ℤ) -
      (((bk.A+1 : Nat) : ℤ) - (a : ℤ)) *
        (triRank (dep-v) (bk.D-4) (bk.w-2) (bk.w-2) (bk.u-1) : ℤ) := by
  dsimp only
  unfold rankCost
  rw [ranks_eq]
  have h1 : row.s-row.c*v < 1024 := by omega
  have h2 : row.s-row.c*v-v < 1024 := by omega
  have hyRank := rankFromTables_eq_triRank (u := (bank row).u) hwD h1
  have hpRank := rankFromTables_eq_triRank (u := (bank row).u - 1) hwD2 h2
  generalize hy : buildWUTables (bank row).w (bank row).u = y
  generalize hp : buildWUTables ((bank row).w-2) ((bank row).u-1) = p
  rcases y with ⟨yB,yT⟩
  rcases p with ⟨pB,pT⟩
  rw [hy] at hyRank
  rw [hp] at hpRank
  dsimp only [evalFv] at *
  rw [hyRank,hpRank]

theorem numerator_eq (row : Piece) (a x : Nat) (ha : a ≤ (bank row).A+1) :
    let bk := bank row
    let D2 := bk.D - 4
    let w2 := bk.w - 2
    let u2 := bk.u - 1
    let yR : ℤ := triCount bk.D bk.w bk.w bk.u
    let yN : ℤ := triDegreeSum bk.D bk.w bk.w bk.u
    let yI : ℤ := triIndexSum bk.D bk.w bk.w bk.u
    let yJ : ℤ := triDegSqSum bk.D bk.w bk.w bk.u
    let pR : ℤ := triCount D2 w2 w2 u2
    let pN : ℤ := triDegreeSum D2 w2 w2 u2
    let pI : ℤ := triIndexSum D2 w2 w2 u2
    let W := weight row x
    let fee := max 0 (max
      ((bk.D : ℤ) * ((bk.L : ℤ) * yR - yN) -
        (D2 : ℤ) * (((bk.L - 6 : Nat) : ℤ) * pR - pN))
      (yJ - ((bk.A + 1 - aMax7014 : Nat) : ℤ) * pR))
    numerator row a x =
      ((bk.A+1 : Nat) : ℤ) * ((W : ℤ)*yR-b7014*yN+yI) -
      (((bk.A+1 : Nat) : ℤ) - (a : ℤ)) *
        (pR*((W : ℤ)-x+3*mHi)-b7014*pN+pI+cofactorLossDirect bk.L mLo D2 w2 u2 4 2 W x) -
      (mHi : ℤ)*fee := by
  dsimp only
  unfold numerator
  rw [stats_eq, statsWU_eq, statsWU_eq]
  dsimp only
  rw [← cofactorLossDirect_eq_sum, Nat.cast_sub ha]

private theorem foldl_max_ge_seed (f : Nat → ℤ) (values : List Nat) (seed : ℤ) :
    seed ≤ values.foldl (fun upper v => max upper (f v)) seed := by
  induction values generalizing seed with
  | nil => rfl
  | cons hd tl ih =>
    exact le_trans (le_max_left _ _) (ih _)

private theorem foldl_max_ge_value (f : Nat → ℤ) (values : List Nat) (seed : ℤ)
    (v : Nat) (hv : v ∈ values) :
    f v ≤ values.foldl (fun upper w => max upper (f w)) seed := by
  induction values generalizing seed with
  | nil => simp at hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_trans (le_max_right _ _) (foldl_max_ge_seed f tl _)
    · exact ih _ hv

theorem adjustedMax_ge (row : Piece) (beta a v : Nat) (loss : Nat → Nat) (hv : v ≤ 6) :
    rankCost row a v - (beta : ℤ) * loss v ≤ adjustedMax row beta a loss :=
  foldl_max_ge_value _ _ _ _ (List.mem_range.mpr (by omega))

theorem rank_cost_le_price {I : Type*} [Fintype I] [DecidableEq I]
    (kind : Pricing) (row : Piece) (a beta x : Nat) (v : I → Nat) (nodes : Finset I)
    (hN : Fintype.card I = n7014) (hT : nodes.card = agreement)
    (hv : ∀ j, v j ≤ 6)
    (hBudget : (∑ j ∈ nodes, insideOrder kind (v j)) +
        (∑ j ∈ nodesᶜ, outsideOrder kind (v j)) ≤ x - priceShift kind) :
    ∑ j : I, rankCost row a (v j) ≤ price kind row beta a x := by
  exact Koala7000.Anchor25Q25Branch.sum_le_split_price nodes v (rankCost row a)
    (insideOrder kind) (outsideOrder kind) n7014 agreement (x-priceShift kind)
    (adjustedMax row beta a (insideOrder kind)) (adjustedMax row beta a (outsideOrder kind))
    beta hN hT (by positivity) hBudget
    (fun j _ => adjustedMax_ge row beta a (v j) _ (hv j))
    (fun j _ => adjustedMax_ge row beta a (v j) _ (hv j))

theorem rank_cost_le_weighted_price {I : Type*} [Fintype I] [DecidableEq I]
    (kind : Pricing) (row : Piece) (a x : Nat) (v : I → Nat) (nodes : Finset I)
    (hN : Fintype.card I = n7014) (hT : nodes.card = agreement)
    (hv : ∀ j, v j ≤ 6) (ha : 1 ≤ a) (ha' : a ≤ 398)
    (hBudget : (∑ j ∈ nodes, insideOrder kind (v j)) +
        (∑ j ∈ nodesᶜ, outsideOrder kind (v j)) ≤ x - priceShift kind) :
    397 * (∑ j : I, rankCost row a (v j)) ≤ weightedPrice kind row a x := by
  have hOne := rank_cost_le_price kind row 1 row.betaOne x v nodes hN hT hv hBudget
  have hMax := rank_cost_le_price kind row 398 row.betaMax x v nodes hN hT hv hBudget
  have hAffine (v : Nat) :
      397 * rankCost row a v = (398 - (a : ℤ)) * rankCost row 1 v +
        ((a : ℤ)-1) * rankCost row 398 v := by
    simp only [rankCost,evalFv]
    push_cast
    ring
  unfold weightedPrice
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hAffine (v j)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hOne (by omega))
    (mul_le_mul_of_nonneg_left hMax (by omega))

#print axioms rank_cost_le_weighted_price
#print axioms rankCost_eq
#print axioms numerator_eq

end Koala7000.Anchor25QCert.BranchAnchorD4
