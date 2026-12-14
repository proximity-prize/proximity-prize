import ProximityPrize.SubmissionLower.Jet4_Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Knapsack81

/-- An upper bound on the price of any multiset of factors of total weight at most v,
  for each integer weight v from 0 through 100. -/
def prices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2746655108613914, 2746655108613914, 2746655108613914, 3130948715864308, 3532159168741933, 3948394518157668, 6212402849923550, 6212402849923550, 6212402849923550, 6827575559455449, 7663304317792797, 11547050622498118, 11547050622498118, 11547050622498118, 11547050622498118, 12888666772995435, 26749710652894101, 26749710652894111, 26749710652894125, 26749710652894143, 26749710652894165, 29595398150148291, 48622163793524320, 48622163793524334, 48622163793524352, 48622163793524374, 48622163793524400, 81602513431882761, 81602513431882775, 81602513431882793, 81602513431882815, 81602513431882841, 127910894692408506, 127910894692408527, 127910894692408554, 127910894692408587, 127910894692408626, 127910894692408671, 188150701443781278, 188150701443781305, 188150701443781338, 188150701443781377, 188150701443781422, 188150701443781473, 196884563705655461, 208921723103421550, 221011660095291861, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 233157805581677784, 235904460690291698, 235904460690291698, 235904460690291698, 236288754297542092, 236689964750419717, 237106200099835452, 239370208431601334, 239370208431601334, 239370208431601334, 239985381141133233, 240821109899470581, 244704856204175902, 244704856204175902, 244704856204175902, 244704856204175902, 247761370748185962, 259907516234571885, 259907516234571895, 269753214875664039, 269753214875664066, 269753214875664099, 269753214875664138]
def price (v : ℕ) : ℕ := prices.getD v 0

private def testRow (b : ℕ) : Bool :=
  (List.range (101 - b)).all fun v => price b + price v ≤ price (b+v)

private theorem checked : (List.range 101).all testRow = true := by
  decide +kernel

theorem add (b v : ℕ) (h : b + v < 101) : price b + price v ≤ price (b+v) := by
  have hrow := List.all_eq_true.mp checked b (List.mem_range.mpr (by omega))
  unfold testRow at hrow
  exact of_decide_eq_true (List.all_eq_true.mp hrow v (List.mem_range.mpr (by omega)))

def search (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if u ≤ x then 0 else 1 + search u xs

private theorem search_le_length (u : ℕ) (xs : List ℕ) : search u xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [search, List.length_cons]
    split <;> omega

private theorem search_le_index (u v : ℕ) (xs : List ℕ) (h : u ≤ xs.getD v 0) :
    search u xs ≤ v := by
  induction xs generalizing v with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [search]
    cases v with
    | zero =>
      change u ≤ x at h
      rw [if_pos h]
    | succ v =>
      change u ≤ xs.getD v 0 at h
      have := ih v h
      split <;> omega

def minWeight (a : ℕ) : ℕ := search (a * 10000000000000) prices

private theorem total_le {α : Type*} (weight mass : α → ℕ) (xs : List α)
    (he : ∀ x ∈ xs, mass x ≤ price (weight x))
    (hv : (xs.map weight).sum < 101) : (xs.map mass).sum ≤ price (xs.map weight).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hv ⊢
    have hx := he x (List.mem_cons_self ..)
    have hs := ih (fun y hy => he y (List.mem_cons_of_mem _ hy)) (by omega)
    exact (Nat.add_le_add hx hs).trans (add _ _ hv)

theorem lower {α : Type*} (weight mass : α → ℕ) (xs : List α) (a : ℕ)
    (he : ∀ x ∈ xs, mass x ≤ price (weight x))
    (ha : a * 10000000000000 ≤ (xs.map mass).sum) : minWeight a ≤ (xs.map weight).sum := by
  unfold minWeight
  by_cases h : (xs.map weight).sum < 101
  · exact search_le_index _ _ _ (ha.trans (total_le _ _ _ he h))
  · apply (search_le_length _ _).trans
    rw [show prices.length = 101 by decide]
    omega

theorem weighted_lower {α : Type*} (weight mass loss : α → ℕ) (xs : List α) (a r : ℕ)
    (he : ∀ x ∈ xs, mass x ≤ price (weight x))
    (hl : ∀ x ∈ xs, loss x ≤ 14)
    (ha : a * 10000000000000 ≤ (xs.map mass).sum) :
    (r - 14) * minWeight a ≤ (xs.map fun x => (r - loss x) * weight x).sum := by
  refine (Nat.mul_le_mul_left _ (lower weight mass xs a he ha)).trans ?_
  clear he ha
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))

end Koala6978.Jet4.Knapsack81
