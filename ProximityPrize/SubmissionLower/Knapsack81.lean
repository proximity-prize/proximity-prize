import ProximityPrize.SubmissionLower.Jet4_Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Knapsack81

/-- An upper bound on the price of any multiset of factors of total weight at most v,
  for each integer weight v from 0 through 100. -/
def prices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2810225394641127, 2810225394641127, 2810225394641127, 3213772862430974, 3635467992452067, 4072190313909331, 6523181132231811, 6523181132231811, 6523181132231811, 7189314998902660, 7905414873815253, 12112986798840643, 12112986798840643, 12112986798840643, 12112986798840643, 13549676348004951, 27623190123456014, 27623190123456024, 27623190123456038, 27623190123456056, 27623190123456078, 30669818916342392, 50154313677918195, 50154313677918209, 50154313677918227, 50154313677918249, 50154313677918275, 84257088753518289, 84257088753518303, 84257088753518321, 84257088753518343, 84257088753518369, 132079428398578798, 132079428398578819, 132079428398578846, 132079428398578879, 132079428398578918, 132079428398578963, 194367202904725043, 194367202904725070, 194367202904725103, 194367202904725142, 194367202904725187, 194367202904725238, 203191910663565974, 215599300550586805, 228059469004851302, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 240575846926770847, 243386072321411974, 243386072321411974, 243386072321411974, 243789619789201821, 244211314919222914, 244648037240680178, 247099028059002658, 247099028059002658, 247099028059002658, 247765161925673507, 248481261800586100, 252688833725611490, 252688833725611490, 252688833725611490, 252688833725611490, 255682659128307316, 268199037050226861, 268199037050226871, 278624291658243332, 278624291658243359, 278624291658243392, 278624291658243431]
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

namespace Koala6978.Jet4.KnapsackJ82

/-- An upper bound on the price of any multiset of factors of total weight at most v,
  for each integer weight v from 0 through 15. -/
def prices : List ℕ := [0, 0, 0, 46512169740612512, 56059694155761683, 75290262398484631, 131197080841797271, 179218005793315048, 219110290385016644, 240575846926770847, 240575846926770847, 265622460125629156, 287088016667383359, 310415086635112319, 358436011586630096, 398328296178331692]
def price (v : ℕ) : ℕ := prices.getD v 0

private def testRow (b : ℕ) : Bool :=
  (List.range (16 - b)).all fun v => price b + price v ≤ price (b+v)

private theorem checked : (List.range 16).all testRow = true := by
  decide +kernel

theorem add (b v : ℕ) (h : b + v < 16) : price b + price v ≤ price (b+v) := by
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
    (hv : (xs.map weight).sum < 16) : (xs.map mass).sum ≤ price (xs.map weight).sum := by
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
  by_cases h : (xs.map weight).sum < 16
  · exact search_le_index _ _ _ (ha.trans (total_le _ _ _ he h))
  · apply (search_le_length _ _).trans
    rw [show prices.length = 16 by decide]
    omega

end Koala6978.Jet4.KnapsackJ82
