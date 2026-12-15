import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BSingle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Conditional82

open Koala6978.Jet4.Subcase2bPers24BSingle (singleResidual)

/-- Index by the total old degree j. At each index the linear bound v
supplies the remaining lower bound for the total degree. -/
def residual (e v wi j : ℕ) : ℕ → ℕ
  | 0 => singleResidual 0 (e * j) wi
  | fuel + 1 =>
    max (singleResidual (e * (v - 5 * j)) (e * j) wi)
        (residual e v wi (j + 1) fuel)

theorem residual_sound {e v wi j b J u fuel : ℕ}
    (hh : v ≤ b + 5 * J) (hj : j ≤ J) (hf : v ≤ 5 * (j + fuel))
    (bound : ∀ B K, B ≤ b → K ≤ J → u ≤ singleResidual (e * B) (e * K) wi) :
    u ≤ residual e v wi j fuel := by
  induction fuel generalizing j with
  | zero =>
    simp only [residual]
    simpa only [Nat.mul_zero] using bound 0 j (Nat.zero_le _) hj
  | succ n ih =>
    rw [residual]
    by_cases h : j = J
    · exact le_max_of_le_left (bound _ _ (by omega) hj)
    · exact le_max_of_le_right (ih (by omega) (by omega))

/-- The sum over retained factors costs at least e copies of each degree. -/
theorem retained {α : Type*} (xs : List α) (pick : α → Bool)
    (p cost : α → ℕ) (e : ℕ)
    (hp : ∀ x ∈ xs.filter pick, e * p x ≤ cost x) :
    e * ((xs.filter pick).map p).sum ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : pick x = true
    · simp only [List.filter_cons, h, if_true, List.map_cons, List.sum_cons, Nat.mul_add] at hp ⊢
      exact Nat.add_le_add (hp x (List.mem_cons_self ..)) (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)))
    · simp only [List.filter_cons, h, if_false, List.map_cons, List.sum_cons] at hp ⊢
      exact (ih hp).trans (Nat.le_add_left _ _)

theorem add_weight {α : Type*} (b j : α → ℕ) (xs : List α) :
    (xs.map (fun x => b x + 5 * j x)).sum = (xs.map b).sum + 5 * (xs.map j).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega

theorem product_bound {α : Type*} (xs : List α) (b j : α → ℕ)
    {e v wi j0 hb hj u : ℕ}
    (hv : v ≤ (xs.map (fun x => b x + 5 * j x)).sum)
    (hj0 : j0 ≤ (xs.map j).sum)
    (hb1 : e * (xs.map b).sum ≤ hb) (hj1 : e * (xs.map j).sum ≤ hj)
    (bound : ∀ B J, B ≤ hb → J ≤ hj → u ≤ singleResidual B J wi) :
    u ≤ residual e v wi j0 ((v + 4) / 5 - j0) := by
  rw [add_weight] at hv
  refine residual_sound hv hj0 (by omega) ?_
  intro B J hB hJ
  exact bound _ _ ((Nat.mul_le_mul_left _ hB).trans hb1) ((Nat.mul_le_mul_left _ hJ).trans hj1)

def useBound (a w : ℕ) : Bool :=
  let code := Nat.add (Nat.mul a 1024) w
  (bif Nat.blt code 333299 then (bif Nat.blt code 241139 then (bif Nat.blt code 205292 then (bif Nat.blt code 205290 then (Nat.beq code 205289) else (bif Nat.blt code 205291 then (Nat.beq code 205290) else (Nat.beq code 205291))) else (bif Nat.blt code 241136 then (bif Nat.blt code 241135 then (Nat.beq code 205292) else (Nat.beq code 241135)) else (bif Nat.blt code 241138 then (Nat.beq code 241136) else (Nat.beq code 241138)))) else (bif Nat.blt code 282099 then (bif Nat.blt code 282097 then (bif Nat.blt code 241166 then (Nat.beq code 241139) else (Nat.beq code 241166)) else (bif Nat.blt code 282098 then (Nat.beq code 282097) else (Nat.beq code 282098))) else (bif Nat.blt code 282124 then (bif Nat.blt code 282123 then (Nat.beq code 282099) else (Nat.beq code 282123)) else (bif Nat.blt code 311795 then (Nat.beq code 282124) else (Nat.beq code 311795))))) else (bif Nat.blt code 13107484 then (bif Nat.blt code 512490 then (bif Nat.blt code 369139 then (bif Nat.blt code 340467 then (Nat.beq code 333299) else (Nat.beq code 340467)) else (bif Nat.blt code 397807 then (Nat.beq code 369139) else (Nat.beq code 397807))) else (bif Nat.blt code 7627093 then (bif Nat.blt code 5017986 then (Nat.beq code 512490) else (Nat.beq code 5017986)) else (bif Nat.blt code 13107481 then (Nat.beq code 7627093) else (Nat.beq code 13107481)))) else (bif Nat.blt code 21504076 then (bif Nat.blt code 17815552 then (bif Nat.blt code 16896239 then (Nat.beq code 13107484) else (Nat.beq code 16896239)) else (bif Nat.blt code 21504067 then (Nat.beq code 17815552) else (Nat.beq code 21504067))) else (bif Nat.blt code 22528076 then (bif Nat.blt code 21504079 then (Nat.beq code 21504076) else (Nat.beq code 21504079)) else (bif Nat.blt code 23372879 then (Nat.beq code 22528076) else (Nat.beq code 23372879))))))

def combine (a w r wi c : ℕ) : ℕ :=
  if useBound a w then
    let v := Knapsack81.minWeight a
    let j := KnapsackJ82.minWeight a
    min c (residual (r - 14) v wi j ((v + 4) / 5 - j))
  else c

theorem combine_le {a w r wi u c : ℕ}
    (hres : u ≤ residual (r - 14) (Knapsack81.minWeight a) wi (KnapsackJ82.minWeight a)
      ((Knapsack81.minWeight a + 4) / 5 - KnapsackJ82.minWeight a))
    (h : u ≤ c) : u ≤ combine a w r wi c := by
  unfold combine
  split
  · exact le_min h hres
  · exact h

end Koala6978.Jet4.Conditional82
