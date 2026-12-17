import ProximityPrize.SubmissionLower.Layer89Ledger

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
namespace Layer89.Ax.Narrow126

/-- fee cap by degree and worst remaining cost if a new prime enters now. -/
structure Row where
  q : ℕ
  c : ℕ
  caps : List ℕ
  jump : List ℕ

abbrev unitScale : ℕ := 10000000000
abbrev mult : ℕ := 243

def fuel (D : ℕ) (d v : ℕ) : ℕ → List Row → ℕ
  | c, [] => c*D
  | c, x::xs => max (mult*((c-x.c)*v) + fuel D d v x.c xs) (x.jump.getD d 0)

def meter (D : ℕ) : ℕ → ℕ → List Row → Bool
  | _,_,[] => true
  | r,c,x::xs =>
     Nat.ble r x.q && Nat.ble unitScale (x.c*x.q) &&
     (List.range x.caps.length).all (fun e =>
       (List.range e).all fun d =>
        Nat.ble (mult*((c-x.c)*(x.caps.getD e 0)) +
          fuel D e (x.caps.getD e 0) x.c xs) (x.jump.getD d 0)) &&
     meter D x.q x.c xs

theorem fuel_mono {D c d v w:ℕ} (h : v ≤ w) {xs : List Row} :
    fuel D d v c xs ≤ fuel D d w c xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [fuel,fuel]
    exact max_le_max (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (ih (c:=x.c))) le_rfl

theorem fuel_bound {D c d v w e r : ℕ} {x : Row} {xs : List Row}
    (ok : meter D r c (x::xs) = true)
    (same : d=e ∧ v=w ∨ d<e)
    (small : e < x.caps.length)
    (cap : w ≤ x.caps.getD e 0) :
    mult*((c-x.c)*w) + fuel D e w x.c xs ≤ fuel D d v c (x::xs) := by
  rw [fuel]
  rcases same with ⟨rfl,rfl⟩|lt
  · exact le_max_left .. 
  · simp only [meter, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at ok
    have le := ok.1.2 e (List.mem_range.mpr small) d (List.mem_range.mpr lt)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)) (fuel_mono cap)).trans
      (le.trans (le_max_right ..))

end Layer89.Ax.Narrow126
