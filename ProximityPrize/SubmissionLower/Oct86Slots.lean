import ProximityPrize.SubmissionLower.Oct86Rank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Oct86

def short (u x y d k : ℕ) :=
  if k*d ≤ u ∧ k*((d+1)/2) ≤ x then
    area3 (u-k*d) (x-k*((d+1)/2)) (y-k*(d/2)) else 0

def byAxis (i : Fin 2) (x y : ℕ) : Fin 2 → ℕ := fun z => if z = i then x else y

lemma delta_tail (t x : ℕ) : delta (t-x) = delta (t-(x+1)) + (t-x) := by
  rw [show t-(x+1)=t-x-1 by omega]
  cases t-x with
  | zero => simp
  | succ y => simp [delta_step]

lemma area3_pair (t x y : ℕ) (h : x ≤ y) :
    area3 t x (y+1) ≤ area3 t (x+1) y := by
  have a := area3_exact t x (y+1)
  have b := area3_exact t (x+1) y
  rw [show t-(y+1)-x-1=t-y-(x+1)-1 by omega] at a
  have := delta_tail t x
  have := delta_tail t y
  omega

lemma area3_shift (t q x y : ℕ) (h : x+q ≤ y) :
    area3 t x (y+q) ≤ area3 t (x+q) y := by
  induction q generalizing x y with
  | zero => simp
  | succ q ih =>
    rw [show x+q.succ = x+1+q by omega, show y+q.succ = (y+q)+1 by omega]
    exact (area3_pair t x (y+q) (by omega)).trans (ih (x+1) y (by omega))

theorem slots_le (u x y d k a b : ℕ) (i : Fin 2)
    (xy : x ≤ y) (tot : a+b=d) (large : (d+1)/2 ≤ a) :
    slots u (byAxis i x y) d (byAxis i a b) k ≤ short u x y d k := by
  unfold slots
  split
  · rename_i room
    have ax : k*a ≤ x := by
      fin_cases i <;> simp [byAxis] at room <;> omega
    let l := (d+1)/2
    let r := d/2
    let q := k*a - k*l
    have hl : k*l ≤ k*a := Nat.mul_le_mul_left _ large
    have lr : k*r ≤ k*l := Nat.mul_le_mul_left _ (by dsimp [l,r]; omega)
    have hsum : k*a + k*b = k*l + k*r := by
      rw [← Nat.mul_add,← Nat.mul_add,tot, show l+r=d by dsimp [l,r];omega]
    unfold short
    rw [ite_eq_left (And.intro room.1 (hl.trans ax))]
    have mid : area3 (u-k*d) (x-k*a) (y-k*b) ≤ area3 (u-k*d) (x-k*l) (y-k*r) := by
      have ex : x-k*a+q = x-k*l := by dsimp [q];omega
      have ey : y-k*r+q = y-k*b := by dsimp [q];omega
      have g := area3_shift (u-k*d) q (x-k*a) (y-k*r) (by omega)
      rwa [ex,ey] at g
    fin_cases i
    · simpa [area, byAxis,l,r] using mid
    · rw [area,area3_comm]
      simpa [byAxis,l,r] using mid
  · exact Nat.zero_le _

lemma area_axis (u x y : ℕ) (i : Fin 2) :
    area u (byAxis i x y) = area3 u x y := by
  fin_cases i
  · simp [area, byAxis]
  · simp [area, byAxis, area3_comm u y x]

lemma debit_axis (u x y h nodes moment : ℕ) (i : Fin 2) :
    rectDebit u h nodes moment (byAxis i x y) =
      area3 u x y * nodes + h * (x+y+2) * moment := by
  rw [rectDebit, area_axis]
  have sum : byAxis i x y 0 + byAxis i x y 1 = x+y := by
    fin_cases i <;> simp [byAxis,add_comm]
  rw [sum]

lemma orient (d : ℕ) (w : Fin 2 → ℕ) (h : d ≤ w 0 + w 1) :
    ∃ (i : Fin 2) (a b : ℕ), a+b=d ∧ (d+1)/2 ≤ a ∧ ∀ z, byAxis i a b z ≤ w z := by
  rcases le_total (w 1) (w 0) with h01|h10
  · refine ⟨0, min d (w 0), d-w 0, by omega, by omega, ?_⟩
    intro z
    fin_cases z <;> simp [byAxis] <;> omega
  · refine ⟨1, min d (w 1), d-w 1, by omega, by omega, ?_⟩
    intro z
    fin_cases z <;> simp [byAxis] <;> omega

end Oct86
