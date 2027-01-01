import ProximityPrize.SubmissionLower.ClaimBasis19

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Disc18.Hexa18

variable {D n a b p o f g w c x d : ℕ}

private def every19 (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (i+n) && every19 f i n

private def span19 (i k : ℕ) (f : ℕ → Bool) : Bool := every19 f i (k+1-i)

private theorem span19.get {f : ℕ → Bool} {i k j : ℕ} (h : span19 i k f)
    (hl : i≤j) (hu : j≤k) : f j := by
  have aux {m : ℕ} (hh : every19 f i m) (hm : j < i+m) : f j := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [every19,Bool.and_eq_true] at hh
      by_cases he : j=i+m
      · exact he.symm ▸ hh.1
      exact ih hh.2 (by omega)
  exact aux h (by omega)

local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixr:80 " ^ₚ " => Nat.pow
private def pitch19 (D d a b p o f g w c u t v z : ℕ) : Bool :=
  decide (0<z ∧ u*(2*d-2)+t*d≤z*w ∧
    u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d)) &&
  span19 0 d fun x =>
  span19 x (min d (2 *ₚ x)) fun y =>
  span19 (x +ₚ y) (min (3 *ₚ x) (2 *ₚ y)) fun q =>
  span19 y (min d (3 *ₚ y -ₚ q)) fun r =>
  span19 (x +ₚ q) (min (4 *ₚ x) (2 *ₚ q -ₚ y)) fun s =>
  span19 r (min d (2 *ₚ r -ₚ y)) fun l =>
    Nat.ble (z *ₚ (a *ₚ x +ₚ b *ₚ y +ₚ p *ₚ q +ₚ o *ₚ r +ₚ f *ₚ s +ₚ g *ₚ l)) (u *ₚ (x *ₚ (x -ₚ 1) +ₚ (y -ₚ x) ^ₚ 2 +ₚ (q -ₚ (x +ₚ y)) ^ₚ 2 +ₚ (s -ₚ (x +ₚ q)) ^ₚ 2 +ₚ (r -ₚ y) ^ₚ 2 +ₚ (l -ₚ r) ^ₚ 2) +ₚ t *ₚ (if l=d then x else 0) +ₚ v)

private theorem pitch19.sound {u t v z : ℕ}
    (h : pitch19 D d a b p o f g w c u t v z) : Pitch D d a b p o f g w c u t v z := by
  rw [pitch19,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩
  intro x hx y hy hxy hyx q hq r hr s hs l hl
  have h₀ := span19.get h.2 (Nat.zero_le x) (Nat.le_of_lt_succ (Finset.mem_range.mp hx))
  have h₁ := span19.get h₀ hxy (le_min (Nat.le_of_lt_succ (Finset.mem_range.mp hy)) hyx)
  have h₂ := span19.get h₁ (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
  have h₃ := span19.get h₂ (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  have h₄ := span19.get h₃ (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  have h₅ := span19.get h₄ (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
  exact Nat.ble_eq.mp h₅


/-- One certificate for each degree beginning at two, stored in fields of 72 bits. -/
def nba6 (D a b p o f g w c x : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
    let y := x >>> (72*j)
    pitch19 D (j+2) a b p o f g w c (y%262144) ((y >>> 18)%65536)
      ((y >>> 34)%268435456) ((y >>> 62)%1024) &&
    nba6 D a b p o f g w c x j

theorem nba6.get {j : ℕ}
    (h : nba6 D a b p o f g w c x j) (hl : 2 ≤ d) (hu : d ≤ j+1) :
    ∃ u t v z, Pitch D d a b p o f g w c u t v z := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nba6] at h
    rw [Bool.and_eq_true] at h
    by_cases he : d = j+2
    · subst d
      exact ⟨_,_,_,_,pitch19.sound h.1⟩
    exact ih h.2 (by omega)

theorem naa4 (x : ℕ)
    (h : decide (n < 2130706433 ∧ a+2*b+3*p+3*o+4*f+4*g ≤ w) &&
       nba6 D a b p o f g w c x (n-1)) : Net D n a b p o f g w c := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun _ hi hj => nba6.get h.2 hi (by omega)⟩

end Aster71.Disc18.Hexa18
end
