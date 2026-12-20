import ProximityPrize.SubmissionLower.BranchAnchorD4
import ProximityPrize.SubmissionLower.Anchor25QCertCore

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.BranchAnchorD4

private theorem max_affine_chord {l x r : ℤ} (hl : l ≤ x) (hr : x ≤ r) (m c : ℤ) :
    (r-l) * max 0 (m*x+c) ≤
      (r-x) * max 0 (m*l+c) + (x-l) * max 0 (m*r+c) := by
  have hL : 0 ≤ r - x := by omega
  have hR : 0 ≤ x - l := by omega
  rcases le_total 0 (m*x+c) with hx | hx
  · rw [max_eq_right hx]
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (m*l+c)) hL
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (m*r+c)) hR
    calc
      _ = (r-x)*(m*l+c) + (x-l)*(m*r+c) := by ring
      _ ≤ _ := add_le_add h1 h2
  · rw [max_eq_left hx, mul_zero]
    exact add_nonneg (mul_nonneg hL (le_max_left 0 _)) (mul_nonneg hR (le_max_left 0 _))

private theorem loss_chord
    (row : Piece) {x : Nat} (hl : row.lo ≤ x) (hr : x ≤ row.hi)
    (hW : ∀ x, x ≤ row.hi → (weight row x : ℤ) =
      (row.s : ℤ) * agreement - (row.c : ℤ) * x) :
    let bk := bank row
    let loss := fun x => cofactorLossSum bk.L mLo (bk.D-4) (bk.w-2) (bk.u-1) 4 2 (weight row x) x
    ((row.hi : ℤ)-row.lo) * loss x ≤
      ((row.hi : ℤ)-x) * loss row.lo + ((x : ℤ)-row.lo) * loss row.hi := by
  set C : ℤ := (((((bank row).w - 2) + 1 -
      min ((bank row).u - 1) (((bank row).w - 2) / 2)) *
        (min ((bank row).u - 1) (((bank row).w - 2) / 2) + 1) : Nat) : ℤ)
  set k : Nat := (bank row).D - 4
  set const : Nat → ℤ := fun q => ((b7014 + mLo : Nat) : ℤ) * (q : ℤ) -
    (row.s : ℤ) * agreement + ((6 : ℤ) - (bank row).L) * mLo
  set loss : Nat → ℤ := fun y => C *
    ∑ q ∈ Finset.range (k + 1), max 0 (((row.c : ℤ)+1) * y + const q)
  have hEq (y : Nat) (hy : y ≤ row.hi) :
      cofactorLossSum (bank row).L mLo ((bank row).D-4) ((bank row).w-2)
        ((bank row).u-1) 4 2 (weight row y) y = loss y := by
    rw [← cofactorLossDirect_eq_sum]
    unfold cofactorLossDirect
    dsimp only [loss]
    rw [hW y hy]
    apply congrArg (fun z : ℤ => C * z)
    refine Finset.sum_congr rfl fun q _ => congrArg (max (0 : ℤ)) ?_
    unfold const
    push_cast
    ring
  dsimp only
  rw [hEq x hr, hEq row.lo (le_trans hl hr), hEq row.hi le_rfl]
  dsimp only [loss]
  rw [mul_left_comm _ C, mul_left_comm _ C, mul_left_comm _ C, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by dsimp only [C]; positivity)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ =>
    max_affine_chord (by exact_mod_cast hl) (by exact_mod_cast hr) ((row.c : ℤ)+1) (const q)

theorem margin_positive_of_endpoints
    (kind : Pricing) (row : Piece) (beta a x : Nat)
    (hl : row.lo ≤ x) (hr : x ≤ row.hi) (hWpos : 0 < weight row row.hi)
    (hml : 0 < margin kind row beta a row.lo) (hmr : 0 < margin kind row beta a row.hi) :
    0 < margin kind row beta a x := by
  by_cases same : row.lo = row.hi
  · have hx : x = row.lo := by omega
    simpa [hx] using hml
  have hW : ∀ y, y ≤ row.hi → (weight row y : ℤ) =
      (row.s : ℤ) * agreement - (row.c : ℤ) * y := by
    intro y hy
    have h := Nat.mul_le_mul_left row.c hy
    unfold weight at *
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  obtain hLoss := loss_chord row hl hr hW
  dsimp only at hLoss
  have hPrice : ((row.hi : ℤ)-row.lo) * price kind row beta a x ≤
      ((row.hi : ℤ)-x) * price kind row beta a row.lo +
        ((x : ℤ)-row.lo) * price kind row beta a row.hi := by
    have hCast (y : Nat) : ((y-priceShift kind : Nat) : ℤ) =
        max 0 ((y : ℤ)-priceShift kind) := by omega
    have hEq (y : Nat) : price kind row beta a y = price kind row beta a 0 +
        (beta : ℤ) * max 0 ((y : ℤ)-priceShift kind) := by
      simp only [price]
      rw [hCast y]
      simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero]
    rw [hEq x, hEq row.lo, hEq row.hi]
    have h := mul_le_mul_of_nonneg_left
      (max_affine_chord (show (row.lo : ℤ) ≤ x by exact_mod_cast hl)
        (show (x : ℤ) ≤ row.hi by exact_mod_cast hr) 1 (-(priceShift kind : ℤ)))
      (show (0 : ℤ) ≤ beta by positivity)
    simp only [one_mul, ← sub_eq_add_neg] at h
    nlinarith only [h]
  have hNum : ((row.hi : ℤ)-row.lo) * numerator row a x ≥
      ((row.hi : ℤ)-x) * numerator row a row.lo +
        ((x : ℤ)-row.lo) * numerator row a row.hi := by
    set bk := bank row
    set loss := fun x => cofactorLossSum bk.L mLo (bk.D-4) (bk.w-2) (bk.u-1) 4 2 (weight row x) x
    let yR : ℤ := (stats row).1.1
    let pR : ℤ := (stats row).2.1
    let A1 : ℤ := ((bk.A + 1 : Nat) : ℤ)
    let A2 : ℤ := ((bk.A + 1 - a : Nat) : ℤ)
    let m : ℤ := -A1 * row.c * yR + A2 * pR * ((row.c : ℤ)+1)
    let c : ℤ := numerator row a 0 + A2*loss 0
    have hEq (y : Nat) (hy : y ≤ row.hi) :
        numerator row a y = m * y + c - A2 * loss y := by
      dsimp only [m,c,A1,A2,loss,yR,pR]
      unfold numerator
      dsimp only
      rw [hW y hy, hW 0 (Nat.zero_le _)]
      simp only [bk, Nat.cast_zero, mul_zero, sub_zero]
      ring
    change ((row.hi : ℤ)-row.lo) * loss x ≤
        ((row.hi : ℤ)-x) * loss row.lo + ((x : ℤ)-row.lo) * loss row.hi at hLoss
    have h := mul_le_mul_of_nonneg_left hLoss
      (show (0 : ℤ) ≤ ((bk.A + 1 - a : Nat) : ℤ) by positivity)
    rw [hEq x hr, hEq row.lo (le_trans hl hr), hEq row.hi le_rfl]
    nlinarith only [h]
  have hChord : ((row.hi : ℤ)-row.lo) * margin kind row beta a x ≥
      ((row.hi : ℤ)-x) * margin kind row beta a row.lo +
        ((x : ℤ)-row.lo) * margin kind row beta a row.hi := by
    unfold margin
    nlinarith only [hPrice,hNum]
  have hLen : (0 : ℤ) < (row.hi : ℤ)-row.lo := by omega
  have hPositive : 0 < ((row.hi : ℤ)-x) * margin kind row beta a row.lo +
        ((x : ℤ)-row.lo) * margin kind row beta a row.hi := by
    have hL : 0 ≤ (row.hi : ℤ)-x := by omega
    have hR : 0 ≤ (x : ℤ)-row.lo := by omega
    by_cases eq : x = row.hi
    · subst eq
      simpa using mul_pos hLen hmr
    · have hL' : 0 < (row.hi : ℤ)-x := by omega
      exact add_pos_of_pos_of_nonneg (mul_pos hL' hml) (mul_nonneg hR hmr.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le hPositive hChord) hLen.le

def weightedPrice (kind : Pricing) (row : Piece) (a x : Nat) : ℤ :=
  (398 - (a : ℤ)) * price kind row row.betaOne 1 x +
    ((a : ℤ)-1) * price kind row row.betaMax 398 x

theorem checked_weighted_margin
    (kind : Pricing) (row : Piece) {heightMax a x : Nat}
    (ha : 1 ≤ a) (ha' : a ≤ 398)
    (hl : row.lo ≤ x) (hr : x ≤ row.hi) (hChecked : checkAtHeight heightMax kind row = true) :
    0 < 397 * numerator row a x - weightedPrice kind row a x := by
  simp only [checkAtHeight, Bool.and_eq_true, decide_eq_true_eq] at hChecked
  obtain ⟨hGuard,hOneL,hOneR,hMaxL,hMaxR⟩ := hChecked
  obtain ⟨_,_,_,_,_,_,_,_,_,hSeed,_,_,_,_,hW,_⟩ := hGuard
  have hOne := margin_positive_of_endpoints kind row row.betaOne 1 x hl hr hW hOneL hOneR
  have hMax := margin_positive_of_endpoints kind row row.betaMax 398 x hl hr hW hMaxL hMaxR
  have hLin : 397 * numerator row a x =
      (398-(a : ℤ)) * numerator row 1 x + ((a : ℤ)-1) * numerator row 398 x := by
    unfold numerator
    dsimp only
    rw [Nat.cast_sub (by omega : a ≤ (bank row).A + 1),
      Nat.cast_sub (by omega : 1 ≤ (bank row).A + 1),
      Nat.cast_sub (by omega : 398 ≤ (bank row).A + 1)]
    ring
  rw [hLin]
  unfold weightedPrice
  have hBudgetOne : 0 ≤ (398 : ℤ)-a := by omega
  have hBudgetMax : 0 ≤ (a : ℤ)-1 := by omega
  have hSum : 0 < (398-(a : ℤ)) * margin kind row row.betaOne 1 x +
      ((a : ℤ)-1) * margin kind row row.betaMax 398 x := by
    by_cases h : a = 398
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hBudgetOne hOne.le)
        (mul_pos (by omega) hMax)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by omega) hOne)
        (mul_nonneg hBudgetMax hMax.le)
  unfold margin at hSum
  linarith only [hSum]

theorem coverAtHeight_weighted_margin
    {kind : Pricing} {rows : List Piece} {heightMax lo hi x a : Nat}
    (hCover : coverAtHeight heightMax kind lo hi rows = true)
    (hx : lo ≤ x) (hx' : x ≤ hi) (ha : 1 ≤ a) (ha' : a ≤ 398) :
    ∃ row ∈ rows, checkAtHeight heightMax kind row = true ∧
      row.lo ≤ x ∧ x ≤ row.hi ∧ 0 < 397 * numerator row a x - weightedPrice kind row a x := by
  obtain ⟨row,hrow,hCheck,hlo,hhi⟩ := coverAtHeight_has_checked hCover hx hx'
  exact ⟨row,hrow,hCheck,hlo,hhi,checked_weighted_margin kind row ha ha' hlo hhi hCheck⟩

#print axioms margin_positive_of_endpoints
#print axioms checked_weighted_margin
#print axioms coverAtHeight_weighted_margin

end Koala7000.Anchor25QCert.BranchAnchorD4
