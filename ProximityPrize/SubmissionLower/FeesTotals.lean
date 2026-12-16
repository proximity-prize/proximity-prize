import ProximityPrize.SubmissionLower.FeesDef
/- Exact evaluation of both truncated pole charges by summing the inner intervals. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

/-- Six times the sum of (x+i)(y+d*i), for i from zero through n-1. -/
private def quad (n x y d : ℕ) : ℕ :=
  6*n*x*y + 3*(x*d+y)*n*(n-1) + d*n*(n-1)*(2*n-1)

private theorem quad_sum (n x y d : ℕ) :
    6 * (∑ i ∈ range n, (x+i)*(y+d*i)) = quad n x y d := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold quad
    cases n with
    | zero => simp; ring
    | succ m =>
      rw [show 2 * (m+1) - 1 = 2*m+1 by omega,
          show 2 * (m+1+1) - 1 = 2*m+3 by omega]
      simp only [Nat.add_sub_cancel]
      ring

private theorem lin_sum (n x : ℕ) :
    6 * (∑ i ∈ range n, (x+i)) = quad n x 1 0 := by
  simpa using quad_sum n x 1 0

private theorem interval (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc a b, f i = ∑ j ∈ range (b+1-a), f (a+j) := by
  have e : Icc a b = Ico a (b+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [e, sum_Ico_eq_sum_range]

private theorem tail_sum (r d : ℕ) (h : d ≤ r) :
    (∑ i ∈ range r, 2*(d-i)) = d*(d+1) := by
  rw [show r = d+(r-d) by omega, sum_range_add]
  have z : (∑ i ∈ range (r-d), 2*(d-(d+i))) = 0 := by
    apply sum_eq_zero
    intro i _
    omega
  rw [z, add_zero, ← sum_range_reflect (fun i => 2*(d-i)) d]
  have eq : (∑ i ∈ range d, 2*(d-(d-1-i))) = ∑ i ∈ range d, 2*(1+i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    omega
  rw [eq]
  have v := lin_sum d 1
  rw [← mul_sum]
  unfold quad at v
  cases d with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, mul_zero, zero_mul, zero_add, add_zero, mul_one] at v
    apply Nat.mul_left_cancel (n:=3) (by decide)
    rw [show 3 * (2 * (∑ i ∈ range (n+1), (1+i))) =
      6 * (∑ i ∈ range (n+1), (1+i)) by ring, v]
    ring

private theorem full_inner (C k c i : ℕ) (hC : 6789 ≤ C) (hk : k ≤ 2258)
    (hc : c ≤ min k (2258-k)) (hi : i < 6790-k) :
    (∑ n ∈ Icc (k+i) (6789+C-i),
      (9047-(k+i) + 2*(c+(n-(6789+C-(k+i)))-min k 1129))) =
    (2258+(6790-k-1-i)) * ((C+2-(6790-k))+2*(6790-k-1-i)) +
      (k-min k 1129+c)*(1+(k-min k 1129+c)) := by
  let m := min k 1129
  let d := k-m+c
  let r := 6789+C-i+1-(k+i)
  have hm : c ≤ m := by unfold m; omega
  have hdr : d ≤ r := by unfold d r m; omega
  have e : (∑ n ∈ Icc (k+i) (6789+C-i),
      (9047-(k+i) + 2*(c+(n-(6789+C-(k+i)))-min k 1129))) =
      ∑ t ∈ range r, (9047-(k+i) + 2*(d-t)) := by
    rw [interval, ← sum_range_reflect _ r]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    unfold d r m at *
    omega
  rw [e, sum_add_distrib, tail_sum r d hdr, sum_const_nat (fun _ _ => rfl), card_range]
  have h1 : 9047-(k+i) = 2258+(6790-k-1-i) := by omega
  have h2 : r = C+2-(6790-k)+2*(6790-k-1-i) := by unfold r; omega
  rw [h1, h2]
  change _ = _ + d*(1+d)
  ring

private def fullRow (C k : ℕ) :=
  let n := min k (2258-k)+1
  let r := 6790-k
  let D := k-min k 1129
  n*quad r 2258 (C+2-r) 2 + r*quad n D (1+D) 1

private theorem full_row (C k : ℕ) (hC : 6789 ≤ C) (hk : k ≤ 2258) :
    6 * (∑ c ∈ range (min k (2258-k) + 1),
    ∑ i ∈ range (6790-k), ∑ n ∈ Icc (k+i) (6789+C-i),
      (9047-(k+i) + 2*(c+(n-(6789+C-(k+i)))-min k 1129))) =
      fullRow C k := by
  let N := min k (2258-k)+1
  let r := 6790-k
  let D := k-min k 1129
  let P (i : ℕ) := (2258+i)*(C+2-r+2*i)
  let Q (c : ℕ) := (D+c)*(1+D+1*c)
  have hi (c : ℕ) (hc : c ∈ range N) :
      (∑ i ∈ range (6790-k), ∑ n ∈ Icc (k+i) (6789+C-i),
        (9047-(k+i) + 2*(c+(n-(6789+C-(k+i)))-min k 1129))) =
      (∑ i ∈ range r, P i) + r*Q c := by
    have hcst : (∑ _i ∈ range r, Q c) = r*Q c := by
      rw [sum_const_nat (fun _ _ => rfl), card_range]
    rw [← sum_range_reflect P r, ← hcst, ← sum_add_distrib]
    apply sum_congr rfl
    intro i h
    have hc' := mem_range.mp hc
    rw [full_inner C k c i hC hk (by unfold N at hc'; omega) (mem_range.mp h)]
    simp only [P, Q, D, r, one_mul, add_assoc]
  have e := sum_congr (s₁:=range N) rfl hi
  rw [e, sum_add_distrib, sum_const_nat (fun _ _ => rfl), card_range, ← mul_sum]
  have p : 6 * (∑ i ∈ range r, P i) = quad r 2258 (C+2-r) 2 := quad_sum ..
  have q : 6 * (∑ c ∈ range N, Q c) = quad N D (1+D) 1 := quad_sum ..
  change _ = N*quad r 2258 (C+2-r) 2 + r*quad N D (1+D) 1
  rw [← p, ← q]
  ring

private def trimRow (C k : ℕ) :=
  let n := min k (2258-k)+1
  let h := min 6789 (10480-2*k)
  let l := 6789-h
  let a := h+1-k
  2*(C+1)*(l*quad n k 1 0 + n*quad l 0 1 0) + n*quad l a (1+a) 1

private theorem trim_inner (C k c h : ℕ) (hk : k ≤ h) (hh : h ≤ 6789) :
    12 * (∑ q ∈ Icc (h+1) 6789, ((C+1)*(k+c+6789-q)+(q-k)*(q-k+1)/2)) =
      2*(C+1)*(6*(6789-h)*(k+c) + quad (6789-h) 0 1 0) +
        quad (6789-h) (h+1-k) (1+(h+1-k)) 1 := by
  let l := 6789-h
  let a := h+1-k
  have lin : 6 * (∑ i ∈ range l, (k+c+6789-(h+1+i))) =
      6*l*(k+c) + quad l 0 1 0 := by
    have eq : (∑ i ∈ range l, (k+c+6789-(h+1+i))) =
        ∑ i ∈ range l, ((k+c)+(0+i)) := by
      rw [← sum_range_reflect (fun i => k+c+6789-(h+1+i)) l]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold l at *
      omega
    rw [eq, sum_add_distrib, sum_const_nat (fun _ _ => rfl), card_range, ← lin_sum]
    ring
  have sq : 12 * (∑ i ∈ range l, (h+1+i-k)*(h+1+i-k+1)/2) =
      quad l a (1+a) 1 := by
    rw [← quad_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    have v := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (h+1+i-k))
    rw [show 12 = 6*2 by decide, mul_assoc 6 2, v, show h+1+i-k = a+i by unfold a; omega]
    ring
  rw [interval, show 6789 + 1 - (h + 1) = l by unfold l; omega,
    sum_add_distrib, ← mul_sum, mul_add, sq]
  change _ = 2*(C+1)*(6*l*(k+c)+quad l 0 1 0) + quad l a (1+a) 1
  rw [← lin]
  ring

private theorem trim_row (C k : ℕ) (hk : k ≤ 2258) :
    12 * (∑ c ∈ range (min k (2258-k) + 1),
    ∑ q ∈ Icc (min 6789 (10480-2*k)+1) 6789,
      ((C+1)*(k+c+6789-q)+(q-k)*(q-k+1)/2)) = trimRow C k := by
  let N := min k (2258-k)+1
  let h := min 6789 (10480-2*k)
  let l := 6789-h
  let a := h+1-k
  have e (c : ℕ) (_ : c ∈ range N) :
      12 * (∑ q ∈ Icc (h+1) 6789, ((C+1)*(k+c+6789-q)+(q-k)*(q-k+1)/2)) =
        2*(C+1)*(6*l*(k+c) + quad l 0 1 0) + quad l a (1+a) 1 :=
    trim_inner C k c h (by unfold h; omega) (by unfold h; omega)
  rw [mul_sum, sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
  have hcst (x : ℕ) : (∑ _ ∈ range N, x) = N*x := by
    rw [sum_const_nat (fun _ _ => rfl), card_range]
  rw [hcst, hcst]
  change _ = 2*(C+1)*(l*quad N k 1 0 + N*quad l 0 1 0) + N*quad l a (1+a) 1
  rw [← lin_sum N k]
  ring

private def block (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block f n + f n

private theorem block_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n, f k) = block f n := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [sum_range_succ, ih, block]

private theorem full_total (C : ℕ) (hC : 6789 ≤ C) :
    6 * fullSum C = block (fullRow C) 2259 := by
  rw [fullSum, mul_sum, ← block_sum]
  apply sum_congr rfl
  intro k hk
  exact full_row C k hC (by have := mem_range.mp hk; omega)

private theorem trim_total (C : ℕ) :
    12 * trimSum C = block (trimRow C) 2259 := by
  rw [trimSum, mul_sum, ← block_sum]
  apply sum_congr rfl
  intro k hk
  exact trim_row C k (by have := mem_range.mp hk; omega)

set_option maxHeartbeats 9000000 in
private theorem closed (C : ℕ) (hC : C = 10297 ∨ C = 14433) :
    2 * block (fullRow C) 2259 = 12 * poleFee C + block (trimRow C) 2259 := by
  rcases hC with rfl | rfl <;> decide +kernel

theorem totals (C : ℕ) (hC : C = 10297 ∨ C = 14433) :
    fullSum C = poleFee C + trimSum C := by
  have h := closed C hC
  rw [← full_total C (by omega), ← trim_total] at h
  omega

end Koala6971.TrimBank.Window2421.Fees
