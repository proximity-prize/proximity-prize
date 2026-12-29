import ProximityPrize.SubmissionLower.Debit
import ProximityPrize.SubmissionLower.HingeGross
-- Window evaluation adapted from submissions 25130d0c and f58a7b44.
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}
variable {D : Window} {foreign : Bool} {L : List Window}
namespace Quick
private theorem fAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fSub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem fMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem fBle_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬(Nat.ble a b = true) := by rw [h]; decide
  rw [Nat.ble_eq] at hne; omega

private def fMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a
private def fMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private def plusNFast (x y : PairN) : PairN := (Nat.add x.1 y.1, Nat.add x.2 y.2)
private def flipNFast (x : PairN) : PairN := (x.2, x.1)

private theorem amt_plusNFast (x y : PairN) : amt (plusNFast x y) = amt x + amt y := by
  unfold amt plusNFast; dsimp only; simp only [fAdd_eq]; push_cast; ring

private theorem amt_flipNFast (x : PairN) : amt (flipNFast x) = -amt x := by
  unfold amt flipNFast; dsimp only; ring

private def seriesFast (n : ℕ) (f : ℕ → PairN) : PairN :=
  match n with
  | 0 => (0, 0)
  | 1 => f 0
  | 2 => plusNFast (f 0) (f 1)
  | 3 => plusNFast (plusNFast (f 0) (f 1)) (f 2)
  | 4 => plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))
  | 5 => plusNFast (plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))) (f 4)
  | _ =>
    let n1 := Nat.sub n 1
    let n2 := Nat.sub n 2
    let n3 := Nat.sub n 3
    let n4 := Nat.sub n 4
    let p2 := Nat.mul n n1
    let b := Nat.div p2 2
    let p3 := Nat.mul p2 n2
    let c := Nat.div p3 6
    let p4 := Nat.mul p3 n3
    let d := Nat.div p4 24
    let e := Nat.div (Nat.mul p4 n4) 120
    let q0 := f 0
    let q1 := f 1
    let q2 := f 2
    let q3 := f 3
    let q4 := f 4
    let c0p := Nat.add (Nat.add n c) e
    let c0n := Nat.add b d
    let c1p := Nat.add b (Nat.mul 3 d)
    let c1n := Nat.add (Nat.mul 2 c) (Nat.mul 4 e)
    let c2p := Nat.add c (Nat.mul 6 e)
    let c2n := Nat.mul 3 d
    let c3n := Nat.mul 4 e
    let pos := Nat.add (Nat.add (Nat.add (Nat.mul c0p q0.1) (Nat.mul c0n q0.2))
                                (Nat.add (Nat.mul c1p q1.1) (Nat.mul c1n q1.2)))
               (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2.1) (Nat.mul c2n q2.2))
                                 (Nat.add (Nat.mul d q3.1) (Nat.mul c3n q3.2)))
                        (Nat.mul e q4.1))
    let neg := Nat.add (Nat.add (Nat.add (Nat.mul c0p q0.2) (Nat.mul c0n q0.1))
                                (Nat.add (Nat.mul c1p q1.2) (Nat.mul c1n q1.1)))
               (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2.2) (Nat.mul c2n q2.1))
                                 (Nat.add (Nat.mul d q3.2) (Nat.mul c3n q3.1)))
                        (Nat.mul e q4.2))
    (pos, neg)

private theorem bin2_eq (n : ℕ) : n * (n - 1) / 2 = bin n 2 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin3_eq (n : ℕ) : n * (n - 1) * (n - 2) / 6 = bin n 3 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin4_eq (n : ℕ) : n * (n - 1) * (n - 2) * (n - 3) / 24 = bin n 4 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin5_eq (n : ℕ) : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 = bin n 5 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring

private theorem amt_seriesFast (n : ℕ) (f : ℕ → PairN) :
    amt (seriesFast n f) = amt (series n f) := by
  match n with
  | 0 => simp [seriesFast, series]
  | 1 =>
    simp only [seriesFast, series, show (1 : ℕ) ≠ 0 by decide, ite_false,
      show bin 1 2 = 0 by decide, show bin 1 3 = 0 by decide,
      show bin 1 4 = 0 by decide, show bin 1 5 = 0 by decide,
      amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 2 =>
    simp only [seriesFast, series, show (2 : ℕ) ≠ 0 by decide, ite_false,
      show bin 2 2 = 1 by decide, show bin 2 3 = 0 by decide,
      show bin 2 4 = 0 by decide, show bin 2 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 3 =>
    simp only [seriesFast, series, show (3 : ℕ) ≠ 0 by decide, ite_false,
      show bin 3 2 = 3 by decide, show bin 3 3 = 1 by decide,
      show bin 3 4 = 0 by decide, show bin 3 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 4 =>
    simp only [seriesFast, series, show (4 : ℕ) ≠ 0 by decide, ite_false,
      show bin 4 2 = 6 by decide, show bin 4 3 = 4 by decide,
      show bin 4 4 = 1 by decide, show bin 4 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 5 =>
    simp only [seriesFast, series, show (5 : ℕ) ≠ 0 by decide, ite_false,
      show bin 5 2 = 10 by decide, show bin 5 3 = 10 by decide,
      show bin 5 4 = 5 by decide, show bin 5 5 = 1 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | m + 6 =>
    unfold seriesFast series
    rw [if_neg (Nat.succ_ne_zero _)]
    dsimp only
    simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq, bin2_eq, bin3_eq, bin4_eq, bin5_eq]
    simp only [amt_plus, amt_times]
    unfold amt
    dsimp only
    push_cast
    ring

private theorem sum_affine_nat (k : ℕ) (x : ℕ → ℕ) (z d : ℤ)
    (hx : ∀ j, j < k → (x j : ℤ) = z + (j : ℤ) * d) :
    2 * ∑ j ∈ range k, x j = k * (x 0 + x (k - 1)) := by
  cases k with
  | zero => simp
  | succ k' =>
    have heven : (k' + 1) * k' / 2 * 2 = (k' + 1) * k' :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (by rw [mul_comm]; exact Nat.even_mul_succ_self k'))
    have hdiv : (((k' + 1) * k' / 2 : ℕ) : ℤ) * 2 = ((k' + 1 : ℕ) : ℤ) * (k' : ℤ) := by
      exact_mod_cast heven
    have hsum : ∑ j ∈ range (k' + 1), (j : ℤ) = (((k' + 1) * k' / 2 : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, Finset.sum_range_id]
      simp [Nat.add_sub_cancel]
    have h1 : (∑ j ∈ range (k' + 1), (x j : ℤ)) = ∑ j ∈ range (k' + 1), (z + (j : ℤ) * d) :=
      sum_congr rfl fun j hj => hx j (mem_range.mp hj)
    have hZ : ((2 * ∑ j ∈ range (k' + 1), x j : ℕ) : ℤ) = (((k' + 1) * (x 0 + x k') : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
      rw [h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← sum_mul, hsum, hx 0 (by omega), hx k' (by omega)]
      rw [Nat.cast_add, Nat.cast_one] at hdiv
      simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      linear_combination d * hdiv
    exact_mod_cast hZ

private def gradeAHalf : ℕ → ℕ
  | 0 => 432 | 1 => 330 | 2 => 336 | 3 => 378 | 4 => 384 | _ => 282

private def gradeBHalf : ℕ → ℕ
  | 0 => 180 | 1 => 223 | 2 => 212 | 3 => 207 | 4 => 196 | _ => 239

private theorem gradeAHalf_eq (r : ℕ) : 2 * gradeAHalf r = gradeA r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 => rfl

private theorem gradeBHalf_eq (r : ℕ) : 2 * gradeBHalf r = gradeB r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 => rfl

private def highSourceFast (a b : ℕ) : PairN :=
  let b2 := Nat.mul b b
  let b3 := Nat.mul b2 b
  let b4 := Nat.mul b2 b2
  (Nat.mul a (Nat.add (Nat.add (Nat.mul 24 b3) (Nat.mul 252 b2)) (Nat.mul 792 b)),
   Nat.add (Nat.add (Nat.mul 11 b4) (Nat.mul 94 b3)) (Nat.mul 132 b2))

private def lowSourceLane (a w b u n r : ℕ) : ℕ :=
  let k := Nat.div (Nat.add n (Nat.sub 5 r)) 6
  if Nat.beq k 0 then 0
  else
    let a0 := Nat.sub a (Nat.mul r b)
    let w0 := Nat.sub w (Nat.mul r u)
    let km1 := Nat.sub k 1
    let aL := Nat.sub a0 (Nat.mul (Nat.mul 6 km1) b)
    let wL := Nat.sub w0 (Nat.mul (Nat.mul 6 km1) u)
    let rem := Nat.mod w0 6
    Nat.mul k (Nat.add (Nat.add (Nat.mul (Nat.add a0 aL) (gradeAHalf rem))
                                (Nat.mul (Nat.add w0 wL) (gradeBHalf rem)))
                       (gradeC rem))

private def sourceSumFast (a w b u n : ℕ) : PairN :=
  let hi := seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))
  let lo := Nat.add (Nat.add (Nat.add (lowSourceLane a w b u n 0) (lowSourceLane a w b u n 1))
                             (Nat.add (lowSourceLane a w b u n 2) (lowSourceLane a w b u n 3)))
                    (Nat.add (lowSourceLane a w b u n 4) (lowSourceLane a w b u n 5))
  (Nat.add hi.1 lo, hi.2)

private theorem lowSourceLane_eq {a w b u n : ℕ} (r : ℕ) (hr : r < 6)
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    (lowSourceLane a w b u n r : ℤ) =
      ∑ j ∈ range (lane n 6 r),
        let ai := a - (r + 6 * j) * b
        let wi := w - (r + 6 * j) * u
        ((ai * gradeA (wi % 6) + wi * gradeB (wi % 6) + gradeC (wi % 6) : ℕ) : ℤ) := by
  unfold lowSourceLane
  dsimp only
  have hk_eq : Nat.div (Nat.add n (Nat.sub 5 r)) 6 = lane n 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane n 6 r with
  | zero => simp
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < n := fun j hj =>
      (lane_lt (by decide : 0 < 6)).mp (by omega)
    let ax : ℕ → ℕ := fun j => a - (r + 6 * j) * b
    let wx : ℕ → ℕ := fun j => w - (r + 6 * j) * u
    have hax : ∀ j, j < k' + 1 → (ax j : ℤ) = ((a : ℤ) - r * b) + (j : ℤ) * (-(6 * (b : ℤ))) := by
      intro j hj
      dsimp only [ax]
      rw [Nat.cast_sub (ha _ (hlt j hj))]; push_cast; ring
    have hwx : ∀ j, j < k' + 1 → (wx j : ℤ) = ((w : ℤ) - r * u) + (j : ℤ) * (-(6 * (u : ℤ))) := by
      intro j hj
      dsimp only [wx]
      rw [Nat.cast_sub (hw _ (hlt j hj))]; push_cast; ring
    have hrem : ∀ j, j < k' + 1 → wx j % 6 = (w - r * u) % 6 := by
      intro j hj
      have h1 : (wx j : ℤ) = ((w - r * u : ℕ) : ℤ) + (6 : ℕ) * (-(j : ℤ) * u) := by
        rw [hwx j hj, Nat.cast_sub (hw r (by have := hlt 0 (by omega); omega))]; push_cast; ring
      rw [lane_mod (m := 6) h1, ← Int.natCast_emod, Int.toNat_natCast]
    have hsa := sum_affine_nat (k' + 1) ax ((a : ℤ) - r * b) (-(6 * (b : ℤ))) hax
    have hsw := sum_affine_nat (k' + 1) wx ((w : ℤ) - r * u) (-(6 * (u : ℤ))) hwx
    have ha0 : ax 0 = a - r * b := by simp [ax]
    have hw0 : wx 0 = w - r * u := by simp [wx]
    have haL : ax k' = a - r * b - 6 * k' * b := by
      dsimp only [ax]; rw [Nat.add_mul, Nat.sub_add_eq]
    have hwL : wx k' = w - r * u - 6 * k' * u := by
      dsimp only [wx]; rw [Nat.add_mul, Nat.sub_add_eq]
    rw [ha0, Nat.add_sub_cancel, haL] at hsa
    rw [hw0, Nat.add_sub_cancel, hwL] at hsw
    have hsum_nat :
        ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
        (k' + 1) * ((a - r * b + (a - r * b - 6 * k' * b)) * gradeAHalf ((w - r * u) % 6) +
                    (w - r * u + (w - r * u - 6 * k' * u)) * gradeBHalf ((w - r * u) % 6) +
                    gradeC ((w - r * u) % 6)) := by
      have hcongr : ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
          ∑ j ∈ range (k' + 1), (ax j * (2 * gradeAHalf ((w - r * u) % 6)) +
                                 wx j * (2 * gradeBHalf ((w - r * u) % 6)) + gradeC ((w - r * u) % 6)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hrem j (mem_range.mp hj), gradeAHalf_eq, gradeBHalf_eq]
      rw [hcongr, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_range, smul_eq_mul]
      have t1 : (∑ j ∈ range (k' + 1), ax j) * (2 * gradeAHalf ((w - r * u) % 6)) =
          (k' + 1) * ((a - r * b + (a - r * b - 6 * k' * b)) * gradeAHalf ((w - r * u) % 6)) := by
        rw [show (∑ j ∈ range (k' + 1), ax j) * (2 * gradeAHalf ((w - r * u) % 6)) =
              (2 * ∑ j ∈ range (k' + 1), ax j) * gradeAHalf ((w - r * u) % 6) by ring, hsa]; ring
      have t2 : (∑ j ∈ range (k' + 1), wx j) * (2 * gradeBHalf ((w - r * u) % 6)) =
          (k' + 1) * ((w - r * u + (w - r * u - 6 * k' * u)) * gradeBHalf ((w - r * u) % 6)) := by
        rw [show (∑ j ∈ range (k' + 1), wx j) * (2 * gradeBHalf ((w - r * u) % 6)) =
              (2 * ∑ j ∈ range (k' + 1), wx j) * gradeBHalf ((w - r * u) % 6) by ring, hsw]; ring
      rw [t1, t2]; ring
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_nat.symm

private theorem amt_sourceSumFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (sourceSumFast a w b u n) = ∑ i ∈ range n, amt (sourceN (a - i * b) (w - i * u)) := by
  unfold sourceSumFast
  dsimp only
  have hFourth : Fourth n (fun i => amt (highSourceFast (a - i * b) (w - i * u))) := by
    apply Fourth.transfer (g := fun i =>
      let A : ℤ := (a : ℤ) - i * b
      let W : ℤ := (w : ℤ) - i * u
      A * (24 * W ^ 3 + 252 * W ^ 2 + 792 * W) - (11 * W ^ 4 + 94 * W ^ 3 + 132 * W ^ 2))
    · intro i _; dsimp only; push_cast; ring
    · intro i hi
      dsimp only [highSourceFast, amt]
      simp only [fAdd_eq, fMul_eq]
      push_cast
      rw [Nat.cast_sub (ha i hi), Nat.cast_sub (hw i hi)]; push_cast; ring
  have hHi : amt (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) =
      ∑ i ∈ range n, amt (highSourceFast (a - i * b) (w - i * u)) := by
    simp only [fSub_eq, fMul_eq]
    rw [amt_seriesFast, amt_series hFourth]
  have hLo : ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
      (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
      (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) =
      ∑ i ∈ range n,
        let ai := a - i * b
        let wi := w - i * u
        ((ai * gradeA (wi % 6) + wi * gradeB (wi % 6) + gradeC (wi % 6) : ℕ) : ℤ) := by
    have hL6 : ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
        (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
        (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) =
        ∑ r ∈ range 6, (lowSourceLane a w b u n r : ℤ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring
    rw [hL6, ← by_lane (by decide : 0 < 6) _ n]
    exact sum_congr rfl fun r hr => lowSourceLane_eq r (mem_range.mp hr) ha hw
  have hsplit : ∀ i, amt (sourceN (a - i * b) (w - i * u)) =
      amt (highSourceFast (a - i * b) (w - i * u)) +
      (((a - i * b) * gradeA ((w - i * u) % 6) + (w - i * u) * gradeB ((w - i * u) % 6) +
        gradeC ((w - i * u) % 6) : ℕ) : ℤ) := by
    intro i; unfold sourceN highSourceFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  have hA : amt (Nat.add (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))).1
      (Nat.add (Nat.add (Nat.add (lowSourceLane a w b u n 0) (lowSourceLane a w b u n 1))
                        (Nat.add (lowSourceLane a w b u n 2) (lowSourceLane a w b u n 3)))
               (Nat.add (lowSourceLane a w b u n 4) (lowSourceLane a w b u n 5))),
      (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))).2) =
      amt (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) +
      ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
        (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
        (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) := by
    unfold amt; dsimp only; simp only [fAdd_eq]; push_cast; ring
  rw [hA, hHi, hLo, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (hsplit i).symm

private def highOneFast (x : ℕ) : PairN :=
  let x2 := Nat.add x 2
  (Nat.mul (Nat.mul (Nat.mul 18 x) (Nat.mul x2 x2)) (Nat.add x 4), 0)

private def highTwoFast (x : ℕ) : PairN :=
  let x2 := Nat.add x 2
  let x2sq := Nat.mul x2 x2
  (Nat.mul (Nat.mul (Nat.mul 9 x) x) x2sq, Nat.mul (Nat.mul 18 x) x2sq)

private def highThreeFast (x : ℕ) : PairN :=
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  (Nat.add (Nat.mul 2 x4) (Nat.mul 72 x),
   Nat.add (Nat.add (Nat.mul 8 x3) (Nat.mul 12 x2)) 54)

private def enterFast (a b p q : ℕ) : ℕ :=
  if Nat.ble (Nat.add q 1) p then
    let d := Nat.sub p q
    Nat.div (Nat.sub (Nat.add (Nat.sub b a) d) 1) d
  else 0

private theorem enterFast_eq (a b p q : ℕ) : enterFast a b p q = enter a b p q := by
  unfold enterFast enter
  cases h : Nat.ble (Nat.add q 1) p
  · have := fBle_false h; simp only [fAdd_eq] at this
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬q < p by omega)]
  · rw [Nat.ble_eq, fAdd_eq] at h
    simp only [↓reduceIte, if_pos (show q < p by omega)]
    rfl

private def leaveFast (a b p q n : ℕ) : ℕ :=
  if Nat.ble (Nat.add p 1) q then
    let d := Nat.sub q p
    fMin n (Nat.div (Nat.sub (Nat.add a d) b) d)
  else if Nat.beq p q && Nat.ble (Nat.add a 1) b then 0 else n

private theorem leaveFast_eq (a b p q n : ℕ) : leaveFast a b p q n = leave a b p q n := by
  unfold leaveFast leave
  cases h1 : Nat.ble (Nat.add p 1) q
  · have hlt := fBle_false h1; simp only [fAdd_eq] at hlt
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬p < q by omega)]
    by_cases h2 : p = q ∧ a < b
    · have hb : (Nat.beq p q && Nat.ble (Nat.add a 1) b) = true := by
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, fAdd_eq]; omega
      rw [if_pos hb, if_pos h2]
    · have hb : ¬((Nat.beq p q && Nat.ble (Nat.add a 1) b) = true) := by
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, fAdd_eq]; omega
      rw [if_neg hb, if_neg h2]
  · rw [Nat.ble_eq, fAdd_eq] at h1
    simp only [↓reduceIte, if_pos (show p < q by omega), fMin_eq]
    rfl

private def clipAt (a b p q lo i : ℕ) : ℕ :=
  let idx := Nat.add lo i
  Nat.sub (Nat.add a (Nat.mul idx p)) (Nat.add b (Nat.mul idx q))

private def clipOneFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highOneFast (clipAt a b p q lo i))
    let k0 := Nat.div (Nat.add len 1) 2
    let k1 := Nat.div len 2
    let m0 := if Nat.beq k0 0 then 0 else Nat.mul k0 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 0) 2))
    let m1 := if Nat.beq k1 0 then 0 else Nat.mul k1 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 1) 2))
    (Nat.add hiP.1 (Nat.add m0 m1), hiP.2)

private def clipTwoFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))
    let k0 := Nat.div (Nat.add len 1) 2
    let k1 := Nat.div len 2
    let m0 :=
      if Nat.beq k0 0 then 0
      else
        let x0 := clipAt a b p q lo 0
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else
          let xL := clipAt a b p q lo (Nat.mul 2 (Nat.sub k0 1))
          Nat.mul (Nat.mul 27 k0) (Nat.add 1 (Nat.add x0 xL))
    let m1 :=
      if Nat.beq k1 0 then 0
      else
        let x0 := clipAt a b p q lo 1
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else
          let xL := clipAt a b p q lo (Nat.add 1 (Nat.mul 2 (Nat.sub k1 1)))
          Nat.mul (Nat.mul 27 k1) (Nat.add 1 (Nat.add x0 xL))
    (Nat.add hiP.1 (Nat.add m0 m1), hiP.2)

private def lowThreeLane (a b p q lo len r : ℕ) : PairN :=
  let k := Nat.div (Nat.add len (Nat.sub 5 r)) 6
  if Nat.beq k 0 then (0, 0)
  else
    let x0 := clipAt a b p q lo r
    let xL := clipAt a b p q lo (Nat.add r (Nat.mul 6 (Nat.sub k 1)))
    let pos := Nat.mul k (coefPlus (Nat.mod x0 6))
    let r3 := Nat.mod x0 3
    let neg := if Nat.beq r3 0 then 0 else Nat.mul (Nat.mul (Nat.mul 16 r3) k) (Nat.add x0 xL)
    (pos, neg)

private def clipThreeFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highThreeFast (clipAt a b p q lo i))
    let l01 := plusNFast (lowThreeLane a b p q lo len 0) (lowThreeLane a b p q lo len 1)
    let l23 := plusNFast (lowThreeLane a b p q lo len 2) (lowThreeLane a b p q lo len 3)
    let l45 := plusNFast (lowThreeLane a b p q lo len 4) (lowThreeLane a b p q lo len 5)
    plusNFast hiP (plusNFast (plusNFast l01 l23) l45)

private theorem clipAt_affine {a b p q n : ℕ} (i : ℕ)
    (hi : i < leave a b p q n - enter a b p q) :
    (clipAt a b p q (enter a b p q) i : ℤ) =
      ((a : ℤ) + (enter a b p q : ℤ) * p - (b + (enter a b p q : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q) := by
  have hc := (clip a b p q (enter a b p q + i) n).mp ⟨by omega, by omega⟩
  unfold clipAt; dsimp only; simp only [fAdd_eq, fSub_eq, fMul_eq]
  rw [Nat.cast_sub hc.2]; push_cast; ring

private theorem amt_clipOneFast (a b p q n : ℕ) :
    amt (clipOneFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjOne (clipAt a b p q (enter a b p q) i)) := by
  unfold clipOneFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highOneFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        18 * y * (y + 2) ^ 2 * (y + 4))
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highOneFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highOneFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLane : ∀ r, r < 2 →
        ((if Nat.beq (lane len 2 r) 0 then 0 else lane len 2 r * (54 * (clipAt a b p q lo r % 2)) : ℕ) : ℤ) =
        ∑ j ∈ range (lane len 2 r), ((54 * (clipAt a b p q lo (r + 2 * j) % 2) : ℕ) : ℤ) := by
      intro r hr
      cases hk : lane len 2 r with
      | zero => simp
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        rw [hbeq, if_neg (by decide)]
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj =>
          (lane_lt (by decide : 0 < 2)).mp (by omega)
        have hmod : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 2 * j) % 2 = clipAt a b p q lo r % 2 := by
          intro j hj
          have h1 : (clipAt a b p q lo (r + 2 * j) : ℤ) =
              (clipAt a b p q lo r : ℤ) + (2 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          rw [lane_mod (m := 2) h1, ← Int.natCast_emod, Int.toNat_natCast]
        have hcongr : ∑ j ∈ range (k' + 1), ((54 * (clipAt a b p q lo (r + 2 * j) % 2) : ℕ) : ℤ) =
            ∑ _j ∈ range (k' + 1), ((54 * (clipAt a b p q lo r % 2) : ℕ) : ℤ) :=
          sum_congr rfl fun j hj => by rw [hmod j (mem_range.mp hj)]
        rw [hcongr, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hl0 : (len + 1) / 2 = lane len 2 0 := by unfold lane; omega
    have hl1 : len / 2 = lane len 2 1 := by unfold lane; omega
    have hModSum : (((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
        (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2))) : ℕ) : ℤ) =
        ∑ i ∈ range len, ((54 * (clipAt a b p q lo i % 2) : ℕ) : ℤ) := by
      rw [← by_lane (by decide : 0 < 2) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1, hLane 0 (by decide), hLane 1 (by decide)]
      simp only [zero_add]
    have hA : amt ((seriesFast len (fun i => highOneFast (clipAt a b p q lo i))).1 +
        ((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
         (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2)))),
        (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))).2) =
        amt (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) +
        (((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
          (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2))) : ℕ) : ℤ) := by
      unfold amt; dsimp only; push_cast; ring
    rw [hA, hHi, hModSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjOne highOneFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_clipTwoFast (a b p q n : ℕ) :
    amt (clipTwoFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjTwo (clipAt a b p q (enter a b p q) i)) := by
  unfold clipTwoFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highTwoFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        9 * y ^ 2 * (y + 2) ^ 2 - 18 * y * (y + 2) ^ 2)
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highTwoFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highTwoFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLane : ∀ r, r < 2 →
        ((if Nat.beq (lane len 2 r) 0 then 0
          else if Nat.beq (clipAt a b p q lo r % 2) 0 then 0
          else 27 * lane len 2 r * (1 + (clipAt a b p q lo r + clipAt a b p q lo (r + 2 * (lane len 2 r - 1)))) : ℕ) : ℤ) =
        ∑ j ∈ range (lane len 2 r), ((27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j)) : ℕ) : ℤ) := by
      intro r hr
      cases hk : lane len 2 r with
      | zero => simp
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        rw [hbeq, if_neg (by decide), Nat.add_sub_cancel]
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj =>
          (lane_lt (by decide : 0 < 2)).mp (by omega)
        have hmod : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 2 * j) % 2 = clipAt a b p q lo r % 2 := by
          intro j hj
          have h1 : (clipAt a b p q lo (r + 2 * j) : ℤ) =
              (clipAt a b p q lo r : ℤ) + (2 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          rw [lane_mod (m := 2) h1, ← Int.natCast_emod, Int.toNat_natCast]
        have hrem2 : clipAt a b p q lo r % 2 = 0 ∨ clipAt a b p q lo r % 2 = 1 := by omega
        rcases hrem2 with hm0 | hm1
        · rw [hm0, show Nat.beq 0 0 = true from rfl, if_pos rfl]
          have hcongr : ∑ j ∈ range (k' + 1), ((27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j)) : ℕ) : ℤ) = 0 := by
            refine sum_eq_zero fun j hj => ?_; rw [hmod j (mem_range.mp hj), hm0]; simp
          rw [hcongr]; rfl
        · rw [hm1, show Nat.beq 1 0 = false from rfl, if_neg (by decide)]
          let vx : ℕ → ℕ := fun j => clipAt a b p q lo (r + 2 * j)
          have hvx : ∀ j, j < k' + 1 → (vx j : ℤ) = (clipAt a b p q lo r : ℤ) + (j : ℤ) * (2 * ((p : ℤ) - q)) := by
            intro j hj; dsimp only [vx]
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          have hsa := sum_affine_nat (k' + 1) vx (clipAt a b p q lo r : ℤ) (2 * ((p : ℤ) - q)) hvx
          have hv0 : vx 0 = clipAt a b p q lo r := by simp [vx]
          have hvL : vx k' = clipAt a b p q lo (r + 2 * k') := rfl
          rw [hv0, Nat.add_sub_cancel, hvL] at hsa
          have hsum_nat :
              ∑ j ∈ range (k' + 1), (27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j))) =
              27 * (k' + 1) * (1 + (clipAt a b p q lo r + clipAt a b p q lo (r + 2 * k'))) := by
            have hcongr : ∑ j ∈ range (k' + 1), (27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j))) =
                ∑ j ∈ range (k' + 1), (27 + 27 * (2 * vx j)) := by
              refine sum_congr rfl fun j hj => ?_
              rw [hmod j (mem_range.mp hj), hm1]; dsimp only [vx]; ring
            rw [hcongr, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, ← mul_sum, hsa]; ring
          rw [← Nat.cast_sum]; exact_mod_cast hsum_nat.symm
    have hl0 : (len + 1) / 2 = lane len 2 0 := by unfold lane; omega
    have hl1 : len / 2 = lane len 2 1 := by unfold lane; omega
    have hModSum : (((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
          else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
        (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
          else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1))))) : ℕ) : ℤ) =
        ∑ i ∈ range len, ((27 * (clipAt a b p q lo i % 2) * (1 + 2 * clipAt a b p q lo i) : ℕ) : ℤ) := by
      rw [← by_lane (by decide : 0 < 2) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1]
      have h0z : 0 + 2 * (lane len 2 0 - 1) = 2 * (lane len 2 0 - 1) := zero_add _
      have hL0 := hLane 0 (by decide)
      rw [h0z] at hL0
      rw [hL0, hLane 1 (by decide)]
      simp only [zero_add]
    have hA : amt ((seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))).1 +
        ((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
            else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
         (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
            else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1)))))),
        (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))).2) =
        amt (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) +
        (((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
            else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
          (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
            else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1))))) : ℕ) : ℤ) := by
      unfold amt; dsimp only; push_cast; ring
    rw [hA, hHi, hModSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjTwo highTwoFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_lowThreeLane (a b p q n r : ℕ) (hr : r < 6) :
    amt (lowThreeLane a b p q (enter a b p q) (leave a b p q n - enter a b p q) r) =
      ∑ j ∈ range (lane (leave a b p q n - enter a b p q) 6 r),
        ((coefPlus (clipAt a b p q (enter a b p q) (r + 6 * j) % 6) : ℤ) -
         ((32 * (clipAt a b p q (enter a b p q) (r + 6 * j) % 3) * clipAt a b p q (enter a b p q) (r + 6 * j) : ℕ) : ℤ)) := by
  set lo := enter a b p q
  set len := leave a b p q n - enter a b p q
  unfold lowThreeLane
  dsimp only
  have hk_eq : Nat.div (Nat.add len (Nat.sub 5 r)) 6 = lane len 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane len 6 r with
  | zero => simp [amt]
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < len := fun j hj =>
      (lane_lt (by decide : 0 < 6)).mp (by omega)
    have hmod6 : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 6 * j) % 6 = clipAt a b p q lo r % 6 := by
      intro j hj
      have h1 : (clipAt a b p q lo (r + 6 * j) : ℤ) =
          (clipAt a b p q lo r : ℤ) + (6 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
        rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
        push_cast; ring
      rw [lane_mod (m := 6) h1, ← Int.natCast_emod, Int.toNat_natCast]
    have hmod3 : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 6 * j) % 3 = clipAt a b p q lo r % 3 := by
      intro j hj
      have h1 : (clipAt a b p q lo (r + 6 * j) : ℤ) =
          (clipAt a b p q lo r : ℤ) + (3 : ℕ) * (2 * ((j : ℤ) * ((p : ℤ) - q))) := by
        rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
        push_cast; ring
      rw [lane_mod (m := 3) h1, ← Int.natCast_emod, Int.toNat_natCast]
    let vx : ℕ → ℕ := fun j => clipAt a b p q lo (r + 6 * j)
    have hvx : ∀ j, j < k' + 1 → (vx j : ℤ) = (clipAt a b p q lo r : ℤ) + (j : ℤ) * (6 * ((p : ℤ) - q)) := by
      intro j hj; dsimp only [vx]
      rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
      push_cast; ring
    have hsa := sum_affine_nat (k' + 1) vx (clipAt a b p q lo r : ℤ) (6 * ((p : ℤ) - q)) hvx
    have hv0 : vx 0 = clipAt a b p q lo r := by simp [vx]
    have hvL : vx k' = clipAt a b p q lo (r + 6 * k') := rfl
    rw [hv0, Nat.add_sub_cancel, hvL] at hsa
    have hPos : (((k' + 1) * coefPlus (clipAt a b p q lo r % 6) : ℕ) : ℤ) =
        ∑ j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo (r + 6 * j) % 6) : ℤ) := by
      have hc : ∑ j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo (r + 6 * j) % 6) : ℤ) =
          ∑ _j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo r % 6) : ℤ) :=
        sum_congr rfl fun j hj => by rw [hmod6 j (mem_range.mp hj)]
      rw [hc, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hNeg : ((if Nat.beq (clipAt a b p q lo r % 3) 0 then 0
          else 16 * (clipAt a b p q lo r % 3) * (k' + 1) * (clipAt a b p q lo r + clipAt a b p q lo (r + 6 * k')) : ℕ) : ℤ) =
        ∑ j ∈ range (k' + 1), ((32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j) : ℕ) : ℤ) := by
      have hcongr : ∑ j ∈ range (k' + 1), (32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j)) =
          16 * (clipAt a b p q lo r % 3) * (k' + 1) * (clipAt a b p q lo r + clipAt a b p q lo (r + 6 * k')) := by
        have h1 : ∑ j ∈ range (k' + 1), (32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j)) =
            16 * (clipAt a b p q lo r % 3) * (2 * ∑ j ∈ range (k' + 1), vx j) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hmod3 j (mem_range.mp hj)]; dsimp only [vx]; ring
        rw [h1, hsa]; ring
      rw [← Nat.cast_sum, hcongr]
      cases h3 : clipAt a b p q lo r % 3 with
      | zero => simp
      | succ m3 =>
        have hne : Nat.beq (m3 + 1) 0 = false := rfl
        rw [hne, if_neg (by decide)]
    rw [sum_sub_distrib, ← hPos, ← hNeg]
    rfl

private theorem amt_clipThreeFast (a b p q n : ℕ) :
    amt (clipThreeFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjThree (clipAt a b p q (enter a b p q) i)) := by
  unfold clipThreeFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, amt_plusNFast]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highThreeFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        2 * y ^ 4 + 72 * y - (8 * y ^ 3 + 12 * y ^ 2 + 54))
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highThreeFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highThreeFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highThreeFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLo : amt (lowThreeLane a b p q lo len 0) + amt (lowThreeLane a b p q lo len 1) +
        (amt (lowThreeLane a b p q lo len 2) + amt (lowThreeLane a b p q lo len 3)) +
        (amt (lowThreeLane a b p q lo len 4) + amt (lowThreeLane a b p q lo len 5)) =
        ∑ i ∈ range len,
          ((coefPlus (clipAt a b p q lo i % 6) : ℤ) -
           ((32 * (clipAt a b p q lo i % 3) * clipAt a b p q lo i : ℕ) : ℤ)) := by
      rw [← by_lane (by decide : 0 < 6) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [lo, len, hi]
      rw [amt_lowThreeLane a b p q n 0 (by decide), amt_lowThreeLane a b p q n 1 (by decide),
          amt_lowThreeLane a b p q n 2 (by decide), amt_lowThreeLane a b p q n 3 (by decide),
          amt_lowThreeLane a b p q n 4 (by decide), amt_lowThreeLane a b p q n 5 (by decide)]
      simp only [zero_add]
      ring
    rw [hHi, hLo, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjThree highThreeFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private def runningFast (a w b u n : ℕ) : PairN :=
  if Nat.beq n 0 then (0, 0)
  else
    let a1 := Nat.add a 1
    plusNFast
      (plusNFast (sourceSumFast a w b u n) (clipOneFast w a1 b u n))
      (plusNFast (flipNFast (clipTwoFast w (Nat.mul 2 a1) (Nat.mul 2 b) u n))
                 (clipThreeFast w (Nat.mul 3 a1) (Nat.mul 3 b) u n))

private theorem amt_runningFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (runningFast a w b u n) = amt (running a w b u n) := by
  rw [amt_running ha hw]
  unfold runningFast
  cases n with
  | zero => simp [amt]
  | succ m =>
    have hbeq : Nat.beq (m + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    dsimp only
    simp only [amt_plusNFast, amt_flipNFast, fAdd_eq, fMul_eq,
      amt_sourceSumFast ha hw, amt_clipOneFast, amt_clipTwoFast, amt_clipThreeFast]
    have hclip : ∀ (f : ℕ → PairN) (md : ℕ), 0 < md → Regular md f →
        ∀ (a0 b0 p0 q0 : ℕ) (x y : ℕ → ℕ),
        (∀ i, i < m + 1 → x i + (b0 + i * q0) = y i + (a0 + i * p0)) →
        ∑ i ∈ range (leave a0 b0 p0 q0 (m + 1) - enter a0 b0 p0 q0), amt (f (clipAt a0 b0 p0 q0 (enter a0 b0 p0 q0) i)) =
        ∑ i ∈ range (m + 1), amt (adjust f (x i) (y i)) := by
      intro f md hmd hf a0 b0 p0 q0 x y hxy
      rw [← amt_clipped hf hmd hxy]
      unfold clipped; dsimp only
      rw [hf.group hmd (a0 + (enter a0 b0 p0 q0 : ℤ) * p0 - (b0 + (enter a0 b0 p0 q0 : ℤ) * q0)) ((p0 : ℤ) - q0)]
      · rfl
      · intro i hi
        have hc := (clip a0 b0 p0 q0 (enter a0 b0 p0 q0 + i) (m + 1)).mp ⟨by omega, by omega⟩
        rw [Nat.cast_sub hc.2]; push_cast; ring
    have hx1 : ∀ i, i < m + 1 → w - i * u + (a + 1 + i * u) = (a - i * b + 1) + (w + i * b) := by
      intro i hi; have := ha i hi; have := hw i hi; omega
    have hxt (t : ℕ) : ∀ i, i < m + 1 → w - i * u + (t * (a + 1) + i * u) = t * (a - i * b + 1) + (w + i * (t * b)) := by
      intro i hi
      have he := Nat.sub_add_cancel (hw i hi)
      have hf := congrArg (fun v => t * v) (Nat.sub_add_cancel (ha i hi))
      linarith only [he, hf]
    rw [hclip adjOne 2 (by decide) reg_one w (a + 1) b u (fun i => w - i * u) (fun i => a - i * b + 1) hx1,
        hclip adjTwo 2 (by decide) reg_two w (2 * (a + 1)) (2 * b) u (fun i => w - i * u) (fun i => 2 * (a - i * b + 1)) (hxt 2),
        hclip adjThree 6 (by decide) reg_three w (3 * (a + 1)) (3 * b) u (fun i => w - i * u) (fun i => 3 * (a - i * b + 1)) (hxt 3)]
    simp only [rubric, amt_plus, amt_flip, sum_add_distrib, sum_neg_distrib]

private def tailFast (a w b u n : ℕ) : PairN :=
  let m := fMin n (fMin (Nat.div a b) (Nat.div w u))
  runningFast (Nat.sub a b) (Nat.sub w u) b u m

private theorem amt_tailFast (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailFast a w b u n) = amt (tailI a w b u n) := by
  unfold tailFast tailI
  dsimp only
  rw [fMin_eq, fMin_eq, fSub_eq, fSub_eq, fDiv_eq, fDiv_eq]
  apply amt_runningFast
  · intro i hi
    have h1 : i < a / b := lt_of_lt_of_le hi ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : (i + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp h1
    rw [Nat.add_mul, one_mul] at h2; omega
  · intro i hi
    have h1 : i < w / u := lt_of_lt_of_le hi ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (i + 1) * u ≤ w := (Nat.le_div_iff_mul_le hu).mp h1
    rw [Nat.add_mul, one_mul] at h2; omega

private def occFast (a w b u r t z : ℕ) : ℕ :=
  let x :=
    if Nat.beq z 0 then tailFast a w (Nat.add b r) (Nat.add u t) a
    else
      plusNFast (tailFast a w b u z)
                (tailFast (Nat.sub a (Nat.mul z b)) (Nat.sub w (Nat.mul z u))
                          (Nat.add b r) (Nat.add u t) (Nat.sub a z))
  Nat.div (Nat.sub x.1 x.2) 864

private theorem occFast_eq (hb : 0 < b) (hu : 0 < u) (ha : z * b ≤ a) (hw : z * u ≤ w) (r t : ℕ) :
    occFast a w b u r t z = occI a w b u r t z := by
  set xPair : PairN :=
    if Nat.beq z 0 then tailFast a w (Nat.add b r) (Nat.add u t) a
    else plusNFast (tailFast a w b u z)
      (tailFast (Nat.sub a (Nat.mul z b)) (Nat.sub w (Nat.mul z u))
                (Nat.add b r) (Nat.add u t) (Nat.sub a z))
  set yPair : PairN := floorN a w b u r t z
  have he : amt xPair = amt yPair := by
    dsimp only [xPair, yPair]
    cases z with
    | zero =>
      have hbeq : Nat.beq 0 0 = true := rfl
      rw [hbeq, if_pos rfl, fAdd_eq, fAdd_eq, amt_tailFast (by omega) (by omega)]
      simp only [floorN, amt_plus, headI, show (0 : ℕ) ≤ 24 by decide, ↓reduceIte, totalN,
        Nat.zero_mul, Nat.sub_zero]
      change amt (tailI a w (b + r) (u + t) a) = ((0 : ℕ) : ℤ) - (0 : ℕ) + amt (tailI a w (b + r) (u + t) a)
      omega
    | succ z' =>
      have hbeq : Nat.beq (z' + 1) 0 = false := rfl
      rw [hbeq, if_neg (by decide), amt_plusNFast, fSub_eq, fSub_eq, fSub_eq, fMul_eq, fMul_eq, fAdd_eq, fAdd_eq,
          amt_tailFast hb hu, amt_tailFast (by omega) (by omega)]
      simp only [floorN, amt_plus]
      congr 1
      rw [tailI_eq hb hu, headI_eq hb hu, mul_sum]
      exact sum_congr rfl (fun _ _ => (debitI_eq ..).symm)
  have hpos : amt yPair = 864 * occupancy a w b u r t z a :=
    floorN_eq hb hu ha hw r t
  have hXY : (xPair.1 : ℤ) - xPair.2 = (yPair.1 : ℤ) - yPair.2 := he
  have hY0 : (0 : ℤ) ≤ (yPair.1 : ℤ) - yPair.2 := by rw [← amt, hpos]; positivity
  change (xPair.1 - xPair.2) / 864 = (yPair.1 - yPair.2) / 864
  have hsub : xPair.1 - xPair.2 = yPair.1 - yPair.2 := by omega
  rw [hsub]

private def power4Fast (z k n : ℕ) : ℕ :=
  let x := Nat.add z k
  let q := Nat.add (Nat.div z k) 1
  let m0 := fMin n q
  let y := Nat.sub x (Nat.mul m0 k)
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  let x5 := Nat.mul x4 x
  let y2 := Nat.mul y y
  let y3 := Nat.mul y2 y
  let y4 := Nat.mul y2 y2
  let y5 := Nat.mul y4 y
  let k2 := Nat.mul k k
  let k4 := Nat.mul k2 k2
  let pos := Nat.add (Nat.add (Nat.mul 6 x5) (Nat.mul (Nat.mul 10 k2) x3))
                     (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                     (Nat.add (Nat.mul 6 y5) (Nat.mul (Nat.mul 10 k2) y3))
  Nat.div (Nat.sub pos neg) (Nat.mul 30 k)

private theorem power4Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power4Fast z k n = powerI z k n 4 := by
  unfold power4Fast powerI fourthPos fourthNeg
  dsimp only
  rw [if_pos ⟨rfl, hk⟩, fMin_eq]
  simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]
  congr 1; congr 1 <;> ring

private def power34Fast (z k n : ℕ) : ℕ × ℕ :=
  let x := Nat.add z k
  let q := Nat.add (Nat.div z k) 1
  let m0 := fMin n q
  let y := Nat.sub x (Nat.mul m0 k)
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  let x5 := Nat.mul x4 x
  let y2 := Nat.mul y y
  let y3 := Nat.mul y2 y
  let y4 := Nat.mul y2 y2
  let y5 := Nat.mul y4 y
  let k2 := Nat.mul k k
  let k4 := Nat.mul k2 k2
  let p3pos := Nat.add (Nat.add x4 (Nat.mul k2 x2)) (Nat.mul (Nat.mul 2 k) y3)
  let p3neg := Nat.add (Nat.mul (Nat.mul 2 k) x3) (Nat.add y4 (Nat.mul k2 y2))
  let p3 := Nat.div (Nat.sub p3pos p3neg) (Nat.mul 4 k)
  let p4pos := Nat.add (Nat.add (Nat.mul 6 x5) (Nat.mul (Nat.mul 10 k2) x3))
                       (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let p4neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                       (Nat.add (Nat.mul 6 y5) (Nat.mul (Nat.mul 10 k2) y3))
  let p4 := Nat.div (Nat.sub p4pos p4neg) (Nat.mul 30 k)
  (p3, p4)

private theorem power34Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power34Fast z k n = (powerI z k n 3, powerI z k n 4) := by
  unfold power34Fast powerI fourthPos fourthNeg thirdPos thirdNeg
  dsimp only
  rw [if_neg (by omega), if_pos ⟨rfl, hk⟩, if_pos ⟨rfl, hk⟩, fMin_eq]
  simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]
  ext
  · congr 1; congr 1 <;> ring
  · congr 1; congr 1 <;> ring

private def tierFeeFast (u : ℕ) : ℕ :=
  if Nat.ble 15 u && Nat.ble u 98 then
    if Nat.ble 85 u then 6102549800
    else if Nat.ble 51 u then 6186362636
    else if Nat.ble 30 u then 6465145912
    else 7037895592
  else 7696000000

private theorem tierFeeFast_eq (u : ℕ) : tierFeeFast u = tierFee u := by
  unfold tierFeeFast tierFee Trace.price Trace.buffer Trace.pulse vRate
  by_cases h1 : 15 ≤ u ∧ u ≤ 98
  · have hb : (Nat.ble 15 u && Nat.ble u 98) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h1
    rw [if_pos hb, if_pos h1]
    split_ifs <;> simp only [Nat.ble_eq] at * <;> omega
  · have hb : ¬((Nat.ble 15 u && Nat.ble u 98) = true) := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h1
    rw [if_neg hb, if_neg h1]

private structure RowCoverCtx where
  Wr : ℕ
  Wt : ℕ
  Wz : ℕ
  u : ℕ
  vU : ℕ
  v2 : ℕ
  v33 : ℕ
  v20 : ℕ
  v120 : ℕ
  u6 : ℕ
  u12 : ℕ
  u18 : ℕ
  u220v : ℕ
  p2890v : ℕ
  d720 : ℕ
  fTier : ℕ
  zuLong : Bool
  zuShort : Bool
  foreign : Bool
  vMax : ℕ

private def mkRowCoverCtx (W : Trial) (foreign : Bool) (u vMax : ℕ) : RowCoverCtx :=
  let vU := Nat.sub (Nat.mul 2 u) 5
  let n := Nat.mul (Nat.mul W.c (if foreign then Nat.mul 2 u else u)) 1000000000000
  ⟨W.r, W.t, W.z, u, vU, Nat.mul vU vU, Nat.mul 33 vU, Nat.mul 20 vU, Nat.mul 120 vU,
   Nat.mul 6 u, Nat.mul 12 u, Nat.mul 18 u, Nat.mul (Nat.mul 220 u) vU,
   Nat.mul 2890060 vU, Nat.mul 720 n, tierFeeFast u,
   Nat.ble (Nat.mul W.z u) 63000, Nat.ble (Nat.mul W.z u) 3284, foreign, vMax⟩

private def hvFast (c : RowCoverCtx) (b s : ℕ) : ℕ :=
  Nat.mul (Nat.sub (Nat.add (Nat.mul c.v120 b) (Nat.mul c.u18 s)) c.u220v) c.v2

private theorem hvFast_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvFast (mkRowCoverCtx W foreign u vMax) b s = hv b u s := by
  unfold hvFast mkRowCoverCtx hv vRate
  dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private def mvFast (c : RowCoverCtx) (b s a w : ℕ) : ℕ :=
  Nat.mul c.vU
    (Nat.sub
      (Nat.add
        (Nat.mul c.v20 (Nat.add (Nat.mul c.u6 a) (Nat.mul (Nat.mul 6 w) b)))
        (Nat.mul (Nat.mul c.u12 w) s))
      (Nat.mul c.u220v w))

private theorem mvFast_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvFast (mkRowCoverCtx W foreign u vMax) b s a w = mv b u s a w := by
  unfold mvFast mkRowCoverCtx mv vRate
  dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, mul_assoc, mul_left_comm, mul_comm]

private def belowFast (c : RowCoverCtx) (b : ℕ) : Bool :=
  let s := fMax c.v33 (Nat.mul 40 (Nat.sub b 1))
  let m := mvFast c b s b c.u
  Nat.ble (Nat.add (Nat.mul 13815651600 m) 1) c.d720

private theorem belowFast_sound {W : Trial} {foreign : Bool} {u vMax b : ℕ}
    (h : belowFast (mkRowCoverCtx W foreign u vMax) b = true) :
    Below b u b u (prize W foreign u) := by
  unfold belowFast at h
  dsimp only at h
  simp only [Nat.ble_eq, fAdd_eq, fMul_eq, fMax_eq, fSub_eq] at h
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hs : max (mkRowCoverCtx W foreign u vMax).v33 (40 * (b - 1)) = originRate b u := by
    unfold mkRowCoverCtx originRate vRate; rfl
  rw [hu_c, hs, mvFast_eq] at h
  unfold Below fee prize Trial.price
  have hd : (mkRowCoverCtx W foreign u vMax).d720 = 720 * (W.c * (if foreign then 2 * u else u) * 1000000000000) := rfl
  rw [hd] at h
  have hsq : (117540 : ℕ) ^ 2 = 13815651600 := by decide
  rw [hsq]
  omega

private def lightFast (c : RowCoverCtx) (l : ℕ) : Bool :=
  Nat.ble 1 l && Nat.ble 1 c.u &&
  let occ :=
    if c.zuShort && Nat.ble (Nat.mul c.Wz l) 7619 then
      occFast 7619 3284 l c.u c.Wr c.Wt c.Wz
    else
      occFast 7619 3284 l c.u 0 0 0
  Nat.ble (Nat.add (Nat.mul occ 46246) 1) 14722784021793582460

private theorem lightFast_sound {W : Trial} {foreign : Bool} {u vMax l : ℕ}
    (h : lightFast (mkRowCoverCtx W foreign u vMax) l = true) :
    light l u W.r W.t W.z := by
  unfold lightFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq] at h
  obtain ⟨⟨hl, hu⟩, hocc⟩ := h
  change 1 ≤ u at hu
  unfold light
  refine ⟨hl, hu, ?_⟩
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWt : (mkRowCoverCtx W foreign u vMax).Wt = W.t := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hzu : (mkRowCoverCtx W foreign u vMax).zuShort = true ↔ W.z * u ≤ 3284 := by
    simp only [mkRowCoverCtx, Nat.ble_eq, fMul_eq]
  rw [hWr, hWt, hWz, hu_c] at hocc
  split at hocc
  · rename_i hc
    have hc1 : W.z * l ≤ 7619 := hc.2
    have hc2 : W.z * u ≤ 3284 := hzu.mp hc.1
    rw [if_pos ⟨hc1, hc2⟩]
    rw [occFast_eq hl hu hc1 hc2 W.r W.t] at hocc
    omega
  · rename_i hc
    have hnc : ¬(W.z * l ≤ 7619 ∧ W.z * u ≤ 3284) := fun ⟨a1, a2⟩ => hc ⟨hzu.mpr a2, a1⟩
    rw [if_neg hnc]
    rw [occFast_eq hl hu (show 0 * l ≤ 7619 by simp) (show 0 * u ≤ 3284 by simp) 0 0] at hocc
    omega

private def centeredFast (A h2 nh k c z d f κ n : ℕ) : Bool :=
  let g := Nat.add k c
  let q := Nat.add (Nat.mul c f) d
  let f2 := Nat.mul 2 f
  let f2sq := Nat.mul f2 f2
  let f24 := Nat.mul f2sq f2sq
  let b := Nat.div (Nat.mul (power4Fast (Nat.sub (Nat.mul z f2) q) (Nat.mul g f2) n) f)
                   (Nat.mul (Nat.mul nh f24) q)
  if Nat.ble (Nat.add (Nat.add A b) 2) 851201767679781204355 then
    let t := Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 851201767679781204355 A) b) 2) d) (Nat.mul κ f)
    let p34 := power34Fast z g n
    let p := Nat.add (Nat.div (Nat.sub (Nat.mul z p34.1) p34.2) (Nat.mul (Nat.mul 4320 g) h2)) 1
    Nat.ble p t || Nat.ble (Nat.mul (Nat.mul p p) q) (Nat.mul (Nat.mul (Nat.mul 4 b) t) d)
  else false

private theorem centeredFast_sound {A h h2 nh k c z d f κ n : ℕ}
    (hk : 0 < k) (hf : 0 < f) (hh2 : h2 = h * h) (hnh : nh = normI h)
    (hres : centeredFast A h2 nh k c z d f κ n = true) :
    centeredI A h k c z d f κ n := by
  subst hh2 hnh
  unfold centeredFast at hres
  dsimp only at hres
  split at hres
  · rename_i hbud
    rw [Nat.ble_eq, fAdd_eq, fAdd_eq] at hbud
    simp only [Bool.or_eq_true, Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres hbud
    have hgf : 0 < (k + c) * (2 * f) := by positivity
    have hg : 0 < k + c := by omega
    rw [power4Fast_eq hgf] at hbud hres
    rw [power34Fast_eq hg] at hres
    dsimp only at hres
    have hf24 : 2 * f * (2 * f) * (2 * f * (2 * f)) = (2 * f) ^ 4 := by ring
    have hprem_den : 4320 * (k + c) * (h * h) = 6 * 720 * (k + c) * h ^ 2 := by ring
    rw [hf24] at hbud hres
    rw [hprem_den] at hres
    unfold centeredI centerI premI pay budget premiumOK
    dsimp only
    refine ⟨hbud, ?_⟩
    rcases hres with h1 | h2'
    · exact Or.inl h1
    · right; simpa only [sq] using h2'
  · cases hres

private def insideLoop (lhs z n nh f d c tcf : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, e, kec, cfed =>
    let rv := Nat.div (Nat.mul (power4Fast z kec n) f) (Nat.mul nh cfed)
    if Nat.ble lhs (Nat.add (Nat.mul d (Nat.mul e rv)) (Nat.mul (Nat.mul tcf e) (Nat.sub e 1))) then
      insideLoop lhs z n nh f d c tcf rem (Nat.add e 1) (Nat.add kec c) (Nat.add cfed d)
    else false

private theorem insideLoop_sound {b h k c z d f n t : ℕ}
    (hk : 0 < k) :
    ∀ rem e,
      insideLoop (d * (b + 1)) z n (normI h) f d c (t * c * f) rem e (k + e * c) (c * f + e * d) = true →
      ∀ j, j < rem → insideI b h k c z d f n t (e + j) := by
  intro rem
  induction rem with
  | zero => intro e _ j hj; omega
  | succ rem ih =>
    intro e h j hj
    unfold insideLoop at h
    dsimp only at h
    split at h
    · rename_i hcur
      rw [Nat.ble_eq] at hcur
      simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hcur h
      cases j with
      | zero =>
        rw [Nat.add_zero]
        unfold insideI rawI
        have hkc : 0 < k + e * c := by omega
        rw [power4Fast_eq hkc] at hcur
        have hR : t * c * f * e * (e - 1) = t * c * e * (e - 1) * f := by ring
        rw [hR] at hcur
        exact hcur
      | succ j' =>
        have hk1 : k + e * c + c = k + (e + 1) * c := by ring
        have hd1 : c * f + e * d + d = c * f + (e + 1) * d := by ring
        rw [hk1, hd1] at h
        have := ih (e + 1) h j' (by omega)
        rwa [show e + 1 + j' = e + (j' + 1) by omega] at this
    · cases h

private def splitFast (A nh k c z d f κ n m l : ℕ) : Bool :=
  if Nat.ble 1 c && Nat.ble 2 m then
    let kc := Nat.add k c
    let cf := Nat.mul c f
    let cfd := Nat.add cf d
    let p4kc := power4Fast z kc n
    let b := Nat.div (Nat.mul p4kc f) (Nat.mul nh cfd)
    if Nat.ble (Nat.add (Nat.add A b) 2) 851201767679781204355 then
      let t := Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 851201767679781204355 A) b) 2) d) (Nat.mul κ f)
      let lhs := Nat.mul d (Nat.add b 1)
      let tc := Nat.mul t c
      if insideLoop lhs z n nh f d c (Nat.mul tc f) (Nat.sub m 2) 2 (Nat.add k (Nat.mul 2 c)) (Nat.add cf (Nat.mul 2 d)) then
        if Nat.ble m l then
          let gkc := Nat.div p4kc nh
          let gkm := Nat.div (power4Fast z (Nat.add k (Nat.mul m c)) n) nh
          Nat.ble (Nat.mul d (Nat.add gkc 1))
                  (Nat.add (Nat.mul d gkm) (Nat.mul (Nat.mul (Nat.mul tc cfd) m) (Nat.sub m 1)))
        else true
      else false
    else false
  else false

private theorem check_of_forall {p : ℕ → Bool} :
    ∀ n, (∀ i, i < n → p i = true) → check p n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [check, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

private theorem splitFast_sound {A h nh k c z d f κ n m l : ℕ}
    (hk : 0 < k) (hnh : nh = normI h)
    (hres : splitFast A nh k c z d f κ n m l = true) :
    splitI A h k c z d f κ n m l := by
  subst hnh
  unfold splitFast at hres
  dsimp only at hres
  split at hres
  · rename_i hcm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcm
    split at hres
    · rename_i hbud
      simp only [Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hbud
      have hkc : 0 < k + c := by omega
      rw [power4Fast_eq hkc] at hbud
      split at hres
      · rename_i hin
        simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hin
        rw [power4Fast_eq hkc] at hin
        have hinAll := insideLoop_sound hk (m - 2) 2 hin
        unfold splitI rawI pay budget
        dsimp only
        refine ⟨hcm.1, hcm.2, hbud, ?_, ?_⟩
        · apply check_of_forall
          intro i hi
          rw [decide_eq_true_eq]
          have := hinAll i hi
          rwa [Nat.add_comm 2 i] at this
        · intro hml
          have hmlb : Nat.ble m l = true := Nat.ble_eq.mpr hml
          rw [if_pos hmlb, Nat.ble_eq] at hres
          simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres
          have hkm : 0 < k + m * c := by omega
          rw [power4Fast_eq hkc, power4Fast_eq hkm] at hres
          unfold outsideI grossI
          exact hres
      · cases hres
    · cases hres
  · cases hres

private def gateFast (c : RowCoverCtx) (b s k κ eps p q f m L₀ depth j mFactor mRhs : ℕ) : Bool :=
  if Nat.ble 1 b && Nat.ble 1 c.u && Nat.ble (Nat.mul c.Wz b) 144500 && c.zuLong &&
     Nat.ble c.v33 s && Nat.ble (Nat.mul 40 b) (Nat.add s 40) && Nat.ble k κ &&
     Nat.ble (Nat.mul 2890060 q) (Nat.mul p s) then
    let y := mvFast c b s 144503 63003
    if Nat.ble (Nat.mul y mFactor) mRhs then
      let h := hvFast c b s
      if Nat.ble 1 h && Nat.ble 1 k && Nat.ble 1 c.d720 && Nat.ble 1 f then
        let cmv := mvFast c b s c.Wr c.Wt
        let A := occFast 144500 63000 b c.u c.Wr c.Wt c.Wz
        let zArg := Nat.add (Nat.add y eps) (Nat.mul c.Wz cmv)
        let h2 := Nat.mul h h
        let nh := Nat.mul 17280 h2
        if Nat.ble j 2 then
          centeredFast A h2 nh k cmv zArg c.d720 f κ depth
        else
          splitFast A nh k cmv zArg c.d720 f κ depth (Nat.sub j 2) m
      else false
    else false
  else false

private theorem gateFast_sound {W : Trial} {foreign : Bool} {u vMax b s κ eps p q f m L₀ j : ℕ}
    (hq : 0 < q) (hvert : 63003 * q ≤ p * vRate u)
    (hres : gateFast (mkRowCoverCtx W foreign u vMax) b s
              (mvFast (mkRowCoverCtx W foreign u vMax) b s b u) κ eps p q f m L₀
              (Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1) j
              (Nat.mul 117540 (Nat.mul p (Nat.add (Nat.mul 2 (mkRowCoverCtx W foreign u vMax).d720) (Nat.mul κ f))))
              (Nat.mul (Nat.mul (Nat.mul eps eps) f) (Nat.mul (Nat.mul q 2) f)) = true) :
    gateI b u W.r W.t W.z (prize W foreign u) m L₀ s f κ eps p q j := by
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWt : (mkRowCoverCtx W foreign u vMax).Wt = W.t := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W foreign u vMax).d720 = 720 * prize W foreign u := rfl
  unfold gateFast at hres
  dsimp only at hres
  split at hres
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq, mvFast_eq, hu_c, hWz] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hb, hu⟩, hzb⟩, hzu⟩, hs⟩, h40⟩, hkκ⟩, hhoriz⟩ := h1
    have hzu' : W.z * u ≤ 63000 := by
      simpa only [mkRowCoverCtx, Nat.ble_eq, fMul_eq] using hzu
    have hs' : 33 * vRate u ≤ s := by
      simpa only [mkRowCoverCtx, vRate, fMul_eq, fSub_eq] using hs
    have hhoriz' : 144503 * 20 * q ≤ p * s := by omega
    split at hres
    · rename_i hmarg
      rw [Nat.ble_eq] at hmarg
      simp only [fAdd_eq, fMul_eq, mvFast_eq, hd720] at hmarg
      have hmarg' : 117540 * mv b u s 144503 63003 * p * (2 * (720 * prize W foreign u) + κ * f) ≤
          eps ^ 2 * f * (q * 2 * f) := by
        have hL : 117540 * mv b u s 144503 63003 * p * (2 * (720 * prize W foreign u) + κ * f) =
            mv b u s 144503 63003 * (117540 * (p * (2 * (720 * prize W foreign u) + κ * f))) := by ring
        have hR : eps ^ 2 * f * (q * 2 * f) = eps * eps * f * (q * 2 * f) := by ring
        rw [hL, hR]; exact hmarg
      split at hres
      · rename_i hpos
        simp only [Bool.and_eq_true, Nat.ble_eq, hvFast_eq, mvFast_eq, hd720] at hpos
        obtain ⟨⟨⟨hhp, hkp⟩, hdp⟩, hfp⟩ := hpos
        have hocc : occFast 144500 63000 b u W.r W.t W.z = occI 144500 63000 b u W.r W.t W.z :=
          occFast_eq hb hu hzb hzu' W.r W.t
        have hdep : Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1 =
            depthBound 144500 W.r W.z L₀ := rfl
        have hh2 : Nat.mul (hv b u s) (hv b u s) = hv b u s * hv b u s := rfl
        have hnh : Nat.mul 17280 (Nat.mul (hv b u s) (hv b u s)) = normI (hv b u s) := by
          unfold normI; simp only [fMul_eq]; ring
        unfold gateI
        dsimp only
        refine ⟨hb, hu, hzb, hzu', hs', h40, hkκ, hq, hhoriz', hvert, hmarg', ?_⟩
        unfold validI
        refine ⟨hhp, hkp, hdp, hfp, ?_⟩
        rw [hWr, hWt, hWz, hu_c, hd720, hvFast_eq, mvFast_eq, mvFast_eq, mvFast_eq, hdep, hocc] at hres
        by_cases hj : j ≤ 2
        · rw [if_pos hj]
          rw [if_pos (Nat.ble_eq.mpr hj)] at hres
          exact centeredFast_sound hkp hfp hh2 hnh hres
        · rw [if_neg hj]
          have hjb : ¬(Nat.ble j 2 = true) := by rw [Nat.ble_eq]; exact hj
          rw [if_neg hjb] at hres
          exact splitFast_sound hkp hnh hres
      · cases hres
    · cases hres
  · cases hres

private def windowFast (c : RowCoverCtx) (D : Window) (f : ℕ) : Bool :=
  if Nat.ble D.hi 256 && Nat.ble 1 D.eps then
    let kLo := mvFast c D.lo D.left D.lo c.u
    let kHi := mvFast c D.hi D.right D.hi c.u
    let κ := fMax kLo kHi
    let s := fMin D.left D.right
    let p := fMax c.p2890v (Nat.mul 63003 s)
    let q := Nat.mul s c.vU
    if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p c.vU) then
      let depth := Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add D.lo c.Wr)) 1
      let mFactor := Nat.mul 117540 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul κ f)))
      let mRhs := Nat.mul (Nat.mul (Nat.mul D.eps D.eps) f) (Nat.mul (Nat.mul q 2) f)
      gateFast c D.lo D.left kLo κ D.eps p q f D.hi D.lo depth D.first mFactor mRhs &&
      gateFast c D.hi D.right kHi κ D.eps p q f D.hi D.lo depth D.last mFactor mRhs
    else false
  else false

private theorem windowFast_sound {W : Trial} {foreign : Bool} {u vMax f : ℕ} {D : Window}
    (hres : windowFast (mkRowCoverCtx W foreign u vMax) D f = true) :
    windowI D u W.r W.t W.z (prize W foreign u) f := by
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  unfold windowFast at hres
  dsimp only at hres
  rw [hu_c, hWr, hWz] at hres
  split at hres
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    split at hres
    · rename_i h2
      simp only [Bool.and_eq_true, Nat.ble_eq, fMul_eq] at h2
      rw [Bool.and_eq_true] at hres
      have hκ : fMax (mvFast (mkRowCoverCtx W foreign u vMax) D.lo D.left D.lo u)
                     (mvFast (mkRowCoverCtx W foreign u vMax) D.hi D.right D.hi u) =
                max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvFast_eq, mvFast_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRowCoverCtx W foreign u vMax).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * vRate u) (63003 * min D.left D.right) := by
        rw [fMax_eq]; rfl
      have hq : min D.left D.right * (mkRowCoverCtx W foreign u vMax).vU = min D.left D.right * vRate u := rfl
      unfold windowI
      dsimp only
      refine ⟨le_trans h1.1 (by decide), h1.2, ?_, ?_⟩
      · have g1 := gateFast_sound h2.1 h2.2 hres.1
        simpa only [hκ, hs, hp, hq] using g1
      · have g2 := gateFast_sound h2.1 h2.2 hres.2
        simpa only [hκ, hs, hp, hq] using g2
    · cases hres
  · cases hres

private def coverLoop (c : RowCoverCtx) : ℕ → ℕ → List Window → Bool
  | l, _, [] => Nat.ble (Nat.add c.vMax 1) l
  | l, lightAt, D :: L =>
    if Nat.ble D.lo l then
      if c.foreign then
        let ok := if Nat.beq D.first 0 then belowFast c D.hi else windowFast c D 13815651600
        if ok then coverLoop c (Nat.add D.hi 1) 0 L else false
      else
        let hasLight :=
          if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true
          else lightFast c D.lo
        if (Nat.ble D.hi 229 || Nat.ble 230 D.lo) && hasLight then
          if windowFast c D (if Nat.ble D.hi 229 then c.fTier else 7696000000) then
            let nextLight := if Nat.ble 1 lightAt then lightAt else D.lo
            coverLoop c (Nat.add D.hi 1) nextLight L
          else false
        else
          if windowFast c D 13815651600 then
            coverLoop c (Nat.add D.hi 1) lightAt L
          else false
    else false

private theorem coverLoop_sound {W : Trial} {foreign : Bool} {u vMax b : ℕ}
    (hu : 3 ≤ u) :
    ∀ (L : List Window) (l lightAt : ℕ),
      (0 < lightAt → (occupancy 7619 3284 lightAt u W.r W.t W.z 7619 : ℚ) < shortSum) →
      coverLoop (mkRowCoverCtx W foreign u vMax) l lightAt L = true →
      l ≤ b → b ≤ vMax → allowed W foreign u b := by
  intro L
  induction L with
  | nil =>
    intro l lightAt _ h hl hv
    unfold coverLoop at h
    rw [Nat.ble_eq, fAdd_eq] at h
    change vMax + 1 ≤ l at h
    omega
  | cons D L ih =>
    intro l lightAt hLA h hl hv
    unfold coverLoop at h
    dsimp only at h
    split at h
    · rename_i hlo
      rw [Nat.ble_eq] at hlo
      cases foreign with
      | true =>
        have hft : (mkRowCoverCtx W true u vMax).foreign = true := rfl
        rw [hft, if_pos rfl] at h
        split at h
        · split at h
          · rename_i hB
            rcases le_or_gt b D.hi with hle | hgt
            · rw [allowed, if_pos rfl]
              exact Or.inl (Below.sound (lt_of_le_of_lt (fee_mono hle u) (belowFast_sound hB)))
            · exact ih (D.hi + 1) 0 (by intro h0; omega) h hgt hv
          · cases h
        · split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hWs := (windowFast_sound hW).sound hu (hlo.trans hl) hle
              have hsq : ((117540 : ℚ) ^ 2) = ((13815651600 : ℕ) : ℚ) := by norm_num
              rw [allowed, if_pos rfl]
              exact Or.inr (by unfold Plain; rwa [hsq])
            · exact ih (D.hi + 1) 0 (by intro h0; omega) h hgt hv
          · cases h
      | false =>
        have hff : (mkRowCoverCtx W false u vMax).foreign = false := rfl
        rw [hff, if_neg (by decide)] at h
        cases hL : ((Nat.ble D.hi 229 || Nat.ble 230 D.lo) && (if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true else lightFast (mkRowCoverCtx W false u vMax) D.lo))
        · rw [hL, if_neg (by decide)] at h
          split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hWs := (windowFast_sound hW).sound hu (hlo.trans hl) hle
              have hsq : ((117540 : ℚ) ^ 2) = ((13815651600 : ℕ) : ℚ) := by norm_num
              exact Or.inl (by unfold Plain; rwa [hsq])
            · exact ih (D.hi + 1) lightAt hLA h hgt hv
          · cases h
        · rw [hL, if_pos rfl] at h
          rw [Bool.and_eq_true] at hL
          obtain ⟨hband,hL⟩ := hL
          simp only [Bool.or_eq_true, Nat.ble_eq] at hband
          generalize hfee : (if Nat.ble D.hi 229 then (mkRowCoverCtx W false u vMax).fTier else 7696000000) = fee at h
          split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hDb : D.lo ≤ b := hlo.trans hl
              have hWs := (windowFast_sound hW).sound hu hDb hle
              rw [← hfee, show (mkRowCoverCtx W false u vMax).fTier = tierFee u from tierFeeFast_eq u] at hWs
              have hShort : (occupancy 7619 3284 b u W.r W.t W.z 7619 : ℚ) < shortSum := by
                split at hL
                · rename_i hreuse
                  simp only [Bool.and_eq_true, Nat.ble_eq] at hreuse
                  exact lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width (hreuse.2.trans hDb) ..)) (hLA hreuse.1)
                · exact (lightFast_sound hL).sound hDb
              refine Or.inr ⟨hShort, ?_⟩
              rcases hband with htop|hbot
              · simpa only [Nat.ble_eq, if_pos htop, if_pos (hle.trans htop)] using hWs
              · have hgt : ¬ D.hi ≤ 229 := by omega
                have hgt' : ¬ b ≤ 229 := by omega
                simpa only [Nat.ble_eq, if_neg hgt, if_neg hgt', Nat.cast_ofNat] using hWs
            · have hNext : 0 < (if Nat.ble 1 lightAt then lightAt else D.lo) →
                  (occupancy 7619 3284 (if Nat.ble 1 lightAt then lightAt else D.lo) u W.r W.t W.z 7619 : ℚ) < shortSum := by
                by_cases h1 : 1 ≤ lightAt
                · rw [if_pos (Nat.ble_eq.mpr h1)]; exact hLA
                · have h1b : ¬(Nat.ble 1 lightAt = true) := by rw [Nat.ble_eq]; exact h1
                  rw [if_neg h1b]
                  intro _
                  have hreuse : ¬((Nat.ble 1 lightAt && Nat.ble lightAt D.lo) = true) := by
                    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
                  rw [if_neg hreuse] at hL
                  exact (lightFast_sound hL).sound le_rfl
              exact ih (D.hi + 1) _ hNext h hgt hv
          · cases h
    · cases h

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) (l : ℕ) (L : List Window) : Bool :=
  coverLoop (mkRowCoverCtx W foreign u v) l 0 L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b :=
  coverLoop_sound hu L l 0 (by intro h0; omega) h hl hv

def scanHere (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => coverI W false i (limitA W a) (lowerI W false i) L &&
    scanHere W a v (i+1) M

theorem scanHere.sound {M : List (List Window)} (h : scanHere W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [scanHere,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [scanHere,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def scanCap (v : ℕ) (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < weightI foreign i)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanCap v W foreign (i+1) M

theorem scanCap_ok {foreign : Bool} {L : List (List Window)} (h : scanCap v W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u ≤ limitU W v)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanCap,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanCap,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def trimTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && smallProjection W v && scanHere W a v 3 M && scanCap v W true 3 N

theorem trimTest.sound {M N : List (List Window)} (h : trimTest W a v M N = true) :
    Trimmed W a v := by
  simp only [trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu _ hv => small_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤256 at hb
    change u+W.t≤111 at ht
    have hh : u-3 < 109 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu


end Quick
end Aster71.Tests
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t l : ℕ} {W : Trial} {D : Window} {L : List Window}
variable {foreign : Bool}
namespace Quick
def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (111 < weightI foreign i+W.t)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanI W foreign (i+1) M

theorem scan_ok {L : List (List Window)} (h : scanI W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 111)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanI,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanI,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he


open Contact
variable {z n m L₀ s f κ ε p q : ℕ}
def quickMidGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117540*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occFast 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (quickMidGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold quickMidGate;dsimp only;infer_instance

private theorem quickMidGate_sound (hg : quickMidGate b u r t z n m L₀ s f κ ε p q j) :
    midGateI b u r t z n m L₀ s f κ ε p q j := by
  unfold quickMidGate at hg
  dsimp only at hg
  rw [occFast_eq hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 r t] at hg
  exact hg

def quickMidWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 251 ∧ 0 < D.eps ∧
    quickMidGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    quickMidGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (quickMidWindow D u r t z n f) := by
  unfold quickMidWindow;dsimp only;infer_instance

private theorem quickMidWindow_sound (h : quickMidWindow D u r t z n f) :
    midWindowI D u r t z n f :=
  ⟨h.1,h.2.1,quickMidGate_sound h.2.2.1,quickMidGate_sound h.2.2.2⟩

private def checkOne (W : Trial) (u : ℕ) (D : Window) : Bool :=
  if D.first = 2 then
    decide (u ≤ 111) && lightFast (mkRowCoverCtx W false u D.hi) D.lo &&
      decide (quickMidWindow {D with first:=1} u W.r W.t W.z (W.price u) 4495000000)
  else coverI W false u D.hi D.lo [D]

private theorem checkOne_sound (h : checkOne W u D = true)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) : Payable b u W.r W.t W.z (W.price u) := by
  unfold checkOne at h
  split at h
  · rename_i hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    apply priced.sound (D := D) _ hu hl hv
    rw [priced,if_pos hm]
    exact ⟨h.1.1,lightFast_sound h.1.2,quickMidWindow_sound h.2⟩
  · exact Or.inl (covered h hu hl hv)

private def mixedCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => Nat.ble D.lo l && checkOne W u D && mixedCover W u v (Nat.add D.hi 1) L

private theorem mixedCovered (h : mixedCover W u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : Payable b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [mixedCover,decide_eq_true_eq] at h
    omega
  | cons D L ih =>
    simp only [mixedCover,Bool.and_eq_true,Nat.ble_eq] at h
    rcases le_or_gt b D.hi with he|he
    · exact checkOne_sound h.1.2 hu (h.1.1.trans hl) he
    exact ih h.2 he

def pricedCover (W : Trial) (u v l : ℕ) (L : List Window) : Bool :=
  if L.any (fun D => Nat.beq D.first 2) then mixedCover W u v l L
  else coverI W false u v l L

theorem pricedCovered (h : pricedCover W u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : Payable b u W.r W.t W.z (W.price u) := by
  unfold pricedCover at h
  split at h
  · exact mixedCovered h hu hl hv
  · exact Or.inl (covered h hu hl hv)

def scanRated (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => pricedCover W i (limitA W a) (lowerI W false i) L &&
    scanRated W a v (i+1) M

theorem scanRated.sound {M : List (List Window)} (h : scanRated W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Payable b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [scanRated,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [scanRated,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact pricedCovered h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def ratedTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && smallProjection W v && scanRated W a v 3 M && scanCap v W true 3 N

theorem ratedTest.sound {M N : List (List Window)} (h : ratedTest W a v M N = true) :
    Rated W a v := by
  simp only [ratedTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu _ hv => small_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤256 at hb
    change u+W.t≤111 at ht
    have hh : u-3 < 109 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanRated.sound hs hu hu

def taxTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection (shadowTrial W a v) && scanRated W a v 3 M && scanI W true 3 N

theorem taxTest.sound {M N : List (List Window)} (h : taxTest W a v M N = true) :
    Taxed W a v := by
  simp only [taxTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanRated.sound hs hu hu


end Quick
end Aster71.Tests
end
end

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Tests
def r103 (n y : Nat) : List Window :=
  (List.range n).map fun i => let x := y >>> (94*i); ⟨((x >>> 0) % 256),((x >>> 8) % 256),((x >>> 16) % 16384),((x >>> 30) % 16384),((x >>> 44) % 549755813888),((x >>> 83) % 64),((x >>> 89) % 32)⟩
end Aster71.Tests

namespace Aster71
def t103 (n y : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => let x := y >>> (53*i); (x % 2097152, (x >>> 21) % 4294967296)
end Aster71
