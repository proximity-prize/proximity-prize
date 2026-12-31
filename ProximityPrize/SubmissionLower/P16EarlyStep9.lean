import ProximityPrize.SubmissionLower.P17SilverGateGroup
import ProximityPrize.SubmissionLower.P16QuinticRelation

set_option linter.all false
set_option Elab.async false

section UnitTaxRapid
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests

variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}
variable {D : Window} {foreign : Bool} {L : List Window}

private theorem fAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fSub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem fMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def lnU {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
private theorem lnU_eq {α : Type} (x : ℕ) (f : ℕ → α) : lnU x f = f x := by cases x <;> rfl
private def lbU {α : Type} (b : Bool) (f : Bool → α) : α := Bool.casesOn b (f false) (f true)
private theorem lbU_eq {α : Type} (b : Bool) (f : Bool → α) : lbU b f = f b := by cases b <;> rfl
private def lpU {α : Type} (x : PairN) (f : ℕ → ℕ → α) : α :=
  match x with | (a, b) => lnU a fun a => lnU b fun b => f a b
private theorem lpU_eq {α : Type} (x : PairN) (f : ℕ → ℕ → α) : lpU x f = f x.1 x.2 := by
  rcases x with ⟨a, b⟩; simp only [lpU, lnU_eq]

private theorem fBle_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬(Nat.ble a b = true) := by rw [h]; decide
  rw [Nat.ble_eq] at hne; omega

private def fMax (a b : ℕ) : ℕ := lnU a fun a => lnU b fun b => if Nat.ble a b then b else a
private def fMin (a b : ℕ) : ℕ := lnU a fun a => lnU b fun b => if Nat.ble a b then a else b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax; simp only [lnU_eq]
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin; simp only [lnU_eq]
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private def plusNFast (x y : PairN) : PairN := match x, y with | (a, b), (c, d) => (Nat.add a c, Nat.add b d)
private def flipNFast (x : PairN) : PairN := match x with | (a, b) => (b, a)

private theorem amt_plusNFast (x y : PairN) : amt (plusNFast x y) = amt x + amt y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold amt plusNFast; dsimp only; simp only [fAdd_eq]; push_cast; ring

private theorem amt_flipNFast (x : PairN) : amt (flipNFast x) = -amt x := by
  rcases x with ⟨a, b⟩; unfold amt flipNFast; dsimp only; ring

private def seriesFast (n : ℕ) (f : ℕ → PairN) : PairN :=
  match n with
  | 0 => (0, 0)
  | 1 => f 0
  | 2 => plusNFast (f 0) (f 1)
  | 3 => plusNFast (plusNFast (f 0) (f 1)) (f 2)
  | 4 => plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))
  | 5 => plusNFast (plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))) (f 4)
  | _ =>
    lnU (Nat.sub n 1) fun n1 => lnU (Nat.sub n 2) fun n2 =>
    lnU (Nat.sub n 3) fun n3 => lnU (Nat.sub n 4) fun n4 =>
    lnU (Nat.mul n n1) fun p2 => lnU (Nat.div p2 2) fun b =>
    lnU (Nat.mul p2 n2) fun p3 => lnU (Nat.div p3 6) fun c =>
    lnU (Nat.mul p3 n3) fun p4 => lnU (Nat.div p4 24) fun d =>
    lnU (Nat.div (Nat.mul p4 n4) 120) fun e =>
    lpU (f 0) fun q0a q0b => lpU (f 1) fun q1a q1b => lpU (f 2) fun q2a q2b =>
    lpU (f 3) fun q3a q3b => lpU (f 4) fun q4a q4b =>
    lnU (Nat.add (Nat.add n c) e) fun c0p => lnU (Nat.add b d) fun c0n =>
    lnU (Nat.add b (Nat.mul 3 d)) fun c1p => lnU (Nat.add (Nat.mul 2 c) (Nat.mul 4 e)) fun c1n =>
    lnU (Nat.add c (Nat.mul 6 e)) fun c2p => lnU (Nat.mul 3 d) fun c2n =>
    lnU (Nat.mul 4 e) fun c3n =>
    (Nat.add (Nat.add (Nat.add (Nat.mul c0p q0a) (Nat.mul c0n q0b))
                      (Nat.add (Nat.mul c1p q1a) (Nat.mul c1n q1b)))
             (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2a) (Nat.mul c2n q2b))
                               (Nat.add (Nat.mul d q3a) (Nat.mul c3n q3b)))
                      (Nat.mul e q4a)),
     Nat.add (Nat.add (Nat.add (Nat.mul c0p q0b) (Nat.mul c0n q0a))
                      (Nat.add (Nat.mul c1p q1b) (Nat.mul c1n q1a)))
             (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2b) (Nat.mul c2n q2a))
                               (Nat.add (Nat.mul d q3b) (Nat.mul c3n q3a)))
                      (Nat.mul e q4b)))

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
      show bin 1 4 = 0 by decide, show bin 1 5 = 0 by decide, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 2 =>
    simp only [seriesFast, series, show (2 : ℕ) ≠ 0 by decide, ite_false,
      show bin 2 2 = 1 by decide, show bin 2 3 = 0 by decide,
      show bin 2 4 = 0 by decide, show bin 2 5 = 0 by decide, amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 3 =>
    simp only [seriesFast, series, show (3 : ℕ) ≠ 0 by decide, ite_false,
      show bin 3 2 = 3 by decide, show bin 3 3 = 1 by decide,
      show bin 3 4 = 0 by decide, show bin 3 5 = 0 by decide, amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 4 =>
    simp only [seriesFast, series, show (4 : ℕ) ≠ 0 by decide, ite_false,
      show bin 4 2 = 6 by decide, show bin 4 3 = 4 by decide,
      show bin 4 4 = 1 by decide, show bin 4 5 = 0 by decide, amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 5 =>
    simp only [seriesFast, series, show (5 : ℕ) ≠ 0 by decide, ite_false,
      show bin 5 2 = 10 by decide, show bin 5 3 = 10 by decide,
      show bin 5 4 = 5 by decide, show bin 5 5 = 1 by decide, amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | m + 6 =>
    unfold seriesFast series
    rw [if_neg (Nat.succ_ne_zero _)]
    simp only [lnU_eq, lpU_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq, bin2_eq, bin3_eq, bin4_eq, bin5_eq,
      amt_plus, amt_times]
    unfold amt; dsimp only; push_cast; ring

private theorem sum_affine_nat (k : ℕ) (x : ℕ → ℕ) (z d : ℤ)
    (hx : ∀ j, j < k → (x j : ℤ) = z + (j : ℤ) * d) :
    2 * ∑ j ∈ range k, x j = k * (x 0 + x (k - 1)) := by
  cases k with
  | zero => simp
  | succ k' =>
    have heven : (k' + 1) * k' / 2 * 2 = (k' + 1) * k' :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (by rw [mul_comm]; exact Nat.even_mul_succ_self k'))
    have hdiv : (((k' + 1) * k' / 2 : ℕ) : ℤ) * 2 = ((k' + 1 : ℕ) : ℤ) * (k' : ℤ) := by exact_mod_cast heven
    have hsum : ∑ j ∈ range (k' + 1), (j : ℤ) = (((k' + 1) * k' / 2 : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, Finset.sum_range_id]; simp [Nat.add_sub_cancel]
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
  match r with | 0 | 1 | 2 | 3 | 4 => rfl | m + 5 => rfl

private theorem gradeBHalf_eq (r : ℕ) : 2 * gradeBHalf r = gradeB r := by
  match r with | 0 | 1 | 2 | 3 | 4 => rfl | m + 5 => rfl

private def highSourceFast (a b : ℕ) : PairN :=
  lnU b fun b => lnU (Nat.mul b b) fun b2 => lnU (Nat.mul b2 b) fun b3 =>
  (Nat.mul a (Nat.add (Nat.add (Nat.mul 24 b3) (Nat.mul 252 b2)) (Nat.mul 792 b)),
   Nat.add (Nat.add (Nat.mul 11 (Nat.mul b2 b2)) (Nat.mul 94 b3)) (Nat.mul 132 b2))

private def lowSourceLane (a w b u n r : ℕ) : ℕ :=
  lnU (Nat.div (Nat.add n (Nat.sub 5 r)) 6) fun k =>
  if Nat.beq k 0 then 0
  else
    lnU (Nat.sub a (Nat.mul r b)) fun a0 =>
    lnU (Nat.sub w (Nat.mul r u)) fun w0 =>
    lnU (Nat.mul 6 (Nat.sub k 1)) fun s6 =>
    lnU (Nat.mod w0 6) fun rem =>
    Nat.mul k (Nat.add (Nat.add (Nat.mul (Nat.add a0 (Nat.sub a0 (Nat.mul s6 b))) (gradeAHalf rem))
                                (Nat.mul (Nat.add w0 (Nat.sub w0 (Nat.mul s6 u))) (gradeBHalf rem)))
                       (gradeC rem))

private def sourceSumFast (a w b u n : ℕ) : PairN :=
  lpU (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) fun h1 h2 =>
  (Nat.add h1 (Nat.add (Nat.add (Nat.add (lowSourceLane a w b u n 0) (lowSourceLane a w b u n 1))
                                (Nat.add (lowSourceLane a w b u n 2) (lowSourceLane a w b u n 3)))
                       (Nat.add (lowSourceLane a w b u n 4) (lowSourceLane a w b u n 5))), h2)

private theorem lowSourceLane_eq {a w b u n : ℕ} (r : ℕ) (hr : r < 6)
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    (lowSourceLane a w b u n r : ℤ) =
      ∑ j ∈ range (lane n 6 r),
        let ai := a - (r + 6 * j) * b
        let wi := w - (r + 6 * j) * u
        ((ai * gradeA (wi % 6) + wi * gradeB (wi % 6) + gradeC (wi % 6) : ℕ) : ℤ) := by
  unfold lowSourceLane; simp only [lnU_eq]
  have hk_eq : Nat.div (Nat.add n (Nat.sub 5 r)) 6 = lane n 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane n 6 r with
  | zero => simp
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < n := fun j hj => (lane_lt (by decide : 0 < 6)).mp (by omega)
    let ax : ℕ → ℕ := fun j => a - (r + 6 * j) * b
    let wx : ℕ → ℕ := fun j => w - (r + 6 * j) * u
    have hax : ∀ j, j < k' + 1 → (ax j : ℤ) = ((a : ℤ) - r * b) + (j : ℤ) * (-(6 * (b : ℤ))) := by
      intro j hj; dsimp only [ax]; rw [Nat.cast_sub (ha _ (hlt j hj))]; push_cast; ring
    have hwx : ∀ j, j < k' + 1 → (wx j : ℤ) = ((w : ℤ) - r * u) + (j : ℤ) * (-(6 * (u : ℤ))) := by
      intro j hj; dsimp only [wx]; rw [Nat.cast_sub (hw _ (hlt j hj))]; push_cast; ring
    have hrem : ∀ j, j < k' + 1 → wx j % 6 = (w - r * u) % 6 := by
      intro j hj
      have h1 : (wx j : ℤ) = ((w - r * u : ℕ) : ℤ) + (6 : ℕ) * (-(j : ℤ) * u) := by
        rw [hwx j hj, Nat.cast_sub (hw r (by have := hlt 0 (by omega); omega))]; push_cast; ring
      rw [lane_mod (m := 6) h1, ← Int.natCast_emod, Int.toNat_natCast]
    have hsa := sum_affine_nat (k' + 1) ax ((a : ℤ) - r * b) (-(6 * (b : ℤ))) hax
    have hsw := sum_affine_nat (k' + 1) wx ((w : ℤ) - r * u) (-(6 * (u : ℤ))) hwx
    have ha0 : ax 0 = a - r * b := by simp [ax]
    have hw0 : wx 0 = w - r * u := by simp [wx]
    have haL : ax k' = a - r * b - 6 * k' * b := by dsimp only [ax]; rw [Nat.add_mul, Nat.sub_add_eq]
    have hwL : wx k' = w - r * u - 6 * k' * u := by dsimp only [wx]; rw [Nat.add_mul, Nat.sub_add_eq]
    rw [ha0, Nat.add_sub_cancel, haL] at hsa
    rw [hw0, Nat.add_sub_cancel, hwL] at hsw
    have hsum_nat :
        ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
        (k' + 1) * ((a - r * b + (a - r * b - 6 * k' * b)) * gradeAHalf ((w - r * u) % 6) +
                    (w - r * u + (w - r * u - 6 * k' * u)) * gradeBHalf ((w - r * u) % 6) +
                    gradeC ((w - r * u) % 6)) := by
      have hcongr : ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
          ∑ j ∈ range (k' + 1), (ax j * (2 * gradeAHalf ((w - r * u) % 6)) +
                                 wx j * (2 * gradeBHalf ((w - r * u) % 6)) + gradeC ((w - r * u) % 6)) :=
        sum_congr rfl fun j hj => by rw [hrem j (mem_range.mp hj), gradeAHalf_eq, gradeBHalf_eq]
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
    rw [← Nat.cast_sum]; exact_mod_cast hsum_nat.symm

private theorem amt_sourceSumFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (sourceSumFast a w b u n) = ∑ i ∈ range n, amt (sourceN (a - i * b) (w - i * u)) := by
  unfold sourceSumFast; rw [lpU_eq]
  have hFourth : Fourth n (fun i => amt (highSourceFast (a - i * b) (w - i * u))) := by
    apply Fourth.transfer (g := fun i =>
      let A : ℤ := (a : ℤ) - i * b; let W : ℤ := (w : ℤ) - i * u
      A * (24 * W ^ 3 + 252 * W ^ 2 + 792 * W) - (11 * W ^ 4 + 94 * W ^ 3 + 132 * W ^ 2))
    · intro i _; dsimp only; push_cast; ring
    · intro i hi
      dsimp only [highSourceFast, amt]; simp only [lnU_eq, fAdd_eq, fMul_eq]
      push_cast; rw [Nat.cast_sub (ha i hi), Nat.cast_sub (hw i hi)]; push_cast; ring
  have hHi : amt (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) =
      ∑ i ∈ range n, amt (highSourceFast (a - i * b) (w - i * u)) := by
    simp only [fSub_eq, fMul_eq]; rw [amt_seriesFast, amt_series hFourth]
  have hLo : ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
      (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
      (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) =
      ∑ i ∈ range n,
        let ai := a - i * b; let wi := w - i * u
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
    intro i; unfold sourceN highSourceFast amt; simp only [lnU_eq, fAdd_eq, fMul_eq]; push_cast; ring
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
  lnU x fun x => lnU (Nat.add x 2) fun x2 =>
  (Nat.mul (Nat.mul (Nat.mul 18 x) (Nat.mul x2 x2)) (Nat.add x 4), 0)

private def highTwoFast (x : ℕ) : PairN :=
  lnU x fun x => lnU (Nat.add x 2) fun x2 => lnU (Nat.mul x2 x2) fun x2sq =>
  (Nat.mul (Nat.mul (Nat.mul 9 x) x) x2sq, Nat.mul (Nat.mul 18 x) x2sq)

private def highThreeFast (x : ℕ) : PairN :=
  lnU x fun x => lnU (Nat.mul x x) fun x2 => lnU (Nat.mul x2 x) fun x3 =>
  (Nat.add (Nat.mul 2 (Nat.mul x2 x2)) (Nat.mul 72 x),
   Nat.add (Nat.add (Nat.mul 8 x3) (Nat.mul 12 x2)) 54)

private def enterFast (a b p q : ℕ) : ℕ :=
  if Nat.ble (Nat.add q 1) p then
    lnU (Nat.sub p q) fun d => Nat.div (Nat.sub (Nat.add (Nat.sub b a) d) 1) d
  else 0

private theorem enterFast_eq (a b p q : ℕ) : enterFast a b p q = enter a b p q := by
  unfold enterFast enter
  cases h : Nat.ble (Nat.add q 1) p
  · have := fBle_false h; simp only [fAdd_eq] at this
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬q < p by omega)]
  · rw [Nat.ble_eq, fAdd_eq] at h
    simp only [↓reduceIte, lnU_eq, if_pos (show q < p by omega)]; rfl

private def leaveFast (a b p q n : ℕ) : ℕ :=
  if Nat.ble (Nat.add p 1) q then
    lnU (Nat.sub q p) fun d => fMin n (Nat.div (Nat.sub (Nat.add a d) b) d)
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
    simp only [↓reduceIte, lnU_eq, if_pos (show p < q by omega), fMin_eq]; rfl

private def clipAt (a b p q lo i : ℕ) : ℕ :=
  lnU (Nat.add lo i) fun idx =>
  Nat.sub (Nat.add a (Nat.mul idx p)) (Nat.add b (Nat.mul idx q))

private def clipOneFast (a b p q n : ℕ) : PairN :=
  lnU (enterFast a b p q) fun lo => lnU (leaveFast a b p q n) fun hi =>
  if Nat.ble hi lo then (0, 0)
  else
    lnU (Nat.sub hi lo) fun len =>
    lpU (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) fun h1 h2 =>
    lnU (Nat.div (Nat.add len 1) 2) fun k0 => lnU (Nat.div len 2) fun k1 =>
    let m0 := if Nat.beq k0 0 then 0 else Nat.mul k0 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 0) 2))
    let m1 := if Nat.beq k1 0 then 0 else Nat.mul k1 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 1) 2))
    (Nat.add h1 (Nat.add m0 m1), h2)

private def clipTwoFast (a b p q n : ℕ) : PairN :=
  lnU (enterFast a b p q) fun lo => lnU (leaveFast a b p q n) fun hi =>
  if Nat.ble hi lo then (0, 0)
  else
    lnU (Nat.sub hi lo) fun len =>
    lpU (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) fun h1 h2 =>
    lnU (Nat.div (Nat.add len 1) 2) fun k0 => lnU (Nat.div len 2) fun k1 =>
    let m0 :=
      if Nat.beq k0 0 then 0
      else lnU (clipAt a b p q lo 0) fun x0 =>
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else Nat.mul (Nat.mul 27 k0) (Nat.add 1 (Nat.add x0 (clipAt a b p q lo (Nat.mul 2 (Nat.sub k0 1)))))
    let m1 :=
      if Nat.beq k1 0 then 0
      else lnU (clipAt a b p q lo 1) fun x0 =>
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else Nat.mul (Nat.mul 27 k1) (Nat.add 1 (Nat.add x0 (clipAt a b p q lo (Nat.add 1 (Nat.mul 2 (Nat.sub k1 1))))))
    (Nat.add h1 (Nat.add m0 m1), h2)

private def lowThreeLane (a b p q lo len r : ℕ) : PairN :=
  lnU (Nat.div (Nat.add len (Nat.sub 5 r)) 6) fun k =>
  if Nat.beq k 0 then (0, 0)
  else
    lnU (clipAt a b p q lo r) fun x0 =>
    lnU (Nat.mod x0 3) fun r3 =>
    (Nat.mul k (coefPlus (Nat.mod x0 6)),
     if Nat.beq r3 0 then 0
     else Nat.mul (Nat.mul (Nat.mul 16 r3) k) (Nat.add x0 (clipAt a b p q lo (Nat.add r (Nat.mul 6 (Nat.sub k 1))))))

private def clipThreeFast (a b p q n : ℕ) : PairN :=
  lnU (enterFast a b p q) fun lo => lnU (leaveFast a b p q n) fun hi =>
  if Nat.ble hi lo then (0, 0)
  else
    lnU (Nat.sub hi lo) fun len =>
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
  unfold clipAt; simp only [lnU_eq, fAdd_eq, fSub_eq, fMul_eq]
  rw [Nat.cast_sub hc.2]; push_cast; ring

private theorem amt_clipOneFast (a b p q n : ℕ) :
    amt (clipOneFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjOne (clipAt a b p q (enter a b p q) i)) := by
  unfold clipOneFast; simp only [lnU_eq, lpU_eq]
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q; set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, lnU_eq, lpU_eq, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highOneFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        18 * y * (y + 2) ^ 2 * (y + 4))
      · intro i _; dsimp only; generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0; push_cast; ring
      · intro i hlt; dsimp only [highOneFast, amt]; simp only [lnU_eq, fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highOneFast (clipAt a b p q lo i)) := by rw [amt_seriesFast, amt_series hF]
    have hLane : ∀ r, r < 2 →
        ((if Nat.beq (lane len 2 r) 0 then 0 else lane len 2 r * (54 * (clipAt a b p q lo r % 2)) : ℕ) : ℤ) =
        ∑ j ∈ range (lane len 2 r), ((54 * (clipAt a b p q lo (r + 2 * j) % 2) : ℕ) : ℤ) := by
      intro r hr
      cases hk : lane len 2 r with
      | zero => simp
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        rw [hbeq, if_neg (by decide)]
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj => (lane_lt (by decide : 0 < 2)).mp (by omega)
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
      rw [← by_lane (by decide : 0 < 2) _ len]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1, hLane 0 (by decide), hLane 1 (by decide)]; simp only [zero_add]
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
    unfold adjOne highOneFast amt; simp only [lnU_eq, fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_clipTwoFast (a b p q n : ℕ) :
    amt (clipTwoFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjTwo (clipAt a b p q (enter a b p q) i)) := by
  unfold clipTwoFast; simp only [lnU_eq, lpU_eq]
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q; set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, lnU_eq, lpU_eq, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highTwoFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        9 * y ^ 2 * (y + 2) ^ 2 - 18 * y * (y + 2) ^ 2)
      · intro i _; dsimp only; generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0; push_cast; ring
      · intro i hlt; dsimp only [highTwoFast, amt]; simp only [lnU_eq, fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highTwoFast (clipAt a b p q lo i)) := by rw [amt_seriesFast, amt_series hF]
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
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj => (lane_lt (by decide : 0 < 2)).mp (by omega)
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
          have hcongr : ∑ j ∈ range (k' + 1), ((27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j)) : ℕ) : ℤ) = 0 :=
            sum_eq_zero fun j hj => by rw [hmod j (mem_range.mp hj), hm0]; simp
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
                ∑ j ∈ range (k' + 1), (27 + 27 * (2 * vx j)) :=
              sum_congr rfl fun j hj => by rw [hmod j (mem_range.mp hj), hm1]; dsimp only [vx]; ring
            rw [hcongr, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, ← mul_sum, hsa]; ring
          rw [← Nat.cast_sum]; exact_mod_cast hsum_nat.symm
    have hl0 : (len + 1) / 2 = lane len 2 0 := by unfold lane; omega
    have hl1 : len / 2 = lane len 2 1 := by unfold lane; omega
    have hModSum : (((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
          else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
        (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
          else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1))))) : ℕ) : ℤ) =
        ∑ i ∈ range len, ((27 * (clipAt a b p q lo i % 2) * (1 + 2 * clipAt a b p q lo i) : ℕ) : ℤ) := by
      rw [← by_lane (by decide : 0 < 2) _ len]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1]
      have h0z : 0 + 2 * (lane len 2 0 - 1) = 2 * (lane len 2 0 - 1) := zero_add _
      have hL0 := hLane 0 (by decide); rw [h0z] at hL0
      rw [hL0, hLane 1 (by decide)]; simp only [zero_add]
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
    unfold adjTwo highTwoFast amt; simp only [lnU_eq, fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_lowThreeLane (a b p q n r : ℕ) (hr : r < 6) :
    amt (lowThreeLane a b p q (enter a b p q) (leave a b p q n - enter a b p q) r) =
      ∑ j ∈ range (lane (leave a b p q n - enter a b p q) 6 r),
        ((coefPlus (clipAt a b p q (enter a b p q) (r + 6 * j) % 6) : ℤ) -
         ((32 * (clipAt a b p q (enter a b p q) (r + 6 * j) % 3) * clipAt a b p q (enter a b p q) (r + 6 * j) : ℕ) : ℤ)) := by
  set lo := enter a b p q; set len := leave a b p q n - enter a b p q
  unfold lowThreeLane; simp only [lnU_eq]
  have hk_eq : Nat.div (Nat.add len (Nat.sub 5 r)) 6 = lane len 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane len 6 r with
  | zero => simp [amt]
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [lnU_eq, fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < len := fun j hj => (lane_lt (by decide : 0 < 6)).mp (by omega)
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
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun j hj => ?_; rw [hmod3 j (mem_range.mp hj)]; dsimp only [vx]; ring
        rw [h1, hsa]; ring
      rw [← Nat.cast_sum, hcongr]
      cases h3 : clipAt a b p q lo r % 3 with
      | zero => simp
      | succ m3 => have hne : Nat.beq (m3 + 1) 0 = false := rfl; rw [hne, if_neg (by decide)]
    rw [sum_sub_distrib, ← hPos, ← hNeg]; rfl

private theorem amt_clipThreeFast (a b p q n : ℕ) :
    amt (clipThreeFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjThree (clipAt a b p q (enter a b p q) i)) := by
  unfold clipThreeFast; simp only [lnU_eq]
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q; set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, lnU_eq, fSub_eq, amt_plusNFast]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highThreeFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        2 * y ^ 4 + 72 * y - (8 * y ^ 3 + 12 * y ^ 2 + 54))
      · intro i _; dsimp only; generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0; push_cast; ring
      · intro i hlt; dsimp only [highThreeFast, amt]; simp only [lnU_eq, fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highThreeFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highThreeFast (clipAt a b p q lo i)) := by rw [amt_seriesFast, amt_series hF]
    have hLo : amt (lowThreeLane a b p q lo len 0) + amt (lowThreeLane a b p q lo len 1) +
        (amt (lowThreeLane a b p q lo len 2) + amt (lowThreeLane a b p q lo len 3)) +
        (amt (lowThreeLane a b p q lo len 4) + amt (lowThreeLane a b p q lo len 5)) =
        ∑ i ∈ range len,
          ((coefPlus (clipAt a b p q lo i % 6) : ℤ) -
           ((32 * (clipAt a b p q lo i % 3) * clipAt a b p q lo i : ℕ) : ℤ)) := by
      rw [← by_lane (by decide : 0 < 6) _ len]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [lo, len, hi]
      rw [amt_lowThreeLane a b p q n 0 (by decide), amt_lowThreeLane a b p q n 1 (by decide),
          amt_lowThreeLane a b p q n 2 (by decide), amt_lowThreeLane a b p q n 3 (by decide),
          amt_lowThreeLane a b p q n 4 (by decide), amt_lowThreeLane a b p q n 5 (by decide)]
      simp only [zero_add]; ring
    rw [hHi, hLo, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjThree highThreeFast amt; simp only [lnU_eq, fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private def runningFast (a w b u n : ℕ) : PairN :=
  lnU n fun n => if Nat.beq n 0 then (0, 0)
  else
    lnU a fun a => lnU w fun w => lnU (Nat.add a 1) fun a1 =>
    lnU (Nat.mul 2 a1) fun a2 => lnU (Nat.mul 2 b) fun b2 =>
    lnU (Nat.mul 3 a1) fun a3 => lnU (Nat.mul 3 b) fun b3 =>
    plusNFast
      (plusNFast (sourceSumFast a w b u n) (clipOneFast w a1 b u n))
      (plusNFast (flipNFast (clipTwoFast w a2 b2 u n)) (clipThreeFast w a3 b3 u n))

private theorem amt_runningFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (runningFast a w b u n) = amt (running a w b u n) := by
  rw [amt_running ha hw]; unfold runningFast; simp only [lnU_eq]
  cases n with
  | zero => simp [amt]
  | succ m =>
    have hbeq : Nat.beq (m + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [lnU_eq, amt_plusNFast, amt_flipNFast, fAdd_eq, fMul_eq,
      amt_sourceSumFast ha hw, amt_clipOneFast, amt_clipTwoFast, amt_clipThreeFast]
    have hclip : ∀ (f : ℕ → PairN) (md : ℕ), 0 < md → Regular md f →
        ∀ (a0 b0 p0 q0 : ℕ) (x y : ℕ → ℕ),
        (∀ i, i < m + 1 → x i + (b0 + i * q0) = y i + (a0 + i * p0)) →
        ∑ i ∈ range (leave a0 b0 p0 q0 (m + 1) - enter a0 b0 p0 q0), amt (f (clipAt a0 b0 p0 q0 (enter a0 b0 p0 q0) i)) =
        ∑ i ∈ range (m + 1), amt (adjust f (x i) (y i)) := by
      intro f md hmd hf a0 b0 p0 q0 x y hxy
      rw [← amt_clipped hf hmd hxy]; unfold clipped; dsimp only
      rw [hf.group hmd (a0 + (enter a0 b0 p0 q0 : ℤ) * p0 - (b0 + (enter a0 b0 p0 q0 : ℤ) * q0)) ((p0 : ℤ) - q0)]
      · simp only [clipAt, lnU_eq, fAdd_eq, fSub_eq, fMul_eq]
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
  lnU a fun a => lnU w fun w => lnU b fun b => lnU u fun u =>
  lnU (fMin n (fMin (Nat.div a b) (Nat.div w u))) fun m =>
  runningFast (Nat.sub a b) (Nat.sub w u) b u m

private theorem amt_tailFast (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailFast a w b u n) = amt (tailI a w b u n) := by
  unfold tailFast tailI; simp only [lnU_eq]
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
  lpU (if Nat.beq z 0 then tailFast a w (Nat.add b r) (Nat.add u t) a
       else plusNFast (tailFast a w b u z)
              (tailFast (Nat.sub a (Nat.mul z b)) (Nat.sub w (Nat.mul z u))
                        (Nat.add b r) (Nat.add u t) (Nat.sub a z))) fun p1 p2 =>
  Nat.div (Nat.sub p1 p2) 864

private theorem occFast_eq (hb : 0 < b) (hu : 0 < u) (ha : z * b ≤ a) (hw : z * u ≤ w) (r t : ℕ) :
    occFast a w b u r t z = occI a w b u r t z := by
  unfold occFast; rw [lpU_eq]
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
      simp only [floorN, amt_plus]; congr 1
      rw [tailI_eq hb hu, headI_eq hb hu, mul_sum]
      exact sum_congr rfl (fun _ _ => (debitI_eq ..).symm)
  have hpos : amt yPair = 864 * occupancy a w b u r t z a := floorN_eq hb hu ha hw r t
  have hXY : (xPair.1 : ℤ) - xPair.2 = (yPair.1 : ℤ) - yPair.2 := he
  have hY0 : (0 : ℤ) ≤ (yPair.1 : ℤ) - yPair.2 := by rw [← amt, hpos]; positivity
  change (xPair.1 - xPair.2) / 864 = (yPair.1 - yPair.2) / 864
  have hsub : xPair.1 - xPair.2 = yPair.1 - yPair.2 := by omega
  rw [hsub]

private def power4Fast (z k n : ℕ) : ℕ :=
  lnU z fun z => lnU k fun k =>
  lnU (Nat.add z k) fun x =>
  lnU (Nat.sub x (Nat.mul (fMin n (Nat.add (Nat.div z k) 1)) k)) fun y =>
  lnU (Nat.mul x x) fun x2 => lnU (Nat.mul x2 x) fun x3 => lnU (Nat.mul x2 x2) fun x4 =>
  lnU (Nat.mul y y) fun y2 => lnU (Nat.mul y2 y) fun y3 => lnU (Nat.mul y2 y2) fun y4 =>
  lnU (Nat.mul k k) fun k2 => lnU (Nat.mul k2 k2) fun k4 =>
  let pos := Nat.add (Nat.add (Nat.mul 6 (Nat.mul x4 x)) (Nat.mul (Nat.mul 10 k2) x3))
                     (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                     (Nat.add (Nat.mul 6 (Nat.mul y4 y)) (Nat.mul (Nat.mul 10 k2) y3))
  Nat.div (Nat.sub pos neg) (Nat.mul 30 k)

private theorem power4Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power4Fast z k n = powerI z k n 4 := by
  unfold power4Fast powerI fourthPos fourthNeg
  simp only [lnU_eq, hk, and_true, ↓reduceIte, fMin_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]; generalize z + k - min n (z / k + 1) * k = y
  congr 1; congr 1 <;> ring

private def power34Fast (z k n : ℕ) : ℕ × ℕ :=
  lnU z fun z => lnU k fun k =>
  lnU (Nat.add z k) fun x =>
  lnU (Nat.sub x (Nat.mul (fMin n (Nat.add (Nat.div z k) 1)) k)) fun y =>
  lnU (Nat.mul x x) fun x2 => lnU (Nat.mul x2 x) fun x3 => lnU (Nat.mul x2 x2) fun x4 =>
  lnU (Nat.mul y y) fun y2 => lnU (Nat.mul y2 y) fun y3 => lnU (Nat.mul y2 y2) fun y4 =>
  lnU (Nat.mul k k) fun k2 => lnU (Nat.mul k2 k2) fun k4 =>
  let p3pos := Nat.add (Nat.add x4 (Nat.mul k2 x2)) (Nat.mul (Nat.mul 2 k) y3)
  let p3neg := Nat.add (Nat.mul (Nat.mul 2 k) x3) (Nat.add y4 (Nat.mul k2 y2))
  let p4pos := Nat.add (Nat.add (Nat.mul 6 (Nat.mul x4 x)) (Nat.mul (Nat.mul 10 k2) x3))
                       (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let p4neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                       (Nat.add (Nat.mul 6 (Nat.mul y4 y)) (Nat.mul (Nat.mul 10 k2) y3))
  (Nat.div (Nat.sub p3pos p3neg) (Nat.mul 4 k), Nat.div (Nat.sub p4pos p4neg) (Nat.mul 30 k))

private theorem power34Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power34Fast z k n = (powerI z k n 3, powerI z k n 4) := by
  unfold power34Fast powerI fourthPos fourthNeg thirdPos thirdNeg
  simp only [lnU_eq, hk, and_true, show ¬ (3 = 4) by decide, false_and, ↓reduceIte, fMin_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]; generalize z + k - min n (z / k + 1) * k = y
  apply Prod.ext <;> (congr 1; congr 1 <;> ring)

private def tierFeeFast (u : ℕ) := tierFee 248 u

private structure RateCtx where
  vU : ℕ
  v2 : ℕ
  v33 : ℕ
  v20 : ℕ
  v120 : ℕ
  u220v : ℕ
  p2890v : ℕ

private def mkRateCtx (u vU : ℕ) : RateCtx :=
  ⟨vU, Nat.mul vU vU, Nat.mul 33 vU, Nat.mul 20 vU, Nat.mul 120 vU,
   Nat.mul (Nat.mul 220 u) vU, Nat.mul 2890060 vU⟩

private def withRateCtx {α : Type} (u vU : ℕ) (k : RateCtx → α) : α :=
  lnU vU fun vU => lnU (Nat.mul vU vU) fun v2 => lnU (Nat.mul 33 vU) fun v33 =>
  lnU (Nat.mul 20 vU) fun v20 => lnU (Nat.mul 120 vU) fun v120 =>
  lnU (Nat.mul (Nat.mul 220 u) vU) fun u220v => lnU (Nat.mul 2890060 vU) fun p2890v =>
  k ⟨vU, v2, v33, v20, v120, u220v, p2890v⟩

private theorem withRateCtx_eq {α : Type} (u vU : ℕ) (k : RateCtx → α) :
    withRateCtx u vU k = k (mkRateCtx u vU) := by
  unfold withRateCtx mkRateCtx; simp only [lnU_eq]

private structure RowCoverCtx where
  Wr : ℕ
  Wt : ℕ
  Wz : ℕ
  u : ℕ
  rc : RateCtx
  u6 : ℕ
  u12 : ℕ
  u18 : ℕ
  d720 : ℕ
  fTier : ℕ
  zuLong : Bool
  zuShort : Bool
  foreign : Bool
  vMax : ℕ

private def mkRowCoverCtx (W : Trial) (foreign : Bool) (u vMax : ℕ) : RowCoverCtx :=
  let vU := Nat.sub (Nat.mul 2 u) 5
  let n := Nat.mul (Nat.mul W.c (if foreign then Nat.mul 2 u else u)) 1000000000000
  ⟨W.r, W.t, W.z, u, mkRateCtx u vU,
   Nat.mul 6 u, Nat.mul 12 u, Nat.mul 18 u, Nat.mul 720 n, tierFeeFast u,
   Nat.ble (Nat.mul W.z u) 63000, Nat.ble (Nat.mul W.z u) 3284, foreign, vMax⟩

private def withRowCoverCtx (W : Trial) (foreign : Bool) (u vMax : ℕ) (k : RowCoverCtx → Bool) : Bool :=
  lnU W.r fun Wr => lnU W.t fun Wt => lnU W.z fun Wz => lnU u fun u => lnU vMax fun vMax =>
  withRateCtx u (Nat.sub (Nat.mul 2 u) 5) fun rc =>
  lnU (Nat.mul 6 u) fun u6 => lnU (Nat.mul 12 u) fun u12 => lnU (Nat.mul 18 u) fun u18 =>
  lnU (Nat.mul 720 (Nat.mul (Nat.mul W.c (if foreign then Nat.mul 2 u else u)) 1000000000000)) fun d720 =>
  lnU (if foreign then 0 else tierFeeFast u) fun fTier =>
  lbU (Nat.ble (Nat.mul Wz u) 63000) fun zuLong =>
  lbU (Nat.ble (Nat.mul Wz u) 3284) fun zuShort =>
  k ⟨Wr, Wt, Wz, u, rc, u6, u12, u18, d720, if foreign then tierFeeFast u else fTier, zuLong, zuShort, foreign, vMax⟩

private theorem withRowCoverCtx_eq (W : Trial) (foreign : Bool) (u vMax : ℕ) (k : RowCoverCtx → Bool) :
    withRowCoverCtx W foreign u vMax k = k (mkRowCoverCtx W foreign u vMax) := by
  unfold withRowCoverCtx mkRowCoverCtx
  simp only [lnU_eq, lbU_eq, withRateCtx_eq]
  cases foreign <;> rfl

private def hvR (c : RowCoverCtx) (rc : RateCtx) (b s : ℕ) : ℕ :=
  Nat.mul (Nat.sub (Nat.add (Nat.mul rc.v120 b) (Nat.mul c.u18 s)) rc.u220v) rc.v2

private def mvR (c : RowCoverCtx) (rc : RateCtx) (b s a w : ℕ) : ℕ :=
  Nat.mul rc.vU
    (Nat.sub
      (Nat.add
        (Nat.mul rc.v20 (Nat.add (Nat.mul c.u6 a) (Nat.mul (Nat.mul 6 w) b)))
        (Nat.mul (Nat.mul c.u12 w) s))
      (Nat.mul rc.u220v w))

private theorem hvR_base_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (vRate u)) b s = hv b u s := by
  unfold hvR mkRowCoverCtx mkRateCtx hv vRate; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private theorem mvR_base_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (vRate u)) b s a w = mv b u s a w := by
  unfold mvR mkRowCoverCtx mkRateCtx mv vRate; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, mul_assoc, mul_left_comm, mul_comm]

private theorem hvR_mid_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (MidvRate u)) b s = Midhv b u s := by
  unfold hvR mkRowCoverCtx mkRateCtx Midhv; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private theorem mvR_mid_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (MidvRate u)) b s a w = Midmv b u s a w := by
  unfold mvR mkRowCoverCtx mkRateCtx Midmv; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, mul_assoc, mul_left_comm, mul_comm]

private theorem hvR_silver_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (SilvervRate u)) b s = Silverhv b u s := by
  unfold hvR mkRowCoverCtx mkRateCtx Silverhv; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private theorem mvR_silver_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (SilvervRate u)) b s a w = Silvermv b u s a w := by
  unfold mvR mkRowCoverCtx mkRateCtx Silvermv; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, mul_assoc, mul_left_comm, mul_comm]

private def midVFast (u : ℕ) : ℕ :=
  if Nat.ble u 40 then 76 else fMax 95 (Nat.sub (Nat.mul 2 u) 5)

private theorem midVFast_eq (u : ℕ) : midVFast u = MidvRate u := by
  unfold midVFast MidvRate
  cases h : Nat.ble u 40
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬u ≤ 40 by omega), fMax_eq, fSub_eq, fMul_eq]
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte, if_pos h]

private def midsRateFast (b u : ℕ) : ℕ :=
  fMax (Nat.div (Nat.mul 33 (midVFast u)) 20) (Nat.mul 2 (Nat.sub b 1))

private theorem midsRateFast_eq (b u : ℕ) : midsRateFast b u = MidsRate b u := by
  unfold midsRateFast MidsRate; rw [fMax_eq, fDiv_eq, fMul_eq, fMul_eq, fSub_eq, midVFast_eq]

private def compactFast (l u : ℕ) : Bool :=
  Nat.ble 1 l && Nat.ble 1 u &&
  Nat.ble (Nat.add (Nat.mul (occFast 540 235 l u 0 0 0) 46165) 1) 8655277815092

private theorem compactFast_sound {l u : ℕ} (h : compactFast l u = true) : compactI l u := by
  unfold compactFast at h
  simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq] at h
  obtain ⟨⟨hl, hu⟩, ho⟩ := h
  rw [occFast_eq hl hu (by simp) (by simp)] at ho
  exact ⟨hl, hu, by omega⟩

private theorem tierFee_split (y u : ℕ) :
    (if Nat.ble y 248 then tierFee 248 u else 7736200000) = tierFee y u := by
  cases h : Nat.ble y 248
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte, tierFee]; rw [if_neg (by omega)]
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte, tierFee]
    by_cases hu : 15 ≤ u ∧ u ≤ 107 <;> simp [h, hu]

private def belowFast (c : RowCoverCtx) (b : ℕ) : Bool :=
  lnU (fMax c.rc.v33 (Nat.mul 40 (Nat.sub b 1))) fun s =>
  Nat.ble (Nat.add (Nat.mul 13881552400 (mvR c c.rc b s b c.u)) 1) c.d720

private theorem belowFast_sound {W : Trial} {foreign : Bool} {u vMax b : ℕ}
    (h : belowFast (mkRowCoverCtx W foreign u vMax) b = true) :
    Below b u b u (prize W foreign u) := by
  unfold belowFast at h; simp only [lnU_eq, Nat.ble_eq, fAdd_eq, fMul_eq, fMax_eq, fSub_eq] at h
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hrc : (mkRowCoverCtx W foreign u vMax).rc = mkRateCtx u (vRate u) := rfl
  have hs : max (mkRowCoverCtx W foreign u vMax).rc.v33 (40 * (b - 1)) = originRate b u := by
    unfold mkRowCoverCtx mkRateCtx originRate vRate; rfl
  rw [hu_c, hs, hrc, mvR_base_eq] at h
  unfold Below fee prize Trial.price
  have hd : (mkRowCoverCtx W foreign u vMax).d720 = 720 * (W.c * (if foreign then 2 * u else u) * 1000000000000) := rfl
  rw [hd] at h
  have hsq : (117820 : ℕ) ^ 2 = 13881552400 := by decide
  rw [hsq]; omega

private def lightFast (c : RowCoverCtx) (l : ℕ) : Bool :=
  Nat.ble 1 l && Nat.ble 1 c.u &&
  let occ :=
    if c.zuShort && Nat.ble (Nat.mul c.Wz l) 7619 then
      occFast 7619 3284 l c.u c.Wr c.Wt c.Wz
    else occFast 7619 3284 l c.u 0 0 0
  Nat.ble (Nat.add (Nat.mul occ 46165) 1) 12397553568425657508

private theorem lightFast_sound {W : Trial} {foreign : Bool} {u vMax l : ℕ}
    (h : lightFast (mkRowCoverCtx W foreign u vMax) l = true) :
    light l u W.r W.t W.z := by
  unfold lightFast at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq] at h
  obtain ⟨⟨hl, hu⟩, hocc⟩ := h
  change 1 ≤ u at hu
  unfold light; refine ⟨hl, hu, ?_⟩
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
    rw [occFast_eq hl hu hc1 hc2 W.r W.t] at hocc
    rw [if_pos ⟨hc1, hc2⟩]; omega
  · rename_i hc
    have hnc : ¬(W.z * l ≤ 7619 ∧ W.z * u ≤ 3284) := fun ⟨a1, a2⟩ => hc ⟨hzu.mpr a2, a1⟩
    rw [occFast_eq hl hu (show 0 * l ≤ 7619 by simp) (show 0 * u ≤ 3284 by simp) 0 0] at hocc
    rw [if_neg hnc]; omega

private def centeredFast (A h2 nh k c z d f κ n : ℕ) : Bool :=
  lnU (Nat.add k c) fun g =>
  lnU (Nat.add (Nat.mul c f) d) fun q =>
  lnU (Nat.mul 2 f) fun f2 =>
  lnU (Nat.mul f2 f2) fun f2sq =>
  lnU (Nat.mul f2sq f2sq) fun f24 =>
  lnU (Nat.div (Nat.mul (power4Fast (Nat.sub (Nat.mul z f2) q) (Nat.mul g f2) n) f)
               (Nat.mul (Nat.mul nh f24) q)) fun b =>
  if Nat.ble (Nat.add (Nat.add A b) 2) 724176572010280097199 then
    lnU (Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 724176572010280097199 A) b) 2) d) (Nat.mul κ f)) fun t =>
    lpU (power34Fast z g n) fun p3 p4 =>
    lnU (Nat.add (Nat.div (Nat.sub (Nat.mul z p3) p4) (Nat.mul (Nat.mul 4320 g) h2)) 1) fun p =>
    Nat.ble p t || Nat.ble (Nat.mul (Nat.mul p p) q) (Nat.mul (Nat.mul (Nat.mul 4 b) t) d)
  else false

private theorem centeredFast_sound {A h h2 nh k c z d f κ n : ℕ}
    (hk : 0 < k) (hf : 0 < f) (hh2 : h2 = h * h) (hnh : nh = normI h)
    (hres : centeredFast A h2 nh k c z d f κ n = true) :
    centeredI A h k c z d f κ n := by
  subst hh2 hnh; unfold centeredFast at hres; simp only [lnU_eq] at hres
  split at hres
  · rename_i hbud
    rw [Nat.ble_eq, fAdd_eq, fAdd_eq] at hbud
    simp only [lnU_eq, lpU_eq, Bool.or_eq_true, Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres hbud
    have hgf : 0 < (k + c) * (2 * f) := by positivity
    have hg : 0 < k + c := by omega
    rw [power4Fast_eq hgf] at hbud hres
    rw [power34Fast_eq hg] at hres; dsimp only at hres
    have hf24 : 2 * f * (2 * f) * (2 * f * (2 * f)) = (2 * f) ^ 4 := by ring
    have hprem_den : 4320 * (k + c) * (h * h) = 6 * 720 * (k + c) * h ^ 2 := by ring
    rw [hf24] at hbud hres; rw [hprem_den] at hres
    unfold centeredI centerI premI pay budget premiumOK; dsimp only
    refine ⟨hbud, ?_⟩
    rcases hres with h1 | h2'
    · exact Or.inl h1
    · right; simpa only [sq] using h2'
  · cases hres

private theorem powerI_anti {k₁ k₂ : ℕ} (hk1 : 0 < k₁) (hle : k₁ ≤ k₂) (z n : ℕ) :
    powerI z k₂ n 4 ≤ powerI z k₁ n 4 := by
  rw [powerI_eq (Nat.lt_of_lt_of_le hk1 hle) (Or.inr rfl), powerI_eq hk1 (Or.inr rfl)]
  exact sum_le_sum fun i _ => Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left i hle) z) 4

private theorem rawI_anti {h k₁ k₂ c₁ c₂ f z n : ℕ}
    (hh : 0 < h) (hk1 : 0 < k₁) (hc1 : 0 < c₁) (hk : k₁ ≤ k₂) (hc : c₁ ≤ c₂) :
    rawI h z k₂ f c₂ n ≤ rawI h z k₁ f c₁ n := by
  unfold rawI
  have hnh : 0 < normI h := by unfold normI; positivity
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right f (powerI_anti hk1 hk z n))).trans
    (Nat.div_le_div_left (Nat.mul_le_mul_left (normI h) hc) (Nat.mul_pos hnh hc1))

private def insideBlock (lhs z n nh f d c k cf tcf : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, lo, hi, rvHi =>
    if Nat.ble lhs (Nat.mul (Nat.mul tcf lo) (Nat.sub lo 1)) then true
    else
      lnU (if Nat.beq rvHi 0 then
             Nat.div (Nat.mul (power4Fast z (Nat.add k (Nat.mul hi c)) n) f)
                     (Nat.mul nh (Nat.add cf (Nat.mul hi d)))
           else Nat.sub rvHi 1) fun rv =>
      if Nat.ble lhs (Nat.add (Nat.mul d (Nat.mul lo rv)) (Nat.mul (Nat.mul tcf lo) (Nat.sub lo 1))) then
        true
      else if Nat.ble hi lo then false
      else
        lnU (Nat.div (Nat.add lo hi) 2) fun mid =>
        insideBlock lhs z n nh f d c k cf tcf fuel lo mid 0 &&
        insideBlock lhs z n nh f d c k cf tcf fuel (Nat.add mid 1) hi (Nat.add rv 1)

private theorem insideBlock_sound {b h k c z d f n t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hf : 0 < f) :
    ∀ fuel lo hi rvHi,
      (rvHi = 0 ∨ rvHi = rawI h z (k + hi * c) f (c * f + hi * d) n + 1) →
      insideBlock (d * (b + 1)) z n (normI h) f d c k (c * f) (t * c * f) fuel lo hi rvHi = true →
      ∀ e, lo ≤ e → e ≤ hi → insideI b h k c z d f n t e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hres; cases hres
  | succ fuel ih =>
    intro lo hi rvHi hrvHi hres e hlo hhi
    unfold insideBlock at hres
    split at hres
    · rename_i htriv
      rw [Nat.ble_eq] at htriv
      simp only [fMul_eq, fSub_eq] at htriv
      have hquad : lo * (lo - 1) ≤ e * (e - 1) := Nat.mul_le_mul hlo (Nat.sub_le_sub_right hlo 1)
      have hR : t * c * f * lo * (lo - 1) ≤ t * c * e * (e - 1) * f := by
        have h1 : t * c * f * lo * (lo - 1) = (t * c * f) * (lo * (lo - 1)) := by ring
        have h2 : t * c * e * (e - 1) * f = (t * c * f) * (e * (e - 1)) := by ring
        rw [h1, h2]; exact Nat.mul_le_mul_left _ hquad
      unfold insideI; exact htriv.trans (hR.trans (Nat.le_add_left _ _))
    · simp only [lnU_eq] at hres
      have hrv : (if Nat.beq rvHi 0 then
          Nat.div (Nat.mul (power4Fast z (Nat.add k (Nat.mul hi c)) n) f)
                  (Nat.mul (normI h) (Nat.add (c * f) (Nat.mul hi d)))
          else Nat.sub rvHi 1) = rawI h z (k + hi * c) f (c * f + hi * d) n := by
        rcases hrvHi with rfl | hEq
        · simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, fAdd_eq, fMul_eq, fDiv_eq]
          rw [power4Fast_eq (by omega)]; rfl
        · rw [hEq]
          simp only [show Nat.beq (rawI h z (k + hi * c) f (c * f + hi * d) n + 1) 0 = false from rfl,
            Bool.false_eq_true, ↓reduceIte, fSub_eq, Nat.add_sub_cancel]
      rw [hrv] at hres
      split at hres
      · rename_i hblk
        rw [Nat.ble_eq] at hblk
        simp only [fAdd_eq, fSub_eq, fMul_eq] at hblk
        have hanti : rawI h z (k + hi * c) f (c * f + hi * d) n ≤
            rawI h z (k + e * c) f (c * f + e * d) n :=
          rawI_anti hh (by omega) (Nat.add_pos_left (Nat.mul_pos hc hf) _)
            (Nat.add_le_add_left (Nat.mul_le_mul_right c hhi) k)
            (Nat.add_le_add_left (Nat.mul_le_mul_right d hhi) (c * f))
        have hterm1 : d * (lo * rawI h z (k + hi * c) f (c * f + hi * d) n) ≤
            d * (e * rawI h z (k + e * c) f (c * f + e * d) n) :=
          Nat.mul_le_mul_left d (Nat.mul_le_mul hlo hanti)
        have hquad : lo * (lo - 1) ≤ e * (e - 1) := Nat.mul_le_mul hlo (Nat.sub_le_sub_right hlo 1)
        have hterm2 : t * c * f * lo * (lo - 1) ≤ t * c * e * (e - 1) * f := by
          have h1 : t * c * f * lo * (lo - 1) = (t * c * f) * (lo * (lo - 1)) := by ring
          have h2 : t * c * e * (e - 1) * f = (t * c * f) * (e * (e - 1)) := by ring
          rw [h1, h2]; exact Nat.mul_le_mul_left _ hquad
        unfold insideI; exact hblk.trans (Nat.add_le_add hterm1 hterm2)
      · split at hres
        · cases hres
        · simp only [lnU_eq, Bool.and_eq_true, fAdd_eq, fDiv_eq] at hres
          by_cases hem : e ≤ (lo + hi) / 2
          · exact ih lo ((lo + hi) / 2) 0 (Or.inl rfl) hres.1 e hlo hem
          · exact ih ((lo + hi) / 2 + 1) hi (rawI h z (k + hi * c) f (c * f + hi * d) n + 1) (Or.inr rfl) hres.2 e (by omega) hhi

private def splitFast (A nh k c z d f κ n m l : ℕ) : Bool :=
  if Nat.ble 1 c && Nat.ble 2 m then
    lnU (Nat.add k c) fun kc =>
    lnU (Nat.mul c f) fun cf =>
    lnU (Nat.add cf d) fun cfd =>
    lnU (power4Fast z kc n) fun p4kc =>
    lnU (Nat.div (Nat.mul p4kc f) (Nat.mul nh cfd)) fun b =>
    if Nat.ble (Nat.add (Nat.add A b) 2) 724176572010280097199 then
      lnU (Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 724176572010280097199 A) b) 2) d) (Nat.mul κ f)) fun t =>
      lnU (Nat.mul d (Nat.add b 1)) fun lhs =>
      lnU (Nat.mul t c) fun tc =>
      lnU (Nat.mul tc f) fun tcf =>
      if Nat.ble m 2 || insideBlock lhs z n nh f d c k cf tcf 10 2 (Nat.sub m 1) 0 then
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
  | succ n ih => intro h; rw [check, Bool.and_eq_true]; exact ⟨h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

private theorem splitFast_sound {A h nh k c z d f κ n m l : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hnh : nh = normI h)
    (hres : splitFast A nh k c z d f κ n m l = true) :
    splitI A h k c z d f κ n m l := by
  subst hnh; unfold splitFast at hres; simp only [lnU_eq] at hres
  split at hres
  · rename_i hcm
    simp only [Bool.and_eq_true, Nat.ble_eq, lnU_eq] at hcm hres
    split at hres
    · rename_i hbud
      simp only [Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hbud
      have hkc : 0 < k + c := by omega
      rw [power4Fast_eq hkc] at hbud
      split at hres
      · rename_i hin
        simp only [Bool.or_eq_true, Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hin
        rw [power4Fast_eq hkc] at hin
        unfold splitI rawI pay budget; dsimp only
        refine ⟨hcm.1, hcm.2, hbud, ?_, ?_⟩
        · apply check_of_forall; intro i hi; rw [decide_eq_true_eq]
          rcases hin with hm2 | hblk
          · omega
          · have h1 := insideBlock_sound hh hk hcm.1 hf 10 2 (m - 1) 0 (Or.inl rfl) hblk (i + 2) (by omega) (by omega)
            exact h1
        · intro hml
          rw [if_pos hml, Nat.ble_eq] at hres
          simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres
          have hkm : 0 < k + m * c := by omega
          rw [power4Fast_eq hkc, power4Fast_eq hkm] at hres
          unfold outsideI grossI; exact hres
      · cases hres
    · cases hres
  · cases hres

private def gateCore (c : RowCoverCtx) (rc : RateCtx) (isDeep : Bool)
    (b s k κ eps p q f m L₀ depth j mFactor mRhs : ℕ) : Bool :=
  if Nat.ble 1 b && Nat.ble 1 c.u && Nat.ble (Nat.mul c.Wz b) 144500 && c.zuLong &&
     Nat.ble rc.v33 s && (if isDeep then Nat.ble 8880 s else Nat.ble (Nat.mul 40 b) (Nat.add s 40)) &&
     Nat.ble k κ && Nat.ble (Nat.mul 2890060 q) (Nat.mul p s) then
    lnU (mvR c rc b s 144503 63003) fun y =>
    if Nat.ble (Nat.mul y mFactor) mRhs then
      lnU (hvR c rc b s) fun h =>
      if Nat.ble 1 h && Nat.ble 1 k && Nat.ble 1 c.d720 && Nat.ble 1 f then
        lnU (mvR c rc b s c.Wr c.Wt) fun cmv =>
        lnU (occFast 144500 63000 b c.u c.Wr c.Wt c.Wz) fun A =>
        lnU (Nat.add (Nat.add y eps) (Nat.mul c.Wz cmv)) fun zArg =>
        lnU (Nat.mul h h) fun h2 =>
        lnU (Nat.mul 17280 h2) fun nh =>
        if Nat.ble j 2 then centeredFast A h2 nh k cmv zArg c.d720 f κ depth
        else splitFast A nh k cmv zArg c.d720 f κ depth (Nat.sub j 2) m
      else false
    else false
  else false

private theorem gateCore_extract {W : Trial} {foreign isDeep : Bool}
    {u vMax vVal b s k κ eps p q f m L₀ j mFactor mRhs : ℕ}
    (hres : gateCore (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) isDeep b s k κ eps p q f m L₀
      (Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1) j mFactor mRhs = true) :
    0 < b ∧ 0 < u ∧ W.z * b ≤ 144500 ∧ W.z * u ≤ 63000 ∧ 33 * vVal ≤ s ∧
    (if isDeep then 8880 ≤ s else 40 * b ≤ s + 40) ∧ k ≤ κ ∧ 144503 * 20 * q ≤ p * s ∧
    mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s 144503 63003 * mFactor ≤ mRhs ∧
    validI (occI 144500 63000 b u W.r W.t W.z)
      (hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s) k
      (mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s W.r W.t)
      (mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s 144503 63003 + eps +
        W.z * mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s W.r W.t)
      (720 * prize W foreign u) f κ (depthBound 144500 W.r W.z L₀) m j := by
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWt : (mkRowCoverCtx W foreign u vMax).Wt = W.t := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W foreign u vMax).d720 = 720 * prize W foreign u := rfl
  unfold gateCore at hres; simp only [lnU_eq] at hres
  generalize hstep_b : (if isDeep then Nat.ble 8880 s else Nat.ble (Nat.mul 40 b) (Nat.add s 40)) = sb at hres
  split at hres
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq, hu_c, hWz] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hb, hu⟩, hzb⟩, hzu⟩, hs⟩, hstep⟩, hkκ⟩, hhoriz⟩ := h1
    have hzu' : W.z * u ≤ 63000 := by simpa only [mkRowCoverCtx, Nat.ble_eq, fMul_eq] using hzu
    have hs' : 33 * vVal ≤ s := by simpa only [mkRateCtx, fMul_eq] using hs
    have hstep' : if isDeep then 8880 ≤ s else 40 * b ≤ s + 40 := by
      rw [← hstep_b] at hstep
      cases isDeep <;> simpa only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq, fAdd_eq, fMul_eq] using hstep
    have hhoriz' : 144503 * 20 * q ≤ p * s := by omega
    split at hres
    · rename_i hmarg
      rw [Nat.ble_eq, fMul_eq] at hmarg
      split at hres
      · rename_i hpos
        simp only [Bool.and_eq_true, Nat.ble_eq, hd720] at hpos
        obtain ⟨⟨⟨hhp, hkp⟩, hdp⟩, hfp⟩ := hpos
        have hocc : occFast 144500 63000 b u W.r W.t W.z = occI 144500 63000 b u W.r W.t W.z :=
          occFast_eq hb hu hzb hzu' W.r W.t
        have hdep : Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1 =
            depthBound 144500 W.r W.z L₀ := rfl
        set hval := hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u vVal) b s
        have hh2 : Nat.mul hval hval = hval * hval := rfl
        have hnh : Nat.mul 17280 (Nat.mul hval hval) = normI hval := by unfold normI; simp only [fMul_eq]; ring
        refine ⟨hb, hu, hzb, hzu', hs', hstep', hkκ, hhoriz', hmarg, hhp, hkp, hdp, hfp, ?_⟩
        rw [hWr, hWt, hWz, hu_c, hd720, hdep, hocc] at hres
        by_cases hj : j ≤ 2
        · rw [if_pos hj]; rw [if_pos (Nat.ble_eq.mpr hj)] at hres
          exact centeredFast_sound hkp hfp hh2 hnh hres
        · rw [if_neg hj]
          have hjb : ¬(Nat.ble j 2 = true) := by rw [Nat.ble_eq]; exact hj
          rw [if_neg hjb] at hres
          exact splitFast_sound hhp hkp hfp hnh hres
      · cases hres
    · cases hres
  · cases hres

private def windowCoreGen (c : RowCoverCtx) (rc : RateCtx) (mode : ℕ) (D : Window) (f firstAdj : ℕ) : Bool :=
  if Nat.ble D.hi 295 && Nat.ble 1 D.eps then
    lnU (mvR c rc D.lo D.left D.lo c.u) fun kLo =>
    lnU (mvR c rc D.hi D.right D.hi c.u) fun kHi =>
    lnU (fMax kLo kHi) fun κ =>
    lnU (fMin D.left D.right) fun s =>
    lnU (fMax rc.p2890v (Nat.mul 63003 s)) fun p =>
    lnU (Nat.mul s rc.vU) fun q =>
    if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p rc.vU) then
      lnU (Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add D.lo c.Wr)) 1) fun depth =>
      lnU (if Nat.beq mode 0 then
             Nat.mul 117820 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul κ f)))
           else
             Nat.mul 117820 (Nat.mul p (fMin (Nat.add (Nat.mul 6 c.d720) (Nat.mul (Nat.mul 3 κ) f))
                                             (Nat.add (Nat.mul 12 c.d720) (Nat.mul κ f))))) fun mFactor =>
      lnU (Nat.mul (Nat.mul (Nat.mul D.eps D.eps) f)
                   (Nat.mul (Nat.mul q (if Nat.beq mode 0 then 2 else 6)) f)) fun mRhs =>
      let isDeep := Nat.beq mode 2
      gateCore c rc isDeep D.lo D.left kLo κ D.eps p q f D.hi D.lo depth firstAdj mFactor mRhs &&
      gateCore c rc isDeep D.hi D.right kHi κ D.eps p q f D.hi D.lo depth D.last mFactor mRhs
    else false
  else false

private def windowCore (c : RowCoverCtx) (rc : RateCtx) (mode : ℕ) (D : Window) (f firstAdj : ℕ) : Bool :=
  match D with
  | ⟨lo, hi, left, right, eps, first, last⟩ =>
    if Nat.beq lo hi && Nat.beq left right && Nat.beq firstAdj last then
      if Nat.ble hi 295 && Nat.ble 1 eps then
        lnU (mvR c rc lo left lo c.u) fun kLo =>
        lnU (fMax rc.p2890v (Nat.mul 63003 left)) fun p =>
        lnU (Nat.mul left rc.vU) fun q =>
        if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p rc.vU) then
          lnU (Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add lo c.Wr)) 1) fun depth =>
          lnU (if Nat.beq mode 0 then
                 Nat.mul 117820 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul kLo f)))
               else
                 Nat.mul 117820 (Nat.mul p (fMin (Nat.add (Nat.mul 6 c.d720) (Nat.mul (Nat.mul 3 kLo) f))
                                                 (Nat.add (Nat.mul 12 c.d720) (Nat.mul kLo f))))) fun mFactor =>
          lnU (Nat.mul (Nat.mul (Nat.mul eps eps) f)
                       (Nat.mul (Nat.mul q (if Nat.beq mode 0 then 2 else 6)) f)) fun mRhs =>
          gateCore c rc (Nat.beq mode 2) lo left kLo kLo eps p q f hi lo depth firstAdj mFactor mRhs
        else false
      else false
    else windowCoreGen c rc mode ⟨lo, hi, left, right, eps, first, last⟩ f firstAdj

private theorem windowCore_eq_gen (c : RowCoverCtx) (rc : RateCtx) (mode : ℕ) (D : Window) (f firstAdj : ℕ) :
    windowCore c rc mode D f firstAdj = windowCoreGen c rc mode D f firstAdj := by
  rcases D with ⟨lo, hi, left, right, eps, first, last⟩
  unfold windowCore; dsimp only
  by_cases hsing : (Nat.beq lo hi && Nat.beq left right && Nat.beq firstAdj last) = true
  · rw [if_pos hsing]
    simp only [Bool.and_eq_true, Nat.beq_eq] at hsing
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsing
    unfold windowCoreGen
    simp only [lnU_eq, fMax_eq, fMin_eq, max_self, min_self, Bool.and_self]
  · rw [if_neg hsing]

private theorem windowCore_sound0 {W : Trial} {foreign : Bool} {u vMax f : ℕ} {D : Window}
    (hres : windowCore (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (vRate u)) 0 D f D.first = true) :
    windowI D u W.r W.t W.z (prize W foreign u) f := by
  rw [windowCore_eq_gen] at hres
  unfold windowCoreGen at hres; simp only [lnU_eq] at hres
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W foreign u vMax).d720 = 720 * prize W foreign u := rfl
  rw [hu_c, hWr, hWz] at hres
  split at hres
  · rename_i h1; simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    split at hres
    · rename_i h2; simp only [Bool.and_eq_true, Nat.ble_eq, fMul_eq] at h2
      rw [Bool.and_eq_true] at hres
      have g1 := gateCore_extract hres.1
      have g2 := gateCore_extract hres.2
      have hκ : fMax (mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (vRate u)) D.lo D.left D.lo u)
                     (mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u (vRate u)) D.hi D.right D.hi u) =
                max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvR_base_eq, mvR_base_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRateCtx u (vRate u)).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * vRate u) (63003 * min D.left D.right) := by rw [fMax_eq]; rfl
      have hq : min D.left D.right * (mkRateCtx u (vRate u)).vU = min D.left D.right * vRate u := rfl
      have hv_c : (mkRateCtx u (vRate u)).vU = vRate u := rfl
      unfold windowI; dsimp only; refine ⟨h1.1, h1.2, ?_, ?_⟩
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g1
        simp only [hd720, show Nat.beq 0 0 = true from rfl, ↓reduceIte, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval
        simp only [mvR_base_eq] at hmarg hkκ; simp only [mvR_base_eq, hvR_base_eq, fSub_eq] at hval
        rw [hs, hp, hq, hv_c] at h2
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have : mv D.lo u D.left 144503 63003 * (117820 * (max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f))) =
          117820 * mv D.lo u D.left 144503 63003 * max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * vRate u * 2 * f) =
          D.eps ^ 2 * f * (min D.left D.right * vRate u * 2 * f) := by ring
        rw [← this, ← hR]; exact hmarg
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g2
        simp only [hd720, show Nat.beq 0 0 = true from rfl, ↓reduceIte, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval
        simp only [mvR_base_eq] at hmarg hkκ; simp only [mvR_base_eq, hvR_base_eq, fSub_eq] at hval
        rw [hs, hp, hq, hv_c] at h2
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have : mv D.hi u D.right 144503 63003 * (117820 * (max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f))) =
          117820 * mv D.hi u D.right 144503 63003 * max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * vRate u * 2 * f) =
          D.eps ^ 2 * f * (min D.left D.right * vRate u * 2 * f) := by ring
        rw [← this, ← hR]; exact hmarg
    · cases hres
  · cases hres

private theorem windowCore_sound1 {W : Trial} {u vMax f : ℕ} {D : Window}
    (hres : windowCore (mkRowCoverCtx W false u vMax) (mkRateCtx u (MidvRate u)) 1 D f (Nat.sub D.first 500) = true) :
    reserveWindow { D with first := D.first - 500 } u W.r W.t W.z (W.price u) f := by
  rw [windowCore_eq_gen] at hres
  unfold windowCoreGen at hres; simp only [lnU_eq] at hres
  have hWr : (mkRowCoverCtx W false u vMax).Wr = W.r := rfl
  have hWz : (mkRowCoverCtx W false u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W false u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W false u vMax).d720 = 720 * W.price u := rfl
  rw [hu_c, hWr, hWz] at hres
  split at hres
  · rename_i h1; simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    split at hres
    · rename_i h2; simp only [Bool.and_eq_true, Nat.ble_eq, fMul_eq] at h2
      rw [Bool.and_eq_true] at hres
      have g1 := gateCore_extract hres.1
      have g2 := gateCore_extract hres.2
      have hκ : fMax (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u (MidvRate u)) D.lo D.left D.lo u)
                     (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u (MidvRate u)) D.hi D.right D.hi u) =
                max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvR_mid_eq, mvR_mid_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRateCtx u (MidvRate u)).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) := by rw [fMax_eq]; rfl
      have hq : min D.left D.right * (mkRateCtx u (MidvRate u)).vU = min D.left D.right * MidvRate u := rfl
      have hv_c : (mkRateCtx u (MidvRate u)).vU = MidvRate u := rfl
      unfold reserveWindow; dsimp only; refine ⟨h1.1, h1.2, ?_, ?_⟩
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g1
        simp only [hd720, show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_mid_eq] at hmarg hkκ; simp only [mvR_mid_eq, hvR_mid_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Midmv D.lo u D.left 144503 63003 * (117820 * (max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f))) =
          117820 * Midmv D.lo u D.left 144503 63003 * max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * MidvRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * MidvRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g2
        simp only [hd720, show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_mid_eq] at hmarg hkκ; simp only [mvR_mid_eq, hvR_mid_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Midmv D.hi u D.right 144503 63003 * (117820 * (max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f))) =
          117820 * Midmv D.hi u D.right 144503 63003 * max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * MidvRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * MidvRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
    · cases hres
  · cases hres

private theorem windowCore_sound3 {W : Trial} {u vMax f : ℕ} {D : Window}
    (hleft : silverFloor u*20 ≤ D.left) (hright : silverFloor u*20 ≤ D.right)
    (hres : windowCore (mkRowCoverCtx W false u vMax) (mkRateCtx u (SilvervRate u)) 1 D f (Nat.sub D.first 1500) = true) :
    silverInterval { D with first := D.first - 1500 } u W.r W.t W.z (W.price u) f := by
  rw [windowCore_eq_gen] at hres
  unfold windowCoreGen at hres; simp only [lnU_eq] at hres
  have hWr : (mkRowCoverCtx W false u vMax).Wr = W.r := rfl
  have hWz : (mkRowCoverCtx W false u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W false u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W false u vMax).d720 = 720 * W.price u := rfl
  rw [hu_c, hWr, hWz] at hres
  split at hres
  · rename_i h1; simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    split at hres
    · rename_i h2; simp only [Bool.and_eq_true, Nat.ble_eq, fMul_eq] at h2
      rw [Bool.and_eq_true] at hres
      have g1 := gateCore_extract hres.1
      have g2 := gateCore_extract hres.2
      have hκ : fMax (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u (SilvervRate u)) D.lo D.left D.lo u)
                     (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u (SilvervRate u)) D.hi D.right D.hi u) =
                max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvR_silver_eq, mvR_silver_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRateCtx u (SilvervRate u)).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * SilvervRate u) (63003 * min D.left D.right) := by rw [fMax_eq]; rfl
      have hq : min D.left D.right * (mkRateCtx u (SilvervRate u)).vU = min D.left D.right * SilvervRate u := rfl
      have hv_c : (mkRateCtx u (SilvervRate u)).vU = SilvervRate u := rfl
      unfold silverInterval; dsimp only; refine ⟨hleft, hright, h1.1, h1.2, ?_, ?_⟩
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g1
        simp only [hd720, show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_silver_eq] at hmarg hkκ; simp only [mvR_silver_eq, hvR_silver_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Silvermv D.lo u D.left 144503 63003 * (117820 * (max (144503 * 20 * SilvervRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f))) =
          117820 * Silvermv D.lo u D.left 144503 63003 * max (144503 * 20 * SilvervRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * SilvervRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * SilvervRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
      · obtain ⟨hb, hu, hzb, hzu, h33, h40, hkκ, hhor, hmarg, hval⟩ := g2
        simp only [hd720, show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_silver_eq] at hmarg hkκ; simp only [mvR_silver_eq, hvR_silver_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, h33, by simpa using h40, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Silvermv D.hi u D.right 144503 63003 * (117820 * (max (144503 * 20 * SilvervRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f))) =
          117820 * Silvermv D.hi u D.right 144503 63003 * max (144503 * 20 * SilvervRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Silvermv D.lo u D.left D.lo u) (Silvermv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * SilvervRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * SilvervRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
    · cases hres
  · cases hres

private def coverLoop (c : RowCoverCtx) : ℕ → ℕ → List Window → Bool
  | l, _, [] => Nat.ble (Nat.add c.vMax 1) l
  | l, lightAt, D :: L =>
    if Nat.ble D.lo l then
      if c.foreign then
        let ok := if Nat.beq D.first 0 then belowFast c D.hi
                  else windowCore c c.rc 0 D 13881552400 D.first
        if ok then coverLoop c (Nat.add D.hi 1) 0 L else false
      else if Nat.ble 1500 D.first then
        if Nat.ble c.u 128 && compactFast D.lo c.u &&
           (Nat.ble 28 c.u || Nat.ble D.hi 220) && Nat.ble (silverFloor c.u*20) D.left &&
           Nat.ble (silverFloor c.u*20) D.right &&
           withRateCtx c.u (SilvervRate c.u) (fun rc => windowCore c rc 1 D (graphFee (silverFee c.u)) (Nat.sub D.first 1500)) then
          coverLoop c (Nat.add D.hi 1) lightAt L
        else false
      else if Nat.ble 500 D.first then
        if Nat.ble c.u 128 && compactFast D.lo c.u && Nat.ble 188 (midsRateFast D.lo c.u) &&
           withRateCtx c.u (midVFast c.u) (fun rc => windowCore c rc 1 D 3837360000 (Nat.sub D.first 500)) then
          coverLoop c (Nat.add D.hi 1) lightAt L
        else false
      else
        let hasLight :=
          if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true
          else lightFast c D.lo
        if hasLight then
          let fee := if Nat.ble D.hi 248 then c.fTier else 7736200000
          if windowCore c c.rc 0 D fee D.first then
            let nextLight := if Nat.ble 1 lightAt then lightAt else D.lo
            coverLoop c (Nat.add D.hi 1) nextLight L
          else false
        else
          if windowCore c c.rc 0 D 13881552400 D.first then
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
    unfold coverLoop at h; rw [Nat.ble_eq, fAdd_eq] at h
    change vMax + 1 ≤ l at h; omega
  | cons D L ih =>
    intro l lightAt hLA h hl hv
    unfold coverLoop at h; dsimp only at h
    split at h
    · rename_i hlo; rw [Nat.ble_eq] at hlo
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
            · have hWs := (windowCore_sound0 hW).sound hu (hlo.trans hl) hle
              have hsq : ((117820 : ℚ) ^ 2) = ((13881552400 : ℕ) : ℚ) := by norm_num
              rw [allowed, if_pos rfl]; exact Or.inr (by unfold Plain; rwa [hsq])
            · exact ih (D.hi + 1) 0 (by intro h0; omega) h hgt hv
          · cases h
      | false =>
        have hff : (mkRowCoverCtx W false u vMax).foreign = false := rfl
        rw [hff, if_neg (by decide)] at h
        split at h
        · rename_i h1000
          rw [Nat.ble_eq] at h1000
          split at h
          · rename_i hD
            rcases le_or_gt b D.hi with hle | hgt
            · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, withRateCtx_eq] at hD
              have hhw : silverWindow W u D := by
                unfold silverWindow; rw [if_pos h1000]
                obtain ⟨⟨⟨⟨⟨hu₀,hc⟩,ht⟩,hl'⟩,hr'⟩,hw⟩:=hD
                exact ⟨hu₀, compactFast_sound hc, by change 28≤u ∨ D.hi≤220 at ht; omega, windowCore_sound3 hl' hr' hw⟩
              exact hhw.sound hu (hlo.trans hl) hle
            · exact ih (D.hi + 1) lightAt hLA h hgt hv
          · cases h
        · split at h
          · rename_i h500
            rw [Nat.ble_eq] at h500
            split at h
            · rename_i hR
              rcases le_or_gt b D.hi with hle | hgt
              · simp only [Bool.and_eq_true, Nat.ble_eq, withRateCtx_eq, midVFast_eq, midsRateFast_eq] at hR
                have hgf : (3837360000 : ℕ) = graphFee 270 := by decide
                rw [hgf] at hR
                have hew : extraWindow W u D := by
                  unfold extraWindow; rw [if_pos h500]
                  exact ⟨hR.1.1.1, compactFast_sound hR.1.1.2, hR.1.2, windowCore_sound1 hR.2⟩
                exact hew.sound hu (hlo.trans hl) hle
              · exact ih (D.hi + 1) lightAt hLA h hgt hv
            · cases h
          · cases hL : (if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true else lightFast (mkRowCoverCtx W false u vMax) D.lo)
            · rw [hL, if_neg (by decide)] at h
              split at h
              · rename_i hW
                rcases le_or_gt b D.hi with hle | hgt
                · have hWs := (windowCore_sound0 hW).sound hu (hlo.trans hl) hle
                  have hsq : ((117820 : ℚ) ^ 2) = ((13881552400 : ℕ) : ℚ) := by norm_num
                  exact Or.inr (Or.inl (by unfold Plain; rwa [hsq]))
                · exact ih (D.hi + 1) lightAt hLA h hgt hv
              · cases h
            · rw [hL, if_pos rfl] at h
              generalize hfee_eq : (if Nat.ble D.hi 248 then (mkRowCoverCtx W false u vMax).fTier else 7736200000) = fee at h
              split at h
              · rename_i hW
                rcases le_or_gt b D.hi with hle | hgt
                · have hDb : D.lo ≤ b := hlo.trans hl
                  have hWs := (windowCore_sound0 hW).sound hu hDb hle
                  have hfee : fee = tierFee D.hi u := hfee_eq.symm.trans (tierFee_split D.hi u)
                  rw [hfee] at hWs
                  have hShort : (occupancy 7619 3284 b u W.r W.t W.z 7619 : ℚ) < shortSum := by
                    split at hL
                    · rename_i hreuse
                      simp only [Bool.and_eq_true, Nat.ble_eq] at hreuse
                      exact lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width (hreuse.2.trans hDb) ..)) (hLA hreuse.1)
                    · exact (lightFast_sound hL).sound hDb
                  exact Or.inr (Or.inr ⟨hShort, D.hi, hle, hWs⟩)
                · have hNext : 0 < (if Nat.ble 1 lightAt then lightAt else D.lo) →
                      (occupancy 7619 3284 (if Nat.ble 1 lightAt then lightAt else D.lo) u W.r W.t W.z 7619 : ℚ) < shortSum := by
                    by_cases h1 : 1 ≤ lightAt
                    · rw [if_pos (Nat.ble_eq.mpr h1)]; exact hLA
                    · have h1b : ¬(Nat.ble 1 lightAt = true) := by rw [Nat.ble_eq]; exact h1
                      rw [if_neg h1b]; intro _
                      have hreuse : ¬((Nat.ble 1 lightAt && Nat.ble lightAt D.lo) = true) := by
                        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
                      rw [if_neg hreuse] at hL
                      exact (lightFast_sound hL).sound le_rfl
                  exact ih (D.hi + 1) _ hNext h hgt hv
              · cases h
    · cases h

def compressedHome (W : Trial) (u v l : ℕ) (L : List Window) :=
  if L.all (fun D => Nat.ble D.first 499) then
    withRowCoverCtx W false u v (fun c => coverLoop c l 0 L)
  else highCover W u v l L

theorem compressedHome.sound (h : compressedHome W u v l L = true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  unfold compressedHome at h
  split at h
  · rw [withRowCoverCtx_eq] at h
    exact coverLoop_sound hu L l 0 (by intro h0;omega) h hl hb
  exact highCover.sound h hu hl hb

def compressedScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => compressedHome W i (limitA W a) (lowerI W false i) L &&
    compressedScan W a v (i+1) M

theorem compressedScan.sound {M : List (List Window)} (h : compressedScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [compressedScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [compressedScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact compressedHome.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def speedTax (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && compressedScan W a v 3 M

theorem speedTax.sound {M : List (List Window)} (h : speedTax W a v M = true) :
    Taxed W a v := by
  simp only [speedTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨hc,hp,?_⟩
  exact fun _ _ hu => compressedScan.sound hs hu hu

def silverHome (W : Trial) (u v l : ℕ) (L : List Window) :=
  withRowCoverCtx W false u v (fun c => coverLoop c l 0 L)

theorem silverHome.sound (h : silverHome W u v l L = true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  unfold silverHome at h
  rw [withRowCoverCtx_eq] at h
  exact coverLoop_sound hu L l 0 (by intro h0;omega) h hl hb

def silverFastScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => silverHome W i (limitA W a) (lowerI W false i) L &&
    silverFastScan W a v (i+1) M

theorem silverFastScan.sound {M : List (List Window)} (h : silverFastScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [silverFastScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [silverFastScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact silverHome.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def silverFastTax (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && silverFastScan W a v 3 M

theorem silverFastTax.sound {M : List (List Window)} (h : silverFastTax W a v M = true) :
    Taxed W a v := by
  simp only [silverFastTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨hc,hp,?_⟩
  exact fun _ _ hu => silverFastScan.sound hs hu hu

end Pine71.Tests
end
end UnitTaxRapid

section UnitRapidTrim
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Pine71.Tests
open Raw Layers Census
variable {W : Trial} {a v b u i : ℕ}

def speedTrim (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && compressedScan W a v 3 M

theorem speedTrim.sound {M : List (List Window)} (h : speedTrim W a v M = true) :
    Trimmed W a v := by
  simp only [speedTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤295 at hb
    change u+W.t≤128 at ht
    have hh : u-3 < 126 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  exact fun _ _ hu => compressedScan.sound hs hu hu
end Pine71.Tests
end
end UnitRapidTrim
