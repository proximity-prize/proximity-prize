import ProximityPrize.SubmissionLower.P16QuinticRelation
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000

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

private theorem deepV_eq (u : ℕ) : DeepvRate u = 193 := by unfold DeepvRate; split <;> rfl

private theorem hvR_deep_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u 193) b s = Deephv b u s := by
  unfold hvR mkRowCoverCtx mkRateCtx Deephv; rw [deepV_eq]; dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private theorem mvR_deep_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvR (mkRowCoverCtx W foreign u vMax) (mkRateCtx u 193) b s a w = Deepmv b u s a w := by
  unfold mvR mkRowCoverCtx mkRateCtx Deepmv; rw [deepV_eq]; dsimp only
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
  Nat.ble (Nat.add (Nat.mul (occFast 348 151 l u 0 0 0) 46213) 1) 393219273554

private theorem compactFast_sound {l u : ℕ} (h : compactFast l u = true) : compactI l u := by
  unfold compactFast at h
  simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq] at h
  obtain ⟨⟨hl, hu⟩, ho⟩ := h
  rw [occFast_eq hl hu (by simp) (by simp)] at ho
  exact ⟨hl, hu, by omega⟩

private theorem tierFee_split (y u : ℕ) :
    (if Nat.ble y 248 then tierFee 248 u else 7718000000) = tierFee y u := by
  cases h : Nat.ble y 248
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte, tierFee]; rw [if_neg (by omega)]
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte, tierFee]
    by_cases hu : 15 ≤ u ∧ u ≤ 107 <;> simp [h, hu]

private def belowFast (c : RowCoverCtx) (b : ℕ) : Bool :=
  lnU (fMax c.rc.v33 (Nat.mul 40 (Nat.sub b 1))) fun s =>
  Nat.ble (Nat.add (Nat.mul 13874484100 (mvR c c.rc b s b c.u)) 1) c.d720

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
  have hsq : (117790 : ℕ) ^ 2 = 13874484100 := by decide
  rw [hsq]; omega

private def lightFast (c : RowCoverCtx) (l : ℕ) : Bool :=
  Nat.ble 1 l && Nat.ble 1 c.u &&
  let occ :=
    if c.zuShort && Nat.ble (Nat.mul c.Wz l) 7619 then
      occFast 7619 3284 l c.u c.Wr c.Wt c.Wz
    else occFast 7619 3284 l c.u 0 0 0
  Nat.ble (Nat.add (Nat.mul occ 46204) 1) 13585919402752646752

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
  if Nat.ble (Nat.add (Nat.add A b) 2) 788332775752267071935 then
    lnU (Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 788332775752267071935 A) b) 2) d) (Nat.mul κ f)) fun t =>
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
    if Nat.ble (Nat.add (Nat.add A b) 2) 788332775752267071935 then
      lnU (Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 788332775752267071935 A) b) 2) d) (Nat.mul κ f)) fun t =>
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
  if Nat.ble D.hi 275 && Nat.ble 1 D.eps then
    lnU (mvR c rc D.lo D.left D.lo c.u) fun kLo =>
    lnU (mvR c rc D.hi D.right D.hi c.u) fun kHi =>
    lnU (fMax kLo kHi) fun κ =>
    lnU (fMin D.left D.right) fun s =>
    lnU (fMax rc.p2890v (Nat.mul 63003 s)) fun p =>
    lnU (Nat.mul s rc.vU) fun q =>
    if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p rc.vU) then
      lnU (Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add D.lo c.Wr)) 1) fun depth =>
      lnU (if Nat.beq mode 0 then
             Nat.mul 117790 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul κ f)))
           else
             Nat.mul 117790 (Nat.mul p (fMin (Nat.add (Nat.mul 6 c.d720) (Nat.mul (Nat.mul 3 κ) f))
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
      if Nat.ble hi 275 && Nat.ble 1 eps then
        lnU (mvR c rc lo left lo c.u) fun kLo =>
        lnU (fMax rc.p2890v (Nat.mul 63003 left)) fun p =>
        lnU (Nat.mul left rc.vU) fun q =>
        if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p rc.vU) then
          lnU (Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add lo c.Wr)) 1) fun depth =>
          lnU (if Nat.beq mode 0 then
                 Nat.mul 117790 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul kLo f)))
               else
                 Nat.mul 117790 (Nat.mul p (fMin (Nat.add (Nat.mul 6 c.d720) (Nat.mul (Nat.mul 3 kLo) f))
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
        have : mv D.lo u D.left 144503 63003 * (117790 * (max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f))) =
          117790 * mv D.lo u D.left 144503 63003 * max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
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
        have : mv D.hi u D.right 144503 63003 * (117790 * (max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
          (2 * (720 * prize W foreign u) + max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) * f))) =
          117790 * mv D.hi u D.right 144503 63003 * max (144503 * 20 * vRate u) (63003 * min D.left D.right) *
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
        have hL : Midmv D.lo u D.left 144503 63003 * (117790 * (max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f))) =
          117790 * Midmv D.lo u D.left 144503 63003 * max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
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
        have hL : Midmv D.hi u D.right 144503 63003 * (117790 * (max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f))) =
          117790 * Midmv D.hi u D.right 144503 63003 * max (144503 * 20 * MidvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * MidvRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * MidvRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
    · cases hres
  · cases hres

private theorem windowCore_sound2 {W : Trial} {u vMax f : ℕ} {D : Window}
    (hres : windowCore (mkRowCoverCtx W false u vMax) (mkRateCtx u 193) 2 D f (Nat.sub D.first 1000) = true) :
    deepWindow { D with first := D.first - 1000 } u W.r W.t W.z (W.price u) f := by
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
      have hκ : fMax (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u 193) D.lo D.left D.lo u)
                     (mvR (mkRowCoverCtx W false u vMax) (mkRateCtx u 193) D.hi D.right D.hi u) =
                max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvR_deep_eq, mvR_deep_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRateCtx u 193).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * DeepvRate u) (63003 * min D.left D.right) := by rw [fMax_eq, deepV_eq]; rfl
      have hq : min D.left D.right * (mkRateCtx u 193).vU = min D.left D.right * DeepvRate u := by rw [deepV_eq]; rfl
      have hv_c : (mkRateCtx u 193).vU = DeepvRate u := by rw [deepV_eq]; rfl
      unfold deepWindow; dsimp only; refine ⟨h1.1, h1.2, ?_, ?_⟩
      · obtain ⟨hb, hu, hzb, hzu, h33, h88, hkκ, hhor, hmarg, hval⟩ := g1
        simp only [hd720, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 2 = true from rfl,
          Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg h88
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_deep_eq] at hmarg hkκ; simp only [mvR_deep_eq, hvR_deep_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, by rwa [deepV_eq], h88, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Deepmv D.lo u D.left 144503 63003 * (117790 * (max (144503 * 20 * DeepvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f))) =
          117790 * Deepmv D.lo u D.left 144503 63003 * max (144503 * 20 * DeepvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * DeepvRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * DeepvRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
      · obtain ⟨hb, hu, hzb, hzu, h33, h88, hkκ, hhor, hmarg, hval⟩ := g2
        simp only [hd720, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 2 = true from rfl,
          Bool.false_eq_true, ↓reduceIte, fMin_eq, fAdd_eq, fMul_eq] at hmarg h88
        simp only [hκ, hs, hp, hq, fMul_eq] at hkκ hhor hmarg hval; rw [hs, hp, hq, hv_c] at h2
        simp only [mvR_deep_eq] at hmarg hkκ; simp only [mvR_deep_eq, hvR_deep_eq, fSub_eq] at hval
        refine ⟨hb, hu, hzb, hzu, by rwa [deepV_eq], h88, hkκ, h2.1, hhor, h2.2, ?_, hval⟩
        have hL : Deepmv D.hi u D.right 144503 63003 * (117790 * (max (144503 * 20 * DeepvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f))) =
          117790 * Deepmv D.hi u D.right 144503 63003 * max (144503 * 20 * DeepvRate u) (63003 * min D.left D.right) *
          min (6 * (720 * W.price u) + 3 * max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f)
              (12 * (720 * W.price u) + max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u) * f) := by ring
        have hR : D.eps * D.eps * f * (min D.left D.right * DeepvRate u * 6 * f) =
          D.eps ^ 2 * f * (min D.left D.right * DeepvRate u * 6 * f) := by ring
        rw [← hL, ← hR]; exact hmarg
    · cases hres
  · cases hres

private def coverLoop (c : RowCoverCtx) : ℕ → ℕ → List Window → Bool
  | l, _, [] => Nat.ble (Nat.add c.vMax 1) l
  | l, lightAt, D :: L =>
    if Nat.ble D.lo l then
      if c.foreign then
        let ok := if Nat.beq D.first 0 then belowFast c D.hi
                  else windowCore c c.rc 0 D 13874484100 D.first
        if ok then coverLoop c (Nat.add D.hi 1) 0 L else false
      else if Nat.ble 1000 D.first then
        if Nat.ble c.u 120 && compactFast D.lo c.u &&
           withRateCtx c.u 193 (fun rc => windowCore c rc 2 D 2926288600 (Nat.sub D.first 1000)) then
          coverLoop c (Nat.add D.hi 1) lightAt L
        else false
      else if Nat.ble 500 D.first then
        if Nat.ble c.u 120 && compactFast D.lo c.u && Nat.ble 188 (midsRateFast D.lo c.u) &&
           withRateCtx c.u (midVFast c.u) (fun rc => windowCore c rc 1 D 3830267000 (Nat.sub D.first 500)) then
          coverLoop c (Nat.add D.hi 1) lightAt L
        else false
      else
        let hasLight :=
          if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true
          else lightFast c D.lo
        if hasLight then
          let fee := if Nat.ble D.hi 248 then c.fTier else 7718000000
          if windowCore c c.rc 0 D fee D.first then
            let nextLight := if Nat.ble 1 lightAt then lightAt else D.lo
            coverLoop c (Nat.add D.hi 1) nextLight L
          else false
        else
          if windowCore c c.rc 0 D 13874484100 D.first then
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
              have hsq : ((117790 : ℚ) ^ 2) = ((13874484100 : ℕ) : ℚ) := by norm_num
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
            · simp only [Bool.and_eq_true, Nat.ble_eq, withRateCtx_eq] at hD
              have hgf : (2926288600 : ℕ) = graphFee 166 := by decide
              rw [hgf] at hD
              have hhw : highWindow W u D := by
                unfold highWindow; rw [if_pos h1000]
                exact ⟨hD.1.1, compactFast_sound hD.1.2, windowCore_sound2 hD.2⟩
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
                have hgf : (3830267000 : ℕ) = graphFee 270 := by decide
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
                  have hsq : ((117790 : ℚ) ^ 2) = ((13874484100 : ℕ) : ℚ) := by norm_num
                  exact Or.inr (Or.inl (by unfold Plain; rwa [hsq]))
                · exact ih (D.hi + 1) lightAt hLA h hgt hv
              · cases h
            · rw [hL, if_pos rfl] at h
              generalize hfee_eq : (if Nat.ble D.hi 248 then (mkRowCoverCtx W false u vMax).fTier else 7718000000) = fee at h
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
  withRowCoverCtx W false u v fun c => coverLoop c l 0 L

theorem compressedHome.sound (h : compressedHome W u v l L = true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  unfold compressedHome at h; rw [withRowCoverCtx_eq] at h
  exact coverLoop_sound hu L l 0 (by intro h0; omega) h hl hb

def compressedAway (W : Trial) (_foreign : Bool) (u v l : ℕ) (L : List Window) :=
  withRowCoverCtx W true u v fun c => coverLoop c l 0 L

theorem compressedAway.sound (h : compressedAway W true u v l L = true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : allowed W true u b := by
  unfold compressedAway at h; rw [withRowCoverCtx_eq] at h
  exact coverLoop_sound hu L l 0 (by intro h0; omega) h hl hb

def compressedScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => compressedHome W i (limitA W a) (lowerI W false i) L &&
    compressedScan W a v (i+1) M

theorem compressedScan.sound {M : List (List Window)} (h : compressedScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil => rw [compressedScan,decide_eq_true_eq] at h; omega
  | cons M N ih =>
    rw [compressedScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact compressedHome.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def compressedSmall (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (v < 2*i)
  | i,L::M => compressedAway W true i (a/2) ((i+2)/3) L && compressedSmall W a v (i+1) M

theorem compressedSmall.sound {M : List (List Window)} (h : compressedSmall W a v i M = true)
    (hi : i ≤ u) (hu : 3≤u) (he : u≤3*b) (ha : 2*b≤a) (hv : 2*u≤v) :
    allowed W true u b := by
  induction M generalizing i with
  | nil => rw [compressedSmall,decide_eq_true_eq] at h; omega
  | cons L M ih =>
    rw [compressedSmall,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact compressedAway.sound h.1 hu (by omega) (by omega)
    exact ih h.2 hi'

def speedTax (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && compressedScan W a v 3 M && compressedSmall W a v 3 N

theorem speedTax.sound {M N : List (List Window)} (h : speedTax W a v M N = true) :
    Taxed W a v := by
  simp only [speedTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he _ _ hb ht
    exact compressedSmall.sound hf hu hu he hb ht
  exact fun _ _ hu => compressedScan.sound hs hu hu

end Pine71.Tests
end
end UnitTaxRapid

section UnitRapidTrim
set_option maxHeartbeats 3200000
noncomputable section
namespace Pine71.Tests
open Raw Layers Census
variable {W : Trial} {a v b u i : ℕ}

def speedTrim (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && compressedScan W a v 3 M && compressedSmall W (275-W.r) (120-W.t) 3 N

theorem speedTrim.sound {M N : List (List Window)} (h : speedTrim W a v M N = true) :
    Trimmed W a v := by
  simp only [speedTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb; change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    change 2*b+W.r≤275 at hb; change 2*u+W.t≤120 at ht
    have h₁ : 2*b≤275-W.r := by omega
    have h₂ : 2*u≤120-W.t := by omega
    exact compressedSmall.sound (W:=W) hf hu hu he h₁ h₂
  exact fun _ _ hu => compressedScan.sound hs hu hu
end Pine71.Tests
end
end UnitRapidTrim

section UnitEarlyStep0
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def afterThree : Trial := ⟨2217,9,3,3,[42, 40, 38, 35, 33, 30, 26, 22, 16, 10]⟩
namespace PassafterThree
def home : List (List Window) := [
  [⟨43,76,1680,3000,1168286388,4,1⟩,⟨77,253,3040,10080,3847358213,1,1⟩],
  [⟨41,117,1600,4640,2033162486,4,1⟩,⟨118,253,4680,10080,5383762179,1,1⟩],
  [⟨39,98,1520,3880,2392068579,4,1⟩,⟨99,253,3920,10080,6928368434,1,1⟩],
  [⟨36,38,1400,1480,1814204305,4,1⟩,⟨39,253,1520,10080,8489708032,4,4⟩],
  [⟨34,57,1320,2240,2636572465,4,1⟩,⟨58,253,2280,10080,10074064080,1,4⟩],
  [⟨31,49,1200,1920,2825687286,4,1⟩,⟨50,249,1960,9920,11590342273,1,5⟩,⟨250,253,9960,10080,11686855697,1,1⟩],
  [⟨27,31,1040,1200,2551069257,4,1⟩,⟨32,232,1240,9240,12738873014,4,5⟩,⟨233,253,9280,10080,13333033637,1,1⟩],
  [⟨23,39,880,1520,3210228881,4,1⟩,⟨40,227,1560,9040,14173895991,1,5⟩,⟨228,253,9080,10080,15017217355,1,1⟩],
  [⟨17,24,640,920,3084642080,4,1⟩,⟨25,221,960,8800,15563955769,4,5⟩,⟨222,253,8840,10080,16743747840,1,1⟩],
  [⟨11,20,627,760,3312950769,4,1⟩,⟨21,217,800,8640,17767101233,4,5⟩,⟨218,253,8680,10080,18516709482,1,1⟩],
  [⟨5,21,693,800,3703744193,4,1⟩,⟨22,214,840,8520,19842920003,4,5⟩,⟨215,253,8560,10080,20339940123,1,1⟩],
  [⟨5,91,759,3600,15010558499,4,1⟩,⟨92,225,3640,8960,20785894345,1,5⟩,⟨226,253,9000,10080,22217036931,1,1⟩],
  [⟨5,129,825,5120,21145940906,5,1⟩,⟨130,248,5160,9880,25782330224,1,5⟩,⟨249,253,9920,10080,24151361380,1,1⟩],
  [⟨6,160,891,6360,25613284369,5,1⟩,⟨161,252,6400,10040,26084793880,1,6⟩,⟨253,253,10080,10080,26146044708,1,1⟩],
  [⟨6,174,957,6920,28831034096,5,1⟩,⟨175,253,6960,10080,28203994371,1,6⟩],
  [⟨6,183,1023,7280,31781606083,5,1⟩,⟨184,253,7320,10080,30327901616,1,6⟩],
  [⟨7,197,1089,7840,35457197129,5,4⟩,⟨198,253,7880,10080,32520250071,1,6⟩],
  [⟨7,199,1155,7920,38029080625,5,4⟩,⟨200,252,7960,10040,34695802799,1,7⟩,⟨253,253,10080,10080,34783325174,1,1⟩],
  [⟨7,199,1221,7920,40450336215,5,5⟩,⟨200,253,7960,10080,92433124047,501,8⟩],
  [⟨8,206,1287,8200,43875071781,5,5⟩,⟨207,253,8240,10080,96080900839,501,1⟩],
  [⟨8,203,1353,8080,46067552330,5,5⟩,⟨204,253,8120,10080,99737195398,501,1⟩],
  [⟨8,199,1419,7920,48111535234,5,1⟩,⟨200,253,7960,10080,103402859932,501,1⟩],
  [⟨9,202,1485,8040,51301757414,5,5⟩,⟨203,253,8080,10080,107078627636,501,1⟩],
  [⟨9,197,1551,7840,53209896995,5,1⟩,⟨198,253,7880,10080,110765131742,501,1⟩],
  [⟨9,192,1617,7640,55068032835,5,1⟩,⟨193,253,7680,10080,114462921003,501,1⟩],
  [⟨10,193,1683,7680,58093175596,5,1⟩,⟨194,253,7720,10080,118172472351,501,1⟩],
  [⟨10,188,1749,7480,59915247956,5,1⟩,⟨189,253,7520,10080,121894201350,501,1⟩],
  [⟨10,197,1815,7840,69787416094,5,1⟩,⟨198,253,7880,10080,125628470855,501,1⟩],
  [⟨11,198,1881,7880,73335761035,5,1⟩,⟨199,253,7920,10080,129375598252,501,1⟩],
  [⟨11,192,1947,7640,75083886302,5,1⟩,⟨193,253,7680,10080,133135861530,501,1⟩],
  [⟨11,187,2013,7440,77008066129,5,1⟩,⟨188,253,7480,10080,136909504410,501,1⟩],
  [⟨12,187,2079,7440,80375337129,5,1⟩,⟨188,253,7480,10080,140696740695,501,1⟩],
  [⟨12,182,2145,7240,82203280718,5,1⟩,⟨183,253,7280,10080,144497757974,501,1⟩],
  [⟨12,176,2211,7000,83589624252,5,1⟩,⟨177,253,7040,10080,148312720802,501,1⟩],
  [⟨13,176,2277,7000,86989918659,5,1⟩,⟨177,253,7040,10080,152141773422,501,1⟩],
  [⟨13,171,2343,6800,88571749260,5,1⟩,⟨172,253,6840,10080,155985042123,501,1⟩],
  [⟨13,167,2409,6640,90431209561,5,1⟩,⟨168,253,6680,10080,159842637277,501,1⟩],
  [⟨14,167,2475,6640,93872498844,5,1⟩,⟨168,253,6680,10080,163714655110,501,1⟩],
  [⟨14,162,2541,6440,95194943475,5,1⟩,⟨163,253,6480,10080,188993150679,501,1⟩],
  [⟨14,158,2607,6280,96836351481,5,1⟩,⟨159,253,6320,10080,193292688589,501,1⟩],
  [⟨15,158,2673,6280,100292784291,5,1⟩,⟨159,253,6320,10080,197607685434,501,1⟩],
  [⟨15,154,2739,6120,101807745565,5,1⟩,⟨155,253,6160,10080,201938238023,501,1⟩],
  [⟨15,150,2805,5960,103208276847,5,1⟩,⟨151,253,6000,10080,206284431527,501,1⟩],
  [⟨16,150,2871,5960,106675133520,5,1⟩,⟨151,253,6000,10080,210646340619,501,1⟩],
  [⟨16,147,2937,5840,108492402641,5,1⟩,⟨148,253,5880,10080,215024030478,501,1⟩],
  [⟨16,144,3003,5720,110226662402,5,1⟩,⟨145,253,5760,10080,219417557682,501,1⟩],
  [⟨17,144,3069,5720,113726824048,5,1⟩,⟨145,253,5760,10080,223826971019,501,1⟩],
  [⟨17,141,3135,5600,115355698044,5,1⟩,⟨142,253,5640,10080,228252312191,501,1⟩],
  [⟨17,144,3201,5720,125084070071,5,1⟩,⟨145,253,5760,10080,235473343866,501,1⟩],
  [⟨18,145,3267,5760,129561549421,5,1⟩,⟨146,253,5800,10080,242815938190,501,1⟩],
  [⟨18,142,3333,5640,131200586363,5,1⟩,⟨143,253,5680,10080,250280287555,501,1⟩],
  [⟨18,139,3399,5520,132731948022,5,1⟩,⟨140,253,5560,10080,257866552474,501,1⟩],
  [⟨19,140,3465,5560,137322231030,5,1⟩,⟨141,253,5600,10080,265574863443,501,1⟩],
  [⟨19,137,3531,5440,138738118099,5,1⟩,⟨138,253,5480,10080,272164634401,501,1⟩],
  [⟨19,135,3597,5360,140883910674,5,1⟩,⟨136,253,5400,10080,278134876655,501,1⟩],
  [⟨20,253,8880,8880,431534896204,1008,18⟩],
  [⟨20,253,8880,8880,437533577004,1008,16⟩],
  [⟨20,253,8880,8880,443532875790,1008,14⟩],
  [⟨21,253,8880,8880,449533025534,1008,13⟩],
  [⟨21,253,8880,8880,455534246929,1008,12⟩],
  [⟨21,253,8880,8880,461536749184,1008,1⟩],
  [⟨22,253,8880,8880,467540730752,1008,1⟩],
  [⟨22,253,8880,8880,473546380012,1008,1⟩],
  [⟨22,253,8880,8880,479553875888,1008,1⟩],
  [⟨23,253,8880,8880,485563388431,1008,1⟩],
  [⟨23,253,8880,8880,491575079352,1007,1⟩],
  [⟨23,253,8880,8880,497589102520,1007,1⟩],
  [⟨24,253,8880,8880,503605604423,1007,1⟩],
  [⟨24,253,8880,8880,509624724597,1007,1⟩],
  [⟨24,253,8880,8880,515646596025,1007,1⟩],
  [⟨25,253,8880,8880,521671345504,1001,1⟩],
  [⟨25,253,8880,8880,527699094000,1001,1⟩],
  [⟨25,253,8880,8880,533729956961,1001,1⟩],
  [⟨26,253,8880,8880,539764044625,1001,1⟩],
  [⟨26,253,8880,8880,545801462297,1001,1⟩],
  [⟨26,253,8880,8880,551842310617,1001,1⟩],
  [⟨27,253,8880,8880,557886685804,1001,1⟩],
  [⟨27,253,8880,8880,563934679884,1001,1⟩],
  [⟨27,253,8880,8880,569986380911,1001,1⟩],
  [⟨28,253,8880,8880,576041873170,1001,1⟩],
  [⟨28,253,8880,8880,582101237364,1001,1⟩],
  [⟨28,253,8880,8880,588164550795,1001,1⟩],
  [⟨29,253,8880,8880,594231887531,1001,1⟩],
  [⟨29,253,8880,8880,600303318569,1001,1⟩],
  [⟨29,253,8880,8880,606378911978,1001,1⟩],
  [⟨30,253,8880,8880,612458733042,1001,1⟩],
  [⟨30,253,8880,8880,618542844394,1001,1⟩],
  [⟨30,253,8880,8880,624631306138,1001,1⟩],
  [⟨31,253,8880,8880,630724175968,1001,1⟩],
  [⟨31,253,8880,8880,636821509281,1001,1⟩],
  [⟨31,253,8880,8880,642923359277,1001,1⟩],
  [⟨32,253,8880,8880,649029777064,1001,1⟩],
  [⟨32,253,8880,8880,655140811751,1001,1⟩],
  [⟨32,253,8880,8880,661256510532,1001,1⟩],
  [⟨33,253,8880,8880,667376918778,1001,1⟩],
  [⟨33,253,8880,8880,673502080109,1001,1⟩],
  [⟨33,253,8880,8880,679632036476,1001,1⟩],
  [⟨34,253,8880,8880,685766828229,1001,1⟩],
  [⟨34,253,8880,8880,691906494186,1001,1⟩],
  [⟨34,253,8880,8880,698051071697,1001,1⟩],
  [⟨35,253,8880,8880,704200596708,1001,1⟩],
  [⟨35,253,8880,8880,710355103816,1001,1⟩],
  [⟨35,253,8880,8880,716514626327,1001,1⟩],
  [⟨36,253,8880,8880,722679196307,1001,1⟩],
  [⟨36,253,8880,8880,728848844631,1001,1⟩],
  [⟨36,253,8880,8880,735023601036,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,133,0,0,1,0,0⟩],
  [⟨2,133,0,0,1,0,0⟩],
  [⟨2,133,0,0,1,0,0⟩],
  [⟨2,133,0,0,1,0,0⟩],
  [⟨3,133,0,0,1,0,0⟩],
  [⟨3,133,0,0,1,0,0⟩],
  [⟨3,133,0,0,1,0,0⟩],
  [⟨4,133,0,0,1,0,0⟩],
  [⟨4,133,0,0,1,0,0⟩],
  [⟨4,133,0,0,1,0,0⟩],
  [⟨5,133,0,0,1,0,0⟩],
  [⟨5,133,0,0,1,0,0⟩],
  [⟨5,133,0,0,1,0,0⟩],
  [⟨6,133,0,0,1,0,0⟩],
  [⟨6,133,0,0,1,0,0⟩],
  [⟨6,133,0,0,1,0,0⟩],
  [⟨7,133,0,0,1,0,0⟩],
  [⟨7,133,0,0,1,0,0⟩],
  [⟨7,133,0,0,1,0,0⟩],
  [⟨8,133,0,0,1,0,0⟩],
  [⟨8,133,0,0,1,0,0⟩],
  [⟨8,133,0,0,1,0,0⟩],
  [⟨9,133,0,0,1,0,0⟩],
  [⟨9,133,0,0,1,0,0⟩],
  [⟨9,133,0,0,1,0,0⟩],
  [⟨10,133,0,0,1,0,0⟩],
  [⟨10,133,0,0,1,0,0⟩],
  [⟨10,133,0,0,1,0,0⟩],
  [⟨11,133,0,0,1,0,0⟩],
  [⟨11,133,0,0,1,0,0⟩],
  [⟨11,133,0,0,1,0,0⟩],
  [⟨12,133,2079,5280,42529769876,4,1⟩],
  [⟨12,133,2145,5280,44253708224,4,1⟩],
  [⟨12,133,2211,5280,46010881387,4,1⟩],
  [⟨13,133,2277,5280,47801511837,4,1⟩],
  [⟨13,133,2343,5280,49625794822,4,1⟩],
  [⟨13,133,2409,5280,51483899744,4,1⟩],
  [⟨14,133,2475,5280,53375971484,4,1⟩],
  [⟨14,133,2541,5280,55302131662,4,1⟩],
  [⟨14,133,2607,5280,57262479845,5,1⟩],
  [⟨15,133,2673,5280,59257094688,5,1⟩],
  [⟨15,133,2739,5280,61286035031,5,1⟩],
  [⟨15,133,2805,5280,63349340920,5,1⟩],
  [⟨16,133,2871,5280,65447034593,5,1⟩],
  [⟨16,133,2937,5280,67579121395,5,1⟩],
  [⟨16,133,3003,5280,69745590652,5,1⟩],
  [⟨17,133,3069,5280,71946416491,5,1⟩],
  [⟨17,133,3135,5280,74181558611,5,1⟩],
  [⟨17,131,3201,5200,75538493851,5,1⟩,⟨132,133,5240,5280,64843599620,1,1⟩],
  [⟨18,131,3267,5200,77807168747,5,1⟩,⟨132,133,5240,5280,66797449360,1,1⟩],
  [⟨18,128,3333,5080,78633865916,5,1⟩,⟨129,133,5120,5280,68780235236,1,1⟩],
  [⟨18,126,3399,5000,79894139394,5,1⟩,⟨127,133,5040,5280,70791879917,1,1⟩],
  [⟨19,127,3465,5040,82698571676,5,1⟩,⟨128,133,5080,5280,72832296561,1,1⟩],
  [⟨19,124,3531,4920,83380733792,5,1⟩,⟨125,133,4960,5280,74901389261,1,1⟩],
  [⟨19,122,3597,4840,84545181200,6,1⟩,⟨123,133,4880,5280,77940204192,1,1⟩],
  [⟨20,123,3663,4880,87422168547,6,1⟩,⟨124,133,4920,5280,80494543895,1,1⟩]]
theorem valid : Trimmed afterThree 253 108 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end PassafterThree
def afterShort : Trial := ⟨2095,5,4,8,[44, 42, 39, 37, 34, 31, 26, 20, 14, 7]⟩
namespace PassafterShort
def home : List (List Window) := [
  [⟨45,68,1760,2680,1073549031,4,1⟩,⟨69,253,2720,10080,3740112854,1,1⟩],
  [⟨43,113,1680,4480,1942270015,4,1⟩,⟨114,253,4520,10080,5234263392,1,1⟩],
  [⟨40,40,1560,1560,1478627510,4,4⟩,⟨41,107,1600,4240,2431530242,5,1⟩,⟨108,253,4280,10080,6737156260,1,1⟩],
  [⟨38,59,1480,2320,2202741671,4,1⟩,⟨60,253,2360,10080,8257364363,1,1⟩],
  [⟨35,46,1360,1800,2300490565,4,1⟩,⟨47,253,1840,10080,9801262342,1,4⟩],
  [⟨32,58,1240,2280,2993088040,5,1⟩,⟨59,253,2320,10080,11374369539,1,4⟩],
  [⟨27,34,1040,1320,2598335215,4,1⟩,⟨35,238,1360,9480,12569558451,4,5⟩,⟨239,253,9520,10080,12981732648,1,1⟩],
  [⟨21,22,800,840,2345745281,4,4⟩,⟨23,61,880,2400,3919771850,4,1⟩,⟨62,236,2440,9400,14093227436,1,5⟩,⟨237,253,9440,10080,14628057536,1,1⟩],
  [⟨15,24,561,920,3203957746,4,1⟩,⟨25,226,960,9000,15347805406,4,5⟩,⟨227,253,9040,10080,16317759707,1,1⟩],
  [⟨8,17,627,640,2976901440,4,1⟩,⟨18,177,680,7040,16816621892,5,4⟩,⟨178,253,7080,10080,18054985174,1,1⟩],
  [⟨5,36,693,1400,4708266537,5,1⟩,⟨37,217,1440,8640,18208475766,1,5⟩,⟨218,253,8680,10080,19843620277,1,1⟩],
  [⟨5,97,759,3840,15113725363,4,1⟩,⟨98,226,3880,9000,20333067810,1,5⟩,⟨227,253,9040,10080,21687297870,1,1⟩],
  [⟨5,126,825,5000,20344867553,4,1⟩,⟨127,246,5040,9800,25054846234,1,5⟩,⟨247,253,9840,10080,23589402948,1,1⟩],
  [⟨6,152,891,6040,24277903993,5,1⟩,⟨153,248,6080,9880,27238212733,1,1⟩,⟨249,253,9920,10080,25553079000,1,1⟩],
  [⟨6,162,957,6440,27017933972,5,1⟩,⟨163,248,6480,9880,29367602900,1,1⟩,⟨249,253,9920,10080,27581235528,1,1⟩],
  [⟨6,167,1023,6640,29434321758,5,1⟩,⟨168,248,6680,9880,31563334852,1,5⟩,⟨249,253,9920,10080,29676556761,1,1⟩],
  [⟨7,179,1089,7120,32736935206,5,1⟩,⟨180,248,7160,9880,33827950482,1,1⟩,⟨249,253,9920,10080,31841511430,1,1⟩],
  [⟨7,180,1155,7160,35001732375,5,1⟩,⟨181,248,7200,9880,36163794878,1,6⟩,⟨249,253,9920,10080,34078363371,1,1⟩],
  [⟨7,179,1221,7120,37088383550,5,1⟩,⟨180,247,7160,9840,38473074271,1,7⟩,⟨248,253,9880,10080,36389182704,1,1⟩],
  [⟨8,185,1287,7360,40161872297,5,1⟩,⟨186,252,7400,10040,94182571497,501,9⟩,⟨253,253,10080,10080,38775857335,1,1⟩],
  [⟨8,181,1353,7200,41960743082,5,1⟩,⟨182,253,7240,10080,98048978948,501,8⟩],
  [⟨8,177,1419,7040,43735175574,5,1⟩,⟨178,253,7080,10080,101662771630,501,8⟩],
  [⟨9,180,1485,7160,46658161947,5,1⟩,⟨181,253,7200,10080,105287098088,501,7⟩],
  [⟨9,175,1551,6960,48276344670,5,1⟩,⟨176,253,7000,10080,108922573599,501,1⟩],
  [⟨9,170,1617,6760,49834490632,5,1⟩,⟨171,253,6800,10080,112569730761,501,1⟩],
  [⟨10,172,1683,6840,52765754149,5,1⟩,⟨173,253,6880,10080,116229031907,501,1⟩],
  [⟨10,166,1749,6600,54063046669,5,1⟩,⟨167,253,6640,10080,119900879331,501,1⟩],
  [⟨10,175,1815,6960,63212595867,5,1⟩,⟨176,253,7000,10080,123585623775,501,1⟩],
  [⟨11,176,1881,7000,66415066584,5,1⟩,⟨177,253,7040,10080,127283571518,501,1⟩],
  [⟨11,171,1947,6800,68069160732,5,1⟩,⟨172,253,6840,10080,130994990321,501,1⟩],
  [⟨11,166,2013,6600,69631708844,5,1⟩,⟨167,253,6640,10080,134720114452,501,1⟩],
  [⟨12,166,2079,6600,72636114187,5,1⟩,⟨167,253,6640,10080,138459148943,501,1⟩],
  [⟨12,161,2145,6400,74082046450,5,1⟩,⟨162,253,6440,10080,142212273223,501,1⟩],
  [⟨12,156,2211,6200,75417331575,5,1⟩,⟨157,253,6240,10080,145979644221,501,1⟩],
  [⟨13,156,2277,6200,78442132053,5,1⟩,⟨157,253,6240,10080,149761399040,501,1⟩],
  [⟨13,152,2343,6040,80009909816,5,1⟩,⟨153,253,6080,10080,153557657261,501,1⟩],
  [⟨13,148,2409,5880,81486543598,5,1⟩,⟨149,253,5920,10080,157368522938,501,1⟩],
  [⟨14,148,2475,5880,84542232904,5,1⟩,⟨149,253,5920,10080,161194086333,501,1⟩],
  [⟨14,144,2541,5720,85900739235,5,1⟩,⟨145,253,5760,10080,186530083490,501,1⟩],
  [⟨14,140,2607,5560,87152120191,5,1⟩,⟨141,253,5600,10080,190787122888,501,1⟩],
  [⟨15,140,2673,5560,90215589362,5,1⟩,⟨141,253,5600,10080,195059876162,501,1⟩],
  [⟨15,136,2739,5400,91322710956,5,1⟩,⟨137,253,5440,10080,199348434811,501,1⟩],
  [⟨15,133,2805,5280,92831829878,5,1⟩,⟨134,253,5320,10080,203652878960,501,1⟩],
  [⟨16,133,2871,5280,95901067713,5,1⟩,⟨134,253,5320,10080,207973278474,501,1⟩],
  [⟨16,130,2937,5160,97308396058,5,1⟩,⟨131,253,5200,10080,212309693945,501,1⟩],
  [⟨16,127,3003,5040,98624194938,5,1⟩,⟨128,253,5080,10080,216662177570,501,1⟩],
  [⟨17,127,3069,5040,101700890070,5,1⟩,⟨128,253,5080,10080,221030773939,501,1⟩],
  [⟨17,124,3135,4920,102894192752,5,1⟩,⟨125,253,4960,10080,225415520734,501,1⟩],
  [⟨17,127,3201,5040,111798832220,5,1⟩,⟨128,253,5080,10080,232610196828,501,1⟩],
  [⟨18,128,3267,5080,115816399062,5,1⟩,⟨129,253,5120,10080,239927169364,501,1⟩],
  [⟨18,125,3333,4960,116982689472,5,1⟩,⟨126,253,5000,10080,247366601907,501,1⟩],
  [⟨18,122,3399,4840,118032467736,5,1⟩,⟨123,253,4880,10080,254520669733,501,1⟩],
  [⟨19,123,3465,4880,122135488198,5,1⟩,⟨124,253,4920,10080,260302513059,501,1⟩],
  [⟨19,121,3531,4800,123873883739,5,1⟩,⟨122,253,4840,10080,268005074264,501,1⟩],
  [⟨19,118,3597,4680,124690004368,5,1⟩,⟨119,253,4720,10080,279969456929,501,1⟩],
  [⟨20,209,8880,8880,397094535807,1009,1⟩,⟨210,253,8360,10080,277949898913,501,1⟩],
  [⟨20,221,8880,8880,410012869306,1009,11⟩,⟨222,253,8840,10080,283934332439,501,1⟩],
  [⟨20,233,8880,8880,423024106499,1009,12⟩,⟨234,253,9320,10080,289970391326,501,1⟩],
  [⟨21,253,8880,8880,440984737764,1009,16⟩],
  [⟨21,253,8880,8880,446883141394,1009,15⟩],
  [⟨21,253,8880,8880,452783069510,1009,13⟩],
  [⟨22,253,8880,8880,458684715859,1009,12⟩],
  [⟨22,253,8880,8880,464588264321,1009,12⟩],
  [⟨22,253,8880,8880,470493889529,1009,1⟩],
  [⟨23,253,8880,8880,476401757430,1008,1⟩],
  [⟨23,253,8880,8880,482312025809,1008,1⟩],
  [⟨23,253,8880,8880,488224844780,1008,1⟩],
  [⟨24,253,8880,8880,494140357230,1008,1⟩],
  [⟨24,253,8880,8880,500058699246,1008,1⟩],
  [⟨24,253,8880,8880,505980000501,1008,1⟩],
  [⟨25,253,8880,8880,511904384617,1008,1⟩],
  [⟨25,253,8880,8880,517831969506,1008,1⟩],
  [⟨25,253,8880,8880,523762867686,1008,1⟩],
  [⟨26,253,8880,8880,529697186573,1008,1⟩],
  [⟨26,253,8880,8880,535635028760,1008,1⟩],
  [⟨26,253,8880,8880,541576492273,1008,1⟩],
  [⟨27,253,8880,8880,547521670811,1001,1⟩],
  [⟨27,253,8880,8880,553470653976,1001,1⟩],
  [⟨27,253,8880,8880,559423527480,1001,1⟩],
  [⟨28,253,8880,8880,565380373347,1001,1⟩],
  [⟨28,253,8880,8880,571341270099,1001,1⟩],
  [⟨28,253,8880,8880,577306292930,1001,1⟩],
  [⟨29,253,8880,8880,583275513871,1001,1⟩],
  [⟨29,253,8880,8880,589249001947,1001,1⟩],
  [⟨29,253,8880,8880,595226823320,1001,1⟩],
  [⟨30,253,8880,8880,601209041430,1001,1⟩],
  [⟨30,253,8880,8880,607195717119,1001,1⟩],
  [⟨30,253,8880,8880,613186908758,1001,1⟩],
  [⟨31,253,8880,8880,619182672363,1001,1⟩],
  [⟨31,253,8880,8880,625183061700,1001,1⟩],
  [⟨31,253,8880,8880,631188128387,1001,1⟩],
  [⟨32,253,8880,8880,637197921999,1001,1⟩],
  [⟨32,253,8880,8880,643212490150,1001,1⟩],
  [⟨32,253,8880,8880,649231878589,1001,1⟩],
  [⟨33,253,8880,8880,655256131275,1001,1⟩],
  [⟨33,253,8880,8880,661285290460,1001,1⟩],
  [⟨33,253,8880,8880,667319396761,1001,1⟩],
  [⟨34,253,8880,8880,673358489231,1001,1⟩],
  [⟨34,253,8880,8880,679402605425,1001,1⟩],
  [⟨34,253,8880,8880,685451781463,1001,1⟩],
  [⟨35,253,8880,8880,691506052092,1001,1⟩],
  [⟨35,253,8880,8880,697565450741,1001,1⟩],
  [⟨35,253,8880,8880,703630009574,1001,1⟩],
  [⟨36,253,8880,8880,709699759546,1001,1⟩],
  [⟨36,253,8880,8880,715774730449,1001,1⟩],
  [⟨36,253,8880,8880,721854950958,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,135,0,0,1,0,0⟩],
  [⟨2,135,0,0,1,0,0⟩],
  [⟨2,135,0,0,1,0,0⟩],
  [⟨2,135,0,0,1,0,0⟩],
  [⟨3,135,0,0,1,0,0⟩],
  [⟨3,135,0,0,1,0,0⟩],
  [⟨3,135,0,0,1,0,0⟩],
  [⟨4,135,0,0,1,0,0⟩],
  [⟨4,135,0,0,1,0,0⟩],
  [⟨4,135,0,0,1,0,0⟩],
  [⟨5,135,0,0,1,0,0⟩],
  [⟨5,135,0,0,1,0,0⟩],
  [⟨5,135,0,0,1,0,0⟩],
  [⟨6,135,0,0,1,0,0⟩],
  [⟨6,135,0,0,1,0,0⟩],
  [⟨6,135,0,0,1,0,0⟩],
  [⟨7,135,0,0,1,0,0⟩],
  [⟨7,135,0,0,1,0,0⟩],
  [⟨7,135,0,0,1,0,0⟩],
  [⟨8,135,0,0,1,0,0⟩],
  [⟨8,135,0,0,1,0,0⟩],
  [⟨8,135,0,0,1,0,0⟩],
  [⟨9,135,0,0,1,0,0⟩],
  [⟨9,135,0,0,1,0,0⟩],
  [⟨9,135,0,0,1,0,0⟩],
  [⟨10,135,0,0,1,0,0⟩],
  [⟨10,135,0,0,1,0,0⟩],
  [⟨10,135,0,0,1,0,0⟩],
  [⟨11,135,0,0,1,0,0⟩],
  [⟨11,135,0,0,1,0,0⟩],
  [⟨11,135,2013,5360,40476311485,4,1⟩],
  [⟨12,135,2079,5360,42172942270,4,1⟩],
  [⟨12,135,2145,5360,43903669708,4,1⟩],
  [⟨12,135,2211,5360,45668738249,4,1⟩],
  [⟨13,135,2277,5360,47468363107,4,1⟩],
  [⟨13,135,2343,5360,49302731809,5,1⟩],
  [⟨13,135,2409,5360,51172005677,5,1⟩],
  [⟨14,135,2475,5360,53076321240,5,1⟩],
  [⟨14,135,2541,5360,55015791576,5,1⟩],
  [⟨14,133,2607,5280,56362437644,5,1⟩,⟨134,135,5320,5360,48337777717,1,1⟩],
  [⟨15,133,2673,5280,58344139430,5,1⟩,⟨134,135,5320,5360,50042631148,1,1⟩],
  [⟨15,130,2739,5160,59331213688,5,1⟩,⟨131,135,5200,5360,51777480824,1,1⟩],
  [⟨15,126,2805,5000,59903669214,5,1⟩,⟨127,135,5040,5360,53542353363,1,1⟩],
  [⟨16,126,2871,5000,61882622278,5,1⟩,⟨127,135,5040,5360,55337260347,1,1⟩],
  [⟨16,123,2937,4880,62724290837,5,1⟩,⟨124,135,4920,5360,57162199141,1,1⟩],
  [⟨16,120,3003,4760,63501048891,5,1⟩,⟨121,135,4800,5360,59017153652,1,1⟩],
  [⟨17,120,3069,4760,65478203618,5,1⟩,⟨121,135,4800,5360,60902095054,1,1⟩],
  [⟨17,117,3135,4640,66166507199,5,1⟩,⟨118,135,4680,5360,62816982453,1,1⟩],
  [⟨17,114,3201,4520,66781088509,5,1⟩,⟨115,135,4560,5360,64761763525,1,1⟩],
  [⟨18,115,3267,4560,69217112036,5,1⟩,⟨116,135,4600,5360,66736375103,1,1⟩],
  [⟨18,112,3333,4440,69746699927,5,1⟩,⟨113,135,4480,5360,69905077460,1,1⟩],
  [⟨18,110,3399,4360,70704808030,5,1⟩,⟨111,135,4400,5360,73340464278,1,1⟩],
  [⟨19,110,3465,4360,72673485450,5,1⟩,⟨111,135,4400,5360,76208178742,1,1⟩],
  [⟨19,108,3531,4280,73570871619,6,1⟩,⟨109,135,4320,5360,79870671578,1,1⟩],
  [⟨19,106,3597,4200,74416004368,6,1⟩,⟨107,135,4240,5360,83675488103,1,1⟩],
  [⟨20,107,3663,4240,76968715187,6,1⟩,⟨108,135,4280,5360,86391085914,1,1⟩]]
theorem valid : Trimmed afterShort 253 108 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end PassafterShort
end Pine71.Tests
end
end UnitEarlyStep0

section UnitEarlyStep6
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def clamp9 : Trial := ⟨2118,29,9,3,[4]⟩
namespace Passclamp9
def home : List (List Window) := [
  [⟨5,19,160,720,561454540,1,1⟩,⟨20,222,760,8840,3521620214,4,1⟩,⟨223,246,8880,9800,3707950640,1,1⟩],
  [⟨2,52,99,2040,1555681738,4,1⟩,⟨53,246,2080,9800,5188933130,1,1⟩],
  [⟨2,181,165,7200,3762503324,4,1⟩,⟨182,246,7240,9800,6678073229,1,1⟩],
  [⟨2,229,231,9120,9302762255,4,1⟩,⟨230,246,9160,9800,8183675449,1,1⟩],
  [⟨3,246,297,9800,11450351570,4,1⟩],
  [⟨3,246,363,9800,13284986409,1,1⟩],
  [⟨3,246,429,9800,15158206416,1,1⟩],
  [⟨4,246,495,9800,17075331024,1,1⟩],
  [⟨4,246,561,9800,19041355684,1,4⟩],
  [⟨4,246,627,9800,21060976674,1,4⟩],
  [⟨5,246,693,9800,23138602604,1,4⟩],
  [⟨5,246,759,9800,25278361345,1,4⟩],
  [⟨5,246,825,9800,29676234149,1,1⟩],
  [⟨6,246,891,9800,32105452106,1,1⟩],
  [⟨6,246,957,9800,34608539329,1,1⟩],
  [⟨6,246,1023,9800,37188706600,1,1⟩],
  [⟨7,246,1089,9800,39848927481,1,1⟩],
  [⟨7,246,1155,9800,42591948121,1,1⟩],
  [⟨7,246,1221,9800,45420297831,1,1⟩],
  [⟨8,246,1287,9800,48336300204,1,1⟩],
  [⟨8,246,1353,9800,51342084546,4,1⟩],
  [⟨8,246,1419,9800,54439597442,4,1⟩],
  [⟨9,246,1485,9800,57630614266,4,1⟩],
  [⟨9,246,1551,9800,60916750493,4,1⟩],
  [⟨9,246,1617,9800,64299472713,4,1⟩],
  [⟨10,246,1683,9800,67780109232,4,1⟩],
  [⟨10,246,1749,9800,71359860215,4,1⟩],
  [⟨10,246,1815,9800,80450373540,4,1⟩],
  [⟨11,246,1881,9800,84440799500,4,1⟩],
  [⟨11,246,1947,9800,88536371768,4,1⟩],
  [⟨11,246,2013,9800,92737976953,4,1⟩],
  [⟨12,246,2079,9800,97046410415,4,1⟩],
  [⟨12,246,2145,9800,101462383218,4,1⟩],
  [⟨12,246,2211,9800,105986528616,4,1⟩],
  [⟨13,246,2277,9800,110619408081,4,1⟩],
  [⟨13,246,2343,9800,115361516887,4,1⟩],
  [⟨13,246,2409,9800,120213289285,4,1⟩],
  [⟨14,246,2475,9800,125175103280,4,1⟩],
  [⟨14,246,2541,9800,130247285032,4,1⟩],
  [⟨14,246,2607,9800,135430112918,4,1⟩],
  [⟨15,246,2673,9800,140723821262,4,1⟩],
  [⟨15,246,2739,9800,146128603761,4,1⟩],
  [⟨15,246,2805,9800,151644616644,4,1⟩],
  [⟨16,246,2871,9800,157271981555,4,1⟩],
  [⟨16,246,2937,9800,163010788209,4,1⟩],
  [⟨16,246,3003,9800,168861096822,4,1⟩],
  [⟨17,246,3069,9800,174822940340,4,1⟩],
  [⟨17,246,3135,9800,180896326484,5,1⟩],
  [⟨17,246,3201,9800,192868891955,5,1⟩],
  [⟨18,246,3267,9800,199322134648,5,1⟩],
  [⟨18,246,3333,9800,205889119040,5,1⟩],
  [⟨18,246,3399,9800,212569782328,5,1⟩],
  [⟨19,246,3465,9800,219364043201,5,1⟩],
  [⟨19,246,3531,9800,226271803124,5,1⟩],
  [⟨19,246,3597,9800,233292947511,5,1⟩],
  [⟨20,246,3663,9800,240427346808,5,1⟩],
  [⟨20,246,3729,9800,247674857481,5,1⟩],
  [⟨20,246,3795,9800,255035322937,5,1⟩],
  [⟨21,246,3861,9800,262508574353,5,1⟩],
  [⟨21,246,3927,9800,270094431458,5,1⟩],
  [⟨21,246,3993,9800,277792703235,5,1⟩],
  [⟨22,246,4059,9800,285603188582,5,1⟩],
  [⟨22,246,4125,9800,293525676909,5,1⟩],
  [⟨22,246,4191,9800,301559948695,5,1⟩],
  [⟨23,246,4257,9800,309705775999,5,1⟩],
  [⟨23,246,4323,9800,317962922932,5,1⟩],
  [⟨23,246,4389,9800,326331146091,6,1⟩],
  [⟨24,246,4455,9800,334810194958,6,1⟩],
  [⟨24,246,4521,9800,343399812275,6,1⟩],
  [⟨24,246,4587,9800,352099734382,6,1⟩],
  [⟨25,246,4653,9800,360909691534,6,1⟩],
  [⟨25,246,4719,9800,369829408193,6,1⟩],
  [⟨25,246,4785,9800,378858603298,6,1⟩],
  [⟨26,246,4851,9800,387996990514,6,1⟩],
  [⟨26,246,4917,9800,397244278464,6,1⟩],
  [⟨26,246,4983,9800,406600170942,6,1⟩],
  [⟨27,246,5049,9800,416064367109,6,1⟩],
  [⟨27,246,5115,9800,425636561679,6,1⟩],
  [⟨27,246,5181,9800,435316445090,6,1⟩],
  [⟨28,246,5247,9800,449236534046,6,1⟩],
  [⟨28,246,5313,9800,459211607695,7,1⟩],
  [⟨28,246,5379,9800,469294245649,7,1⟩],
  [⟨29,246,5445,9800,479484121165,7,1⟩],
  [⟨29,246,5511,9800,489780903824,7,1⟩],
  [⟨29,246,5577,9800,500184259641,7,1⟩],
  [⟨30,246,5643,9800,510693851171,7,1⟩],
  [⟨30,246,5709,9800,521309337600,7,1⟩],
  [⟨30,246,5775,9800,532030374841,7,1⟩],
  [⟨31,246,5841,9800,542856615610,7,1⟩],
  [⟨31,246,5907,9800,553787709505,7,1⟩],
  [⟨31,246,5973,9800,564823303079,8,1⟩],
  [⟨32,246,6039,9800,575963039904,8,1⟩],
  [⟨32,246,6105,9800,587206560633,8,1⟩],
  [⟨32,246,6171,9800,598553503055,8,1⟩],
  [⟨33,246,6237,9800,610003502150,8,1⟩],
  [⟨33,246,6303,9800,621556190138,8,1⟩],
  [⟨33,246,6369,9800,633211196522,8,1⟩],
  [⟨34,246,6435,9800,644968148131,9,1⟩],
  [⟨34,246,6501,9800,656826669159,9,1⟩],
  [⟨34,246,6567,9800,668786381200,9,1⟩],
  [⟨35,246,6633,9800,680846903284,9,1⟩],
  [⟨35,246,6699,9800,693007851902,9,1⟩],
  [⟨35,246,6765,9800,705268841038,10,1⟩],
  [⟨36,246,6831,9800,717629482197,10,1⟩],
  [⟨36,246,6897,9800,730089384422,10,1⟩],
  [⟨36,246,6963,9800,653057032373,20,8⟩],
  [⟨37,246,7029,9800,664296510221,22,8⟩],
  [⟨37,246,7095,9800,766344307587,506,1⟩],
  [⟨37,246,7161,9800,776558954957,507,1⟩]]
def far : List (List Window) := [
  [⟨1,123,0,0,1,0,0⟩],
  [⟨2,123,0,0,1,0,0⟩],
  [⟨2,123,0,0,1,0,0⟩],
  [⟨2,123,0,0,1,0,0⟩],
  [⟨3,123,0,0,1,0,0⟩],
  [⟨3,123,0,0,1,0,0⟩],
  [⟨3,123,0,0,1,0,0⟩],
  [⟨4,123,0,0,1,0,0⟩],
  [⟨4,123,0,0,1,0,0⟩],
  [⟨4,123,0,0,1,0,0⟩],
  [⟨5,123,0,0,1,0,0⟩],
  [⟨5,123,0,0,1,0,0⟩],
  [⟨5,123,0,0,1,0,0⟩],
  [⟨6,123,0,0,1,0,0⟩],
  [⟨6,123,0,0,1,0,0⟩],
  [⟨6,123,0,0,1,0,0⟩],
  [⟨7,123,0,0,1,0,0⟩],
  [⟨7,123,0,0,1,0,0⟩],
  [⟨7,123,0,0,1,0,0⟩],
  [⟨8,123,0,0,1,0,0⟩],
  [⟨8,123,0,0,1,0,0⟩],
  [⟨8,123,0,0,1,0,0⟩],
  [⟨9,123,0,0,1,0,0⟩],
  [⟨9,123,0,0,1,0,0⟩],
  [⟨9,123,0,0,1,0,0⟩],
  [⟨10,123,0,0,1,0,0⟩],
  [⟨10,123,0,0,1,0,0⟩],
  [⟨10,123,0,0,1,0,0⟩],
  [⟨11,123,0,0,1,0,0⟩],
  [⟨11,123,0,0,1,0,0⟩],
  [⟨11,123,0,0,1,0,0⟩],
  [⟨12,123,0,0,1,0,0⟩],
  [⟨12,123,2145,4880,41339588770,1,1⟩],
  [⟨12,123,2211,4880,42968307961,1,1⟩],
  [⟨13,123,2277,4880,44627257059,1,1⟩],
  [⟨13,123,2343,4880,46316598244,1,1⟩],
  [⟨13,123,2409,4880,48036469624,1,1⟩],
  [⟨14,123,2475,4880,49786986430,1,1⟩],
  [⟨14,123,2541,4880,51568242144,1,1⟩],
  [⟨14,123,2607,4880,53380309590,1,1⟩],
  [⟨15,123,2673,4880,55223241960,1,1⟩],
  [⟨15,123,2739,4880,57097073802,1,1⟩],
  [⟨15,123,2805,4880,59001821948,1,1⟩],
  [⟨16,123,2871,4880,60937486394,1,1⟩],
  [⟨16,123,2937,4880,62904051138,1,1⟩],
  [⟨16,123,3003,4880,64901484965,1,1⟩],
  [⟨17,123,3069,4880,66929742190,1,1⟩],
  [⟨17,123,3135,4880,68988763359,1,1⟩],
  [⟨17,123,3201,4880,71078475904,1,1⟩],
  [⟨18,123,3267,4880,73198794770,1,1⟩],
  [⟨18,123,3333,4880,75349622985,1,1⟩],
  [⟨18,123,3399,4880,77530852217,1,1⟩],
  [⟨19,123,3465,4880,79742363276,1,1⟩]]
theorem valid : Trimmed clamp9 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp9
def clamp10 : Trial := ⟨1741,22,10,16,[7, 2]⟩
namespace Passclamp10
def home : List (List Window) := [
  [⟨8,12,280,440,399200120,1,1⟩,⟨13,136,480,5400,1388737923,4,1⟩,⟨137,253,5440,10080,3409885502,1,1⟩],
  [⟨3,28,99,1080,1029881770,4,1⟩,⟨29,253,1120,10080,4774044760,1,1⟩],
  [⟨2,139,165,5520,2987039744,4,1⟩,⟨140,253,5560,10080,6148759896,1,1⟩],
  [⟨2,253,231,10080,4994072374,4,4⟩],
  [⟨3,239,297,9520,5786138031,4,5⟩,⟨240,253,9560,10080,8962811308,1,1⟩],
  [⟨3,227,363,9040,6571933525,4,5⟩,⟨228,253,9080,10080,10414708790,1,1⟩],
  [⟨3,253,429,10080,14034695807,4,4⟩],
  [⟨4,253,495,10080,15840174362,1,4⟩],
  [⟨4,253,561,10080,17700919647,1,4⟩],
  [⟨4,253,627,10080,19622041857,1,4⟩],
  [⟨5,253,693,10080,21608288600,1,4⟩],
  [⟨5,253,759,10080,23664054552,1,5⟩],
  [⟨5,253,825,10080,25793391893,4,5⟩],
  [⟨6,253,891,10080,28000022503,4,5⟩],
  [⟨6,253,957,10080,30287352064,4,5⟩],
  [⟨6,253,1023,10080,32658485806,4,5⟩],
  [⟨7,253,1089,10080,35116245463,4,6⟩],
  [⟨7,253,1155,10080,37663187012,4,6⟩],
  [⟨7,253,1221,10080,40301618743,4,6⟩],
  [⟨8,253,1287,10080,43033619304,4,6⟩],
  [⟨8,253,1353,10080,45861055393,4,6⟩],
  [⟨8,253,1419,10080,48785598870,4,7⟩],
  [⟨9,253,1485,10080,51808743096,4,7⟩],
  [⟨9,253,1551,10080,54931818387,4,7⟩],
  [⟨9,253,1617,10080,58156006495,4,7⟩],
  [⟨10,253,1683,10080,61482354081,4,7⟩],
  [⟨10,253,1749,10080,64911785181,4,7⟩],
  [⟨10,253,1815,10080,68445112665,4,8⟩],
  [⟨11,253,1881,10080,72083048732,4,8⟩],
  [⟨11,253,1947,10080,75826214492,4,8⟩],
  [⟨11,253,2013,10080,79675148666,4,8⟩],
  [⟨12,253,2079,10080,83630315494,4,8⟩],
  [⟨12,253,2145,10080,87692111877,5,8⟩],
  [⟨12,253,2211,10080,91860873838,5,8⟩],
  [⟨13,253,2277,10080,96136882345,5,8⟩],
  [⟨13,253,2343,10080,100520368563,5,8⟩],
  [⟨13,253,2409,10080,105011518575,5,8⟩],
  [⟨14,253,2475,10080,109610477636,5,8⟩],
  [⟨14,252,2541,10040,113930336746,5,8⟩,⟨253,253,10080,10080,96960828741,7,7⟩],
  [⟨14,248,2607,9880,131394741208,5,5⟩,⟨249,253,9920,10080,101044667340,7,7⟩],
  [⟨15,248,2673,9880,136685267039,5,6⟩,⟨249,253,9920,10080,105220139231,7,7⟩],
  [⟨15,248,2739,9880,142089672784,5,6⟩,⟨249,253,9920,10080,109487258390,7,7⟩],
  [⟨15,248,2805,9880,147608021598,5,6⟩,⟨249,253,9920,10080,113846017410,7,7⟩],
  [⟨16,248,2871,9880,153240347082,5,6⟩,⟨249,253,9920,10080,118296389399,7,7⟩],
  [⟨16,248,2937,9880,158986655726,5,6⟩,⟨249,253,9920,10080,122838329692,7,8⟩],
  [⟨16,248,3003,9880,164846929128,5,6⟩,⟨249,253,9920,10080,127471777391,7,8⟩],
  [⟨17,248,3069,9880,170821126005,5,6⟩,⟨249,253,9920,10080,132196656751,7,8⟩],
  [⟨17,248,3135,9880,176909184027,5,6⟩,⟨249,253,9920,10080,137012878428,7,8⟩],
  [⟨17,248,3201,9880,188589617419,5,1⟩,⟨249,253,9920,10080,141920340601,7,8⟩],
  [⟨18,248,3267,9880,195059970027,5,5⟩,⟨249,253,9920,10080,146918929991,7,8⟩],
  [⟨18,248,3333,9880,201646314488,5,5⟩,⟨249,253,9920,10080,152008522770,8,8⟩],
  [⟨18,248,3399,9880,208348528754,5,6⟩,⟨249,253,9920,10080,157188985393,8,8⟩],
  [⟨19,248,3465,9880,215166475583,5,6⟩,⟨249,253,9920,10080,162460175338,8,8⟩],
  [⟨19,248,3531,9880,222100003638,6,6⟩,⟨249,253,9920,10080,167821941788,8,8⟩],
  [⟨19,248,3597,9880,229148948496,6,6⟩,⟨249,253,9920,10080,173274126232,8,8⟩],
  [⟨20,253,8880,8880,398428853861,1005,1⟩],
  [⟨20,253,3729,10080,217466486550,7,9⟩],
  [⟨20,253,3795,10080,224213249621,7,9⟩],
  [⟨21,253,3861,10080,231065789979,7,9⟩],
  [⟨21,253,3927,10080,238023884055,7,9⟩],
  [⟨21,253,3993,10080,245087302321,7,9⟩],
  [⟨22,253,4059,10080,252255809652,7,9⟩],
  [⟨22,253,4125,10080,259529165661,7,9⟩],
  [⟨22,253,4191,10080,266907124998,8,9⟩],
  [⟨23,253,4257,10080,274389437628,8,9⟩],
  [⟨23,253,4323,10080,281975849081,8,9⟩],
  [⟨23,253,4389,10080,289666100682,8,9⟩],
  [⟨24,253,4455,10080,297459929759,8,9⟩],
  [⟨24,253,4521,10080,305357069836,9,9⟩],
  [⟨24,253,4587,10080,313357250804,9,9⟩],
  [⟨25,253,4653,10080,321460199086,9,9⟩],
  [⟨25,253,4719,10080,329665637779,9,10⟩],
  [⟨25,253,4785,10080,337973286791,10,10⟩],
  [⟨26,253,4851,10080,346382862961,10,10⟩],
  [⟨26,253,4917,10080,354894080175,10,10⟩],
  [⟨26,253,4983,10080,363506649463,11,10⟩],
  [⟨27,253,5049,10080,372220279103,11,10⟩],
  [⟨27,253,5115,10080,381034674696,12,10⟩],
  [⟨27,253,5181,10080,389949539255,12,10⟩],
  [⟨28,253,5247,10080,398964573276,13,10⟩],
  [⟨28,253,5313,10080,494283604959,506,1⟩],
  [⟨28,253,5379,10080,502723341883,506,1⟩],
  [⟨29,253,5445,10080,511232628605,506,1⟩],
  [⟨29,253,5511,10080,519811523961,506,1⟩],
  [⟨29,253,5577,10080,528460076834,506,1⟩],
  [⟨30,253,5643,10080,537178326396,506,1⟩],
  [⟨30,253,5709,10080,545966302338,507,1⟩],
  [⟨30,253,5775,10080,554824025104,507,1⟩],
  [⟨31,253,5841,10080,563751506110,507,1⟩],
  [⟨31,253,5907,10080,572748747962,507,1⟩],
  [⟨31,253,5973,10080,581815744666,507,1⟩],
  [⟨32,253,6039,10080,590952481834,507,1⟩],
  [⟨32,253,6105,10080,600158936884,507,1⟩],
  [⟨32,253,6171,10080,609435079232,507,1⟩],
  [⟨33,253,6237,10080,618780870483,507,1⟩],
  [⟨33,253,6303,10080,628196264617,508,1⟩],
  [⟨33,253,6369,10080,637681208161,508,1⟩],
  [⟨34,253,6435,10080,647235640368,508,1⟩],
  [⟨34,253,6501,10080,656859493383,508,1⟩],
  [⟨34,253,6567,10080,666552692408,508,1⟩],
  [⟨35,253,6633,10080,676315155858,508,1⟩],
  [⟨35,253,6699,10080,686146795519,508,1⟩],
  [⟨35,253,6765,10080,696047516695,509,1⟩],
  [⟨36,253,6831,10080,706017218352,509,1⟩],
  [⟨36,253,6897,10080,716055793262,509,1⟩],
  [⟨36,253,6963,10080,726163128139,509,1⟩],
  [⟨37,253,7029,10080,736339103769,509,1⟩],
  [⟨37,253,7095,10080,746583595139,510,1⟩]]
def far : List (List Window) := [
  [⟨1,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨10,126,0,0,1,0,0⟩],
  [⟨10,126,0,0,1,0,0⟩],
  [⟨10,126,0,0,1,0,0⟩],
  [⟨11,126,1881,5000,33355650164,1,1⟩],
  [⟨11,126,1947,5000,34843107999,4,1⟩],
  [⟨11,126,2013,5000,36362279304,4,1⟩],
  [⟨12,126,2079,5000,37913406559,4,1⟩],
  [⟨12,126,2145,5000,39496701377,4,1⟩],
  [⟨12,126,2211,5000,41112346232,4,1⟩],
  [⟨13,126,2277,5000,42760496103,4,1⟩],
  [⟨13,126,2343,5000,44441280040,4,1⟩],
  [⟨13,126,2409,5000,46154802652,4,1⟩],
  [⟨14,126,2475,5000,47901145513,4,1⟩],
  [⟨14,126,2541,5000,49680368484,4,1⟩],
  [⟨14,126,2607,5000,51492510969,4,1⟩],
  [⟨15,126,2673,5000,53337593086,4,1⟩],
  [⟨15,126,2739,5000,55215616771,4,1⟩],
  [⟨15,126,2805,5000,57126566816,4,1⟩],
  [⟨16,126,2871,5000,59070411832,1,1⟩],
  [⟨16,126,2937,5000,61047105159,1,1⟩],
  [⟨16,126,3003,5000,63056585708,4,1⟩],
  [⟨17,126,3069,5000,65098778752,1,1⟩],
  [⟨17,126,3135,5000,67173596660,4,1⟩],
  [⟨17,126,3201,5000,69280939585,4,1⟩],
  [⟨18,126,3267,5000,71420696097,1,1⟩],
  [⟨18,126,3333,5000,73592743779,4,1⟩],
  [⟨18,126,3399,5000,75796949778,4,1⟩],
  [⟨19,126,3465,5000,78033171317,4,1⟩]]
theorem valid : Trimmed clamp10 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp10
end Pine71.Tests
end
end UnitEarlyStep6
end

section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def afterMiddle : Trial := ⟨2000,10,4,11,[39, 36, 34, 32, 29, 25, 21, 15, 9]⟩
namespace PassafterMiddle
def home : List (List Window) := [
  [⟨40,73,1560,2880,1087293282,4,1⟩,⟨74,253,2920,10080,3654423199,1,1⟩],
  [⟨37,48,1440,1880,1231322813,4,1⟩,⟨49,253,1920,10080,5114825232,1,1⟩],
  [⟨35,58,1360,2280,1743460216,4,1⟩,⟨59,253,2320,10080,6584417205,1,1⟩],
  [⟨33,80,1280,3160,2511482028,5,1⟩,⟨81,253,3200,10080,8071810813,1,1⟩],
  [⟨30,65,1160,2560,2678300778,4,1⟩,⟨66,253,2600,10080,9583458455,1,4⟩],
  [⟨26,40,1000,1560,2424093326,4,1⟩,⟨41,244,1600,9720,10916486034,1,5⟩,⟨245,253,9760,10080,11124963311,1,1⟩],
  [⟨22,49,840,1920,3054205207,5,1⟩,⟨50,237,1960,9440,12269892057,1,5⟩,⟨238,253,9480,10080,12701451558,1,1⟩],
  [⟨16,29,600,1120,2816547003,4,1⟩,⟨30,226,1160,9000,13476808556,4,5⟩,⟨227,253,9040,10080,14317699975,1,1⟩],
  [⟨10,24,561,920,3131493142,4,1⟩,⟨25,221,960,8800,14844051480,4,5⟩,⟨222,253,8840,10080,15978184527,1,1⟩],
  [⟨4,25,627,960,3514172077,4,1⟩,⟨26,217,1000,8640,16247299860,4,5⟩,⟨218,253,8680,10080,17687100490,1,1⟩],
  [⟨5,112,693,4440,14690775065,4,1⟩,⟨113,238,4480,9480,18787592007,1,5⟩,⟨239,253,9520,10080,19448372189,1,1⟩],
  [⟨5,145,759,5760,18348719187,5,1⟩,⟨146,250,5800,9960,21119605823,1,5⟩,⟨251,253,10000,10080,21265659523,1,1⟩],
  [⟨5,174,825,6920,23785429188,5,1⟩,⟨175,253,6960,10080,23142364239,1,1⟩],
  [⟨6,199,891,7920,27709737519,5,4⟩,⟨200,253,7960,10080,25081637126,1,1⟩],
  [⟨6,207,957,8240,30521878909,5,5⟩,⟨208,253,8280,10080,27086386500,1,1⟩],
  [⟨6,211,1023,8400,33136028984,5,5⟩,⟨212,253,8440,10080,29159287955,1,1⟩],
  [⟨7,211,1089,8400,35470385690,4,5⟩,⟨212,253,8440,10080,31302795184,1,7⟩],
  [⟨7,210,1155,8360,37761919521,4,5⟩,⟨211,251,8400,10000,85573528309,501,10⟩,⟨252,253,10040,10080,33519151609,1,1⟩],
  [⟨7,209,1221,8320,40105532149,4,5⟩,⟨210,253,8360,10080,89597916782,501,9⟩],
  [⟨8,209,1287,8320,42632266037,4,6⟩,⟨210,253,8360,10080,93151261726,501,8⟩],
  [⟨8,209,1353,8320,45232500788,4,6⟩,⟨210,253,8360,10080,96713978313,501,1⟩],
  [⟨8,209,1419,8320,47907893494,5,6⟩,⟨210,253,8360,10080,100286878070,501,1⟩],
  [⟨9,209,1485,8320,50659960995,5,6⟩,⟨210,253,8360,10080,103870658025,501,1⟩],
  [⟨9,205,1551,8160,52793716536,5,6⟩,⟨206,253,8200,10080,107465919058,501,1⟩],
  [⟨9,199,1617,7920,54534216179,5,5⟩,⟨200,253,7960,10080,111073180813,501,1⟩],
  [⟨10,199,1683,7920,57398397301,5,6⟩,⟨200,253,7960,10080,114692893900,501,1⟩],
  [⟨10,192,1749,7640,58846753800,5,1⟩,⟨193,253,7680,10080,118325449950,501,1⟩],
  [⟨10,202,1815,8040,68766806323,5,1⟩,⟨203,253,8080,10080,121971189966,501,1⟩],
  [⟨11,201,1881,8000,71831219367,5,1⟩,⟨202,253,8040,10080,125630411288,501,1⟩],
  [⟨11,195,1947,7760,73601802707,5,1⟩,⟨196,253,7800,10080,129303373441,501,1⟩],
  [⟨11,189,2013,7520,75261963616,5,1⟩,⟨190,253,7560,10080,132990303074,501,1⟩],
  [⟨12,188,2079,7480,78316924526,5,1⟩,⟨189,253,7520,10080,136691398148,501,1⟩],
  [⟨12,182,2145,7240,79817754245,5,1⟩,⟨183,253,7280,10080,140406831501,501,1⟩],
  [⟨12,177,2211,7040,81522288066,5,1⟩,⟨178,253,7080,10080,144136753908,501,1⟩],
  [⟨13,176,2277,7000,84545504090,5,1⟩,⟨177,253,7040,10080,147881296701,501,1⟩],
  [⟨13,171,2343,6800,86106199045,5,1⟩,⟨172,253,6840,10080,151640574037,501,1⟩],
  [⟨13,166,2409,6600,87547728049,5,1⟩,⟨167,253,6640,10080,155414684858,501,1⟩],
  [⟨14,166,2475,6600,90933575846,5,1⟩,⟨167,253,6640,10080,159203714595,501,1⟩],
  [⟨14,161,2541,6400,92216981184,5,1⟩,⟨162,253,6440,10080,184589362356,501,1⟩],
  [⟨14,157,2607,6240,93816418483,5,1⟩,⟨158,253,6280,10080,188813043310,501,1⟩],
  [⟨15,157,2673,6240,97218138451,5,1⟩,⟨158,253,6280,10080,193052641891,501,1⟩],
  [⟨15,153,2739,6080,98691386479,5,1⟩,⟨154,253,6120,10080,197308245331,501,1⟩],
  [⟨15,149,2805,5920,100050297039,5,1⟩,⟨150,253,5960,10080,201579929698,501,1⟩],
  [⟨16,149,2871,5920,103462755815,5,1⟩,⟨150,253,5960,10080,205867760990,501,1⟩],
  [⟨16,145,2937,5760,104668457743,5,1⟩,⟨146,253,5800,10080,210171796107,501,1⟩],
  [⟨16,142,3003,5640,106333851776,5,1⟩,⟨143,253,5680,10080,214492083718,501,1⟩],
  [⟨17,142,3069,5640,109755672187,5,1⟩,⟨143,253,5680,10080,218828665037,501,1⟩],
  [⟨17,139,3135,5520,111314347810,5,1⟩,⟨140,253,5560,10080,223181574508,501,1⟩],
  [⟨17,142,3201,5640,120751981972,5,1⟩,⟨143,253,5680,10080,230356053828,501,1⟩],
  [⟨18,143,3267,5680,125143474887,5,1⟩,⟨144,253,5720,10080,237653402180,501,1⟩],
  [⟨18,140,3333,5560,126707513581,5,1⟩,⟨141,253,5600,10080,244207909009,501,1⟩],
  [⟨18,138,3399,5480,128925106054,5,1⟩,⟨139,253,5520,10080,249868963248,501,1⟩],
  [⟨19,139,3465,5520,133455280744,5,1⟩,⟨140,253,5560,10080,255580303097,501,1⟩],
  [⟨19,136,3531,5400,134822266555,5,1⟩,⟨137,253,5440,10080,261342362040,501,1⟩],
  [⟨19,134,3597,5320,136915930979,6,1⟩,⟨135,253,5360,10080,267155557905,501,1⟩],
  [⟨20,252,8880,8880,416177739308,1008,22⟩,⟨253,253,10080,10080,273020293122,501,1⟩],
  [⟨20,253,8880,8880,422581909316,1008,19⟩],
  [⟨20,253,8880,8880,428396177922,1008,16⟩],
  [⟨21,253,8880,8880,434211755687,1008,14⟩],
  [⟨21,253,8880,8880,440028853986,1008,13⟩],
  [⟨21,253,8880,8880,445847673145,1008,12⟩],
  [⟨22,253,8880,8880,451668403150,1008,11⟩],
  [⟨22,253,8880,8880,457491224297,1008,11⟩],
  [⟨22,253,8880,8880,463316307789,1008,1⟩],
  [⟨23,253,8880,8880,469143816297,1008,1⟩],
  [⟨23,253,8880,8880,474973904472,1008,1⟩],
  [⟨23,253,8880,8880,480806719424,1008,1⟩],
  [⟨24,253,8880,8880,486642401168,1008,1⟩],
  [⟨24,253,8880,8880,492481083032,1008,1⟩],
  [⟨24,253,8880,8880,498322892043,1008,1⟩],
  [⟨25,253,8880,8880,504167949283,1007,1⟩],
  [⟨25,253,8880,8880,510016370226,1007,1⟩],
  [⟨25,253,8880,8880,515868265041,1007,1⟩],
  [⟨26,253,8880,8880,521723738890,1007,1⟩],
  [⟨26,253,8880,8880,527582892192,1007,1⟩],
  [⟨26,253,8880,8880,533445820880,1007,1⟩],
  [⟨27,253,8880,8880,539312616640,1001,1⟩],
  [⟨27,253,8880,8880,545183367127,1001,1⟩],
  [⟨27,253,8880,8880,551058156179,1001,1⟩],
  [⟨28,253,8880,8880,556937064009,1001,1⟩],
  [⟨28,253,8880,8880,562820167388,1001,1⟩],
  [⟨28,253,8880,8880,568707539822,1001,1⟩],
  [⟨29,253,8880,8880,574599251707,1001,1⟩],
  [⟨29,253,8880,8880,580495370487,1001,1⟩],
  [⟨29,253,8880,8880,586395960793,1001,1⟩],
  [⟨30,253,8880,8880,592301084582,1001,1⟩],
  [⟨30,253,8880,8880,598210801262,1001,1⟩],
  [⟨30,253,8880,8880,604125167813,1001,1⟩],
  [⟨31,253,8880,8880,610044238899,1001,1⟩],
  [⟨31,253,8880,8880,615968066976,1001,1⟩],
  [⟨31,253,8880,8880,621896702394,1001,1⟩],
  [⟨32,253,8880,8880,627830193489,1001,1⟩],
  [⟨32,253,8880,8880,633768586679,1001,1⟩],
  [⟨32,253,8880,8880,639711926545,1001,1⟩],
  [⟨33,253,8880,8880,645660255914,1001,1⟩],
  [⟨33,253,8880,8880,651613615935,1001,1⟩],
  [⟨33,253,8880,8880,657572046150,1001,1⟩],
  [⟨34,253,8880,8880,663535584569,1001,1⟩],
  [⟨34,253,8880,8880,669504267729,1001,1⟩],
  [⟨34,253,8880,8880,675478130758,1001,1⟩],
  [⟨35,253,8880,8880,681457207436,1001,1⟩],
  [⟨35,253,8880,8880,687441530249,1001,1⟩],
  [⟨35,253,8880,8880,693431130444,1001,1⟩],
  [⟨36,253,8880,8880,699426038078,1001,1⟩],
  [⟨36,253,8880,8880,705426282065,1001,1⟩],
  [⟨36,253,8880,8880,711431890228,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨11,132,0,0,1,0,0⟩],
  [⟨11,132,0,0,1,0,0⟩],
  [⟨11,132,2013,5240,39260190871,4,1⟩],
  [⟨12,132,2079,5240,40911440787,4,1⟩],
  [⟨12,132,2145,5240,42596060921,4,1⟩],
  [⟨12,132,2211,5240,44314278132,4,1⟩],
  [⟨13,132,2277,5240,46066290616,4,1⟩],
  [⟨13,132,2343,5240,47852269442,4,1⟩],
  [⟨13,132,2409,5240,49672360022,4,1⟩],
  [⟨14,132,2475,5240,51526683514,4,1⟩],
  [⟨14,132,2541,5240,53415338152,5,1⟩],
  [⟨14,132,2607,5240,55338400507,5,1⟩],
  [⟨15,132,2673,5240,57295926677,5,1⟩],
  [⟨15,132,2739,5240,59287953418,5,1⟩],
  [⟨15,132,2805,5240,61314499204,5,1⟩],
  [⟨16,132,2871,5240,63375565225,5,1⟩],
  [⟨16,132,2937,5240,65471136328,5,1⟩],
  [⟨16,132,3003,5240,67601181900,5,1⟩],
  [⟨17,132,3069,5240,69765656694,5,1⟩],
  [⟨17,132,3135,5240,71964501603,5,1⟩],
  [⟨17,129,3201,5120,72834683412,5,1⟩,⟨130,132,5160,5240,62932396872,1,1⟩],
  [⟨18,130,3267,5160,75521376884,5,1⟩,⟨131,132,5200,5240,64855505713,1,1⟩],
  [⟨18,127,3333,5040,76317264385,5,1⟩,⟨128,132,5080,5240,66807551374,1,1⟩],
  [⟨18,125,3399,4960,77544562826,5,1⟩,⟨126,132,5000,5240,68788442473,1,1⟩],
  [⟨19,126,3465,5000,80310386566,6,1⟩,⟨127,132,5040,5240,70798078574,1,1⟩],
  [⟨19,123,3531,4880,80960836112,6,1⟩,⟨124,132,4920,5240,72836350623,1,1⟩],
  [⟨19,121,3597,4800,82091475769,6,1⟩,⟨122,132,4840,5240,76131329636,1,1⟩],
  [⟨20,123,3663,4880,85514893841,6,1⟩,⟨124,132,4920,5240,78330885190,1,1⟩]]
theorem valid : Trimmed afterMiddle 253 108 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end PassafterMiddle
def afterFour : Trial := ⟨1842,13,4,16,[36, 33, 31, 29, 26, 22, 17, 12, 6]⟩
namespace PassafterFour
def home : List (List Window) := [
  [⟨37,69,1440,2720,1014145608,4,1⟩,⟨70,253,2760,10080,3507274362,1,1⟩],
  [⟨34,43,1320,1680,1117659830,4,1⟩,⟨44,253,1720,10080,4909750241,1,1⟩],
  [⟨32,55,1240,2160,1629176224,4,1⟩,⟨56,253,2200,10080,6322221265,1,1⟩],
  [⟨30,79,1160,3120,2396107355,5,1⟩,⟨80,253,3160,10080,7753377788,1,1⟩],
  [⟨27,66,1040,2600,2591971833,5,1⟩,⟨67,253,2640,10080,9209816012,1,4⟩],
  [⟨23,41,880,1600,2356811442,5,1⟩,⟨42,234,1640,9320,10268809773,1,5⟩,⟨235,253,9360,10080,10697291330,1,1⟩],
  [⟨18,19,680,720,1823717512,4,1⟩,⟨20,77,760,3040,3697947298,5,1⟩,⟨78,245,3080,9760,12013925425,1,5⟩,⟨246,253,9800,10080,12221072437,1,1⟩],
  [⟨13,25,495,960,2765157415,4,1⟩,⟨26,217,1000,8640,12692351759,4,5⟩,⟨218,253,8680,10080,13786061653,1,1⟩],
  [⟨7,21,561,800,2815032750,4,1⟩,⟨22,212,840,8440,13977326716,4,5⟩,⟨213,253,8480,10080,15396840345,1,1⟩],
  [⟨4,48,627,1880,4693080319,5,1⟩,⟨49,208,1920,8280,15297058929,1,5⟩,⟨209,253,8320,10080,17057687923,1,1⟩],
  [⟨5,90,693,3560,7158491181,5,1⟩,⟨91,218,3600,8680,17250743746,1,5⟩,⟨219,253,8720,10080,18772591656,1,1⟩],
  [⟨5,169,759,6720,19244451448,5,4⟩,⟨170,253,6760,10080,20545254059,1,5⟩],
  [⟨5,197,825,7840,24617102959,5,4⟩,⟨198,253,7880,10080,22379100575,1,1⟩],
  [⟨6,206,891,8200,27311384585,4,5⟩,⟨207,253,8240,10080,24277288511,1,1⟩],
  [⟨6,204,957,8120,29258498222,4,5⟩,⟨205,253,8160,10080,26242717485,1,7⟩],
  [⟨6,203,1023,8080,31330129204,4,5⟩,⟨204,248,8120,9880,30039169519,1,1⟩,⟨249,253,9920,10080,28278041209,1,1⟩],
  [⟨7,202,1089,8040,33449908008,4,5⟩,⟨203,248,8080,9880,32239460562,1,1⟩,⟨249,253,9920,10080,30385680357,1,1⟩],
  [⟨7,201,1155,8000,35618720353,4,5⟩,⟨202,248,8040,9880,34513700993,1,7⟩,⟨249,253,9920,10080,32567836153,1,7⟩],
  [⟨7,201,1221,8000,37956881629,4,5⟩,⟨202,244,8040,9720,36473212270,1,8⟩,⟨245,253,9760,10080,87475779054,501,1⟩],
  [⟨8,201,1287,8000,40364686571,4,6⟩,⟨202,246,8040,9800,89146014030,501,10⟩,⟨247,253,9840,10080,90958815907,501,1⟩],
  [⟨8,201,1353,8000,42843838375,4,6⟩,⟨202,249,8040,9920,93373685678,501,10⟩,⟨250,253,9960,10080,94451882597,501,1⟩],
  [⟨8,201,1419,8000,45395894677,4,6⟩,⟨202,252,8040,10040,97675554643,501,10⟩,⟨253,253,10080,10080,97955759542,501,1⟩],
  [⟨9,201,1485,8000,48022276221,4,6⟩,⟨202,253,8040,10080,101471116069,501,9⟩],
  [⟨9,202,1551,8040,50896950179,4,7⟩,⟨203,253,8080,10080,104998528250,501,8⟩],
  [⟨9,203,1617,8080,53872494155,5,7⟩,⟨204,253,8120,10080,108538493374,501,1⟩],
  [⟨10,203,1683,8080,56754324828,5,7⟩,⟨204,253,8120,10080,112091441804,501,1⟩],
  [⟨10,197,1749,7840,58452234415,5,6⟩,⟨198,253,7880,10080,115657746741,501,1⟩],
  [⟨10,206,1815,8200,68039770834,5,6⟩,⟨207,253,8240,10080,119237732334,501,1⟩],
  [⟨11,205,1881,8160,71132343314,5,6⟩,⟨206,253,8200,10080,122831680442,501,1⟩],
  [⟨11,199,1947,7920,72948056177,5,1⟩,⟨200,253,7960,10080,126439836313,501,1⟩],
  [⟨11,192,2013,7640,74373394595,5,1⟩,⟨193,253,7680,10080,130062413377,501,1⟩],
  [⟨12,191,2079,7600,77449448009,5,1⟩,⟨192,253,7640,10080,133699597313,501,1⟩],
  [⟨12,185,2145,7360,78987421092,5,1⟩,⟨186,253,7400,10080,137351549511,501,1⟩],
  [⟨12,179,2211,7120,80393619215,5,1⟩,⟨180,253,7160,10080,141018410036,501,1⟩],
  [⟨13,178,2277,7080,83427158010,5,1⟩,⟨179,253,7120,10080,144700300176,501,1⟩],
  [⟨13,173,2343,6880,85010509261,5,1⟩,⟨174,253,6920,10080,148397324642,501,1⟩],
  [⟨13,168,2409,6680,86476503670,5,1⟩,⟨169,253,6720,10080,152109573466,501,1⟩],
  [⟨14,167,2475,6640,89463898940,5,1⟩,⟨168,253,6680,10080,155837123657,501,1⟩],
  [⟨14,163,2541,6480,91186294196,5,1⟩,⟨164,253,6520,10080,181315638959,501,8⟩],
  [⟨14,158,2607,6280,92359625906,5,1⟩,⟨159,253,6320,10080,185483313987,501,8⟩],
  [⟨15,158,2673,6280,95758017313,5,1⟩,⟨159,253,6320,10080,189667256208,501,1⟩],
  [⟨15,154,2739,6120,97238928714,5,1⟩,⟨155,253,6160,10080,193867545479,501,1⟩],
  [⟨15,150,2805,5960,98606434518,5,1⟩,⟨151,253,6000,10080,198084250850,501,1⟩],
  [⟨16,150,2871,5960,102018498922,5,1⟩,⟨151,253,6000,10080,202317431629,501,1⟩],
  [⟨16,147,2937,5840,103798769249,5,1⟩,⟨148,253,5880,10080,206567138332,501,1⟩],
  [⟨16,143,3003,5680,104908514130,5,1⟩,⟨144,253,5720,10080,210833413522,501,1⟩],
  [⟨17,144,3069,5720,108944981678,5,1⟩,⟨145,253,5760,10080,215116292562,501,1⟩],
  [⟨17,141,3135,5600,110538824467,5,1⟩,⟨142,253,5640,10080,219415804294,501,1⟩],
  [⟨17,144,3201,5720,119905563540,5,1⟩,⟨145,253,5760,10080,225463791673,501,1⟩],
  [⟨18,145,3267,5760,124325240318,5,1⟩,⟨146,253,5800,10080,230903250835,501,1⟩],
  [⟨18,142,3333,5640,125928465192,5,1⟩,⟨143,253,5680,10080,236393315950,501,1⟩],
  [⟨18,139,3399,5520,127424313380,5,1⟩,⟨140,253,5560,10080,241934447980,501,1⟩],
  [⟨19,141,3465,5600,132747004408,5,1⟩,⟨142,253,5640,10080,247527091014,501,1⟩],
  [⟨19,138,3531,5480,134156743213,6,1⟩,⟨139,253,5520,10080,253171672555,501,1⟩],
  [⟨19,136,3597,5400,136292170428,6,1⟩,⟨137,253,5440,10080,258868603808,501,1⟩],
  [⟨20,231,8880,8880,392760531083,1009,22⟩,⟨232,253,9240,10080,264618279974,501,1⟩],
  [⟨20,237,8880,8880,401890538325,1009,23⟩,⟨238,253,9480,10080,270421080541,501,1⟩],
  [⟨20,242,8880,8880,410477004706,1009,22⟩,⟨243,253,9680,10080,276277369580,501,1⟩],
  [⟨21,248,8880,8880,419707653252,1008,23⟩,⟨249,253,9920,10080,282187496032,501,1⟩],
  [⟨21,253,8880,8880,428386281862,1008,23⟩],
  [⟨21,253,8880,8880,434067677061,1008,19⟩],
  [⟨22,253,8880,8880,439751317373,1008,17⟩],
  [⟨22,253,8880,8880,445437376940,1008,15⟩],
  [⟨22,253,8880,8880,451126021087,1008,14⟩],
  [⟨23,253,8880,8880,456817406863,1008,13⟩],
  [⟨23,253,8880,8880,462511683540,1008,12⟩],
  [⟨23,253,8880,8880,468208993076,1008,11⟩],
  [⟨24,253,8880,8880,473909470546,1008,11⟩],
  [⟨24,253,8880,8880,479613244541,1008,1⟩],
  [⟨24,253,8880,8880,485320437545,1008,1⟩],
  [⟨25,253,8880,8880,491031166274,1008,1⟩],
  [⟨25,253,8880,8880,496745542006,1008,1⟩],
  [⟨25,253,8880,8880,502463670876,1008,1⟩],
  [⟨26,253,8880,8880,508185654163,1008,1⟩],
  [⟨26,253,8880,8880,513911588548,1008,1⟩],
  [⟨26,253,8880,8880,519641566364,1008,1⟩],
  [⟨27,253,8880,8880,525375675824,1008,1⟩],
  [⟨27,253,8880,8880,531114001234,1007,1⟩],
  [⟨27,253,8880,8880,536856623199,1007,1⟩],
  [⟨28,253,8880,8880,542603618812,1007,1⟩],
  [⟨28,253,8880,8880,548355061828,1007,1⟩],
  [⟨28,253,8880,8880,554111022838,1001,1⟩],
  [⟨29,253,8880,8880,559871569416,1001,1⟩],
  [⟨29,253,8880,8880,565636766279,1001,1⟩],
  [⟨29,253,8880,8880,571406675415,1001,1⟩],
  [⟨30,253,8880,8880,577181356222,1001,1⟩],
  [⟨30,253,8880,8880,582960865626,1001,1⟩],
  [⟨30,253,8880,8880,588745258200,1001,1⟩],
  [⟨31,253,8880,8880,594534586276,1001,1⟩],
  [⟨31,253,8880,8880,600328900044,1001,1⟩],
  [⟨31,253,8880,8880,606128247655,1001,1⟩],
  [⟨32,253,8880,8880,611932675308,1001,1⟩],
  [⟨32,253,8880,8880,617742227343,1001,1⟩],
  [⟨32,253,8880,8880,623556946323,1001,1⟩],
  [⟨33,253,8880,8880,629376873109,1001,1⟩],
  [⟨33,253,8880,8880,635202046940,1001,1⟩],
  [⟨33,253,8880,8880,641032505497,1001,1⟩],
  [⟨34,253,8880,8880,646868284977,1001,1⟩],
  [⟨34,253,8880,8880,652709420150,1001,1⟩],
  [⟨34,253,8880,8880,658555944425,1001,1⟩],
  [⟨35,253,8880,8880,664407889902,1001,1⟩],
  [⟨35,253,8880,8880,670265287431,1001,1⟩],
  [⟨35,253,8880,8880,676128166660,1001,1⟩],
  [⟨36,253,8880,8880,681996556087,1001,1⟩],
  [⟨36,253,8880,8880,687870483104,1001,1⟩],
  [⟨36,253,8880,8880,693749974045,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨11,131,0,0,1,0,0⟩],
  [⟨11,131,1947,5200,36443170325,4,1⟩],
  [⟨11,131,2013,5200,38029158016,4,1⟩],
  [⟨12,131,2079,5200,39648489741,4,1⟩],
  [⟨12,131,2145,5200,41301401964,4,1⟩],
  [⟨12,131,2211,5200,42988100953,4,1⟩],
  [⟨13,131,2277,5200,44708764471,4,1⟩],
  [⟨13,131,2343,5200,46463543394,4,1⟩],
  [⟨13,131,2409,5200,48252563241,4,1⟩],
  [⟨14,131,2475,5200,50075925625,4,1⟩],
  [⟨14,131,2541,5200,51933709629,5,1⟩],
  [⟨14,131,2607,5200,53825973100,5,1⟩],
  [⟨15,131,2673,5200,55752753869,5,1⟩],
  [⟨15,131,2739,5200,57714070898,5,1⟩],
  [⟨15,131,2805,5200,59709925356,5,1⟩],
  [⟨16,131,2871,5200,61740301628,5,1⟩],
  [⟨16,131,2937,5200,63805168261,5,1⟩],
  [⟨16,131,3003,5200,65904478847,5,1⟩],
  [⟨17,131,3069,5200,68038172845,5,1⟩],
  [⟨17,131,3135,5200,70206176358,5,1⟩],
  [⟨17,131,3201,5200,72408402846,5,1⟩],
  [⟨18,131,3267,5200,74644753797,5,1⟩],
  [⟨18,129,3333,5120,75938086730,5,1⟩,⟨130,131,5160,5200,65237284233,1,1⟩],
  [⟨18,127,3399,5040,77191679910,6,1⟩,⟨128,131,5080,5200,67191693655,1,1⟩],
  [⟨19,128,3465,5080,79980523482,6,1⟩,⟨129,131,5120,5200,69174740026,1,1⟩],
  [⟨19,126,3531,5000,81205126245,6,1⟩,⟨127,131,5040,5200,71186304107,1,1⟩],
  [⟨19,124,3597,4920,82383956641,6,1⟩,⟨125,131,4960,5200,73521112783,1,1⟩],
  [⟨20,126,3663,5000,85851861780,6,1⟩,⟨127,131,5040,5200,75680172619,1,1⟩]]
theorem valid : Trimmed afterFour 253 108 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end PassafterFour
end Pine71.Tests
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def late9 : Trial := ⟨1830,12,9,61,[24, 20, 15, 8]⟩
namespace Passlate9
def home : List (List Window) := [
  [⟨25,25,960,960,601887381,1,1⟩,⟨26,71,1000,2800,1025566040,4,1⟩,⟨72,263,2840,10480,3564570840,1,1⟩],
  [⟨21,67,800,2640,1394507660,4,1⟩,⟨68,263,2680,10480,4990384971,1,1⟩],
  [⟨16,85,600,3360,2023826297,5,1⟩,⟨86,263,3400,10480,6427033354,1,1⟩],
  [⟨9,14,320,520,997270571,4,1⟩,⟨15,244,560,9720,4257276926,4,5⟩,⟨245,263,9760,10480,7883604628,1,1⟩],
  [⟨3,44,297,1720,2480364666,5,1⟩,⟨45,228,1760,9080,4900443037,1,5⟩,⟨229,263,9120,10480,9367047327,1,1⟩],
  [⟨3,157,363,6240,5525292886,4,1⟩,⟨158,263,6280,10480,10883440629,1,1⟩],
  [⟨3,205,429,8160,7300214278,4,5⟩,⟨206,263,8200,10480,12438352109,1,1⟩],
  [⟨4,198,495,7880,8109878002,4,5⟩,⟨199,263,7920,10480,14036958571,1,1⟩],
  [⟨4,192,561,7640,8935056862,4,5⟩,⟨193,263,7680,10480,15684091424,1,1⟩],
  [⟨4,188,627,7480,9814796982,4,5⟩,⟨189,263,7520,10480,17384255755,1,1⟩],
  [⟨5,184,693,7320,10702589597,4,5⟩,⟨185,263,7360,10480,19141640597,1,1⟩],
  [⟨5,182,759,7240,11674747645,4,5⟩,⟨183,263,7280,10480,20960127150,1,1⟩],
  [⟨5,180,825,7160,12670933771,4,5⟩,⟨181,263,7200,10480,22843297619,1,1⟩],
  [⟨6,248,891,9880,30398757797,4,5⟩,⟨249,263,9920,10480,24794445585,1,1⟩],
  [⟨6,248,957,9880,32822956467,4,5⟩,⟨249,263,9920,10480,26816588041,1,1⟩],
  [⟨6,248,1023,9880,35328843597,4,5⟩,⟨249,263,9920,10480,28912478885,1,1⟩],
  [⟨7,248,1089,9880,37919374600,4,5⟩,⟨249,263,9920,10480,31084623513,1,1⟩],
  [⟨7,247,1155,9840,40491539714,4,6⟩,⟨248,263,9880,10480,33335294120,1,1⟩],
  [⟨7,247,1221,9840,43250018679,4,6⟩,⟨248,263,9880,10480,35666545337,1,1⟩],
  [⟨8,247,1287,9840,46100074825,4,6⟩,⟨248,263,9880,10480,38080229880,1,1⟩],
  [⟨8,247,1353,9840,49043738648,4,6⟩,⟨248,263,9880,10480,40578013924,1,1⟩],
  [⟨8,248,1419,9880,52228341422,4,7⟩,⟨249,263,9920,10480,43161392008,1,6⟩],
  [⟨9,248,1485,9880,55375736425,4,7⟩,⟨249,263,9920,10480,45831701285,1,7⟩],
  [⟨9,248,1551,9880,58622235341,4,7⟩,⟨249,263,9920,10480,48590135029,1,7⟩],
  [⟨9,248,1617,9880,61969184905,4,7⟩,⟨249,263,9920,10480,51437755302,1,8⟩],
  [⟨10,248,1683,9880,65417791765,4,8⟩,⟨249,263,9920,10480,54375504770,6,9⟩],
  [⟨10,248,1749,9880,68969134066,5,8⟩,⟨249,263,9920,10480,57404217636,6,10⟩],
  [⟨10,248,1815,9880,77727270040,4,6⟩,⟨249,263,9920,10480,122487837672,501,1⟩],
  [⟨11,248,1881,9880,81689142627,4,6⟩,⟨249,263,9920,10480,126190728105,501,1⟩],
  [⟨11,248,1947,9880,85759723999,5,6⟩,⟨249,263,9920,10480,129908734911,501,1⟩],
  [⟨11,248,2013,9880,89939783680,5,7⟩,⟨249,263,9920,10480,133642071988,501,1⟩],
  [⟨12,248,2079,9880,94230002813,5,7⟩,⟨249,263,9920,10480,137390924900,501,1⟩],
  [⟨12,239,2145,9520,95825008888,5,6⟩,⟨240,263,9560,10480,141155454424,501,1⟩],
  [⟨12,230,2211,9160,97210548723,5,5⟩,⟨231,263,9200,10480,144935799579,501,1⟩],
  [⟨13,228,2277,9080,100813107489,5,1⟩,⟨229,263,9120,10480,148732080236,501,1⟩],
  [⟨13,221,2343,8800,102607353588,5,1⟩,⟨222,263,8840,10480,152544399362,501,1⟩],
  [⟨13,214,2409,8520,104232648173,5,1⟩,⟨215,263,8560,10480,156372844971,501,1⟩],
  [⟨14,213,2475,8480,108119502508,5,1⟩,⟨214,263,8520,10480,160217491811,501,1⟩],
  [⟨14,206,2541,8200,109498139257,5,1⟩,⟨207,263,8240,10480,186799324122,501,1⟩],
  [⟨14,200,2607,7960,111126769122,5,1⟩,⟨201,263,8000,10480,191106369770,501,1⟩],
  [⟨15,200,2673,7960,115407967495,5,1⟩,⟨201,263,8000,10480,195430632087,501,1⟩],
  [⟨15,194,2739,7720,116827829560,5,1⟩,⟨195,263,7760,10480,199772189210,501,1⟩],
  [⟨15,189,2805,7520,118580218677,5,1⟩,⟨190,263,7560,10480,204131108244,501,1⟩],
  [⟨16,189,2871,7520,122873606819,5,1⟩,⟨190,263,7560,10480,208507446357,501,1⟩],
  [⟨16,185,2937,7360,125006910518,5,1⟩,⟨186,263,7400,10480,212659856259,501,1⟩],
  [⟨16,180,3003,7160,126445552432,5,1⟩,⟨181,263,7200,10480,216650999883,501,1⟩],
  [⟨17,181,3069,7200,131373658504,5,1⟩,⟨182,263,7240,10480,220646776584,501,1⟩],
  [⟨17,177,3135,7040,133258295514,5,1⟩,⟨178,263,7080,10480,224647293705,501,1⟩],
  [⟨17,181,3201,7200,144781434807,5,1⟩,⟨182,263,7240,10480,230184096549,501,1⟩],
  [⟨18,182,3267,7240,150174936602,5,1⟩,⟨183,263,7280,10480,235773966102,501,1⟩],
  [⟨18,179,3333,7120,152784429536,5,1⟩,⟨180,263,7160,10480,241417407305,501,1⟩],
  [⟨18,176,3399,7000,155306385908,5,1⟩,⟨177,263,7040,10480,247114906906,501,1⟩],
  [⟨19,178,3465,7080,161662296917,5,1⟩,⟨179,263,7120,10480,252866933782,501,1⟩],
  [⟨19,176,3531,7000,164952506395,6,1⟩,⟨177,263,7040,10480,258673939248,501,1⟩],
  [⟨19,174,3597,6920,168201447012,6,1⟩,⟨175,263,6960,10480,264536357391,501,1⟩],
  [⟨20,263,8880,8880,410683895945,1006,1⟩],
  [⟨20,263,8880,8880,416391976322,1006,1⟩],
  [⟨20,263,8880,8880,422101157649,1006,1⟩],
  [⟨21,263,8880,8880,427811666647,1006,1⟩],
  [⟨21,263,8880,8880,433523718083,1006,1⟩],
  [⟨21,263,8880,8880,439237515534,1006,1⟩],
  [⟨22,263,8880,8880,444953252103,1006,1⟩],
  [⟨22,263,8880,8880,450671111073,1006,1⟩],
  [⟨22,263,8880,8880,456391266515,1006,1⟩],
  [⟨23,263,8880,8880,462113883846,1006,1⟩],
  [⟨23,263,8880,8880,467839120356,1006,1⟩],
  [⟨23,263,8880,8880,473567125683,1006,1⟩],
  [⟨24,263,8880,8880,479298042269,1006,1⟩],
  [⟨24,263,8880,8880,485032005770,1006,1⟩],
  [⟨24,263,8880,8880,490769145450,1006,1⟩],
  [⟨25,263,8880,8880,496509584537,1006,1⟩],
  [⟨25,263,8880,8880,502253440562,1006,1⟩],
  [⟨25,263,4785,10480,447946210750,507,1⟩],
  [⟨26,263,4851,10480,456172318038,507,1⟩],
  [⟨26,263,4917,10480,464470303637,507,1⟩],
  [⟨26,263,4983,10480,472840337987,507,1⟩],
  [⟨27,263,5049,10480,481282579018,507,1⟩],
  [⟨27,263,5115,10480,489797172454,507,1⟩],
  [⟨27,263,5181,10480,498384252101,507,1⟩],
  [⟨28,263,5247,10480,507043940133,507,1⟩],
  [⟨28,263,5313,10480,515776347378,508,1⟩],
  [⟨28,263,5379,10480,524581573589,508,1⟩],
  [⟨29,263,5445,10480,533459707709,508,1⟩],
  [⟨29,263,5511,10480,542410828141,508,1⟩],
  [⟨29,263,5577,10480,551435002994,508,1⟩],
  [⟨30,263,5643,10480,560532290340,508,1⟩],
  [⟨30,263,5709,10480,569702738454,509,1⟩],
  [⟨30,263,5775,10480,578946386050,509,1⟩],
  [⟨31,263,5841,10480,588263262517,509,1⟩],
  [⟨31,263,5907,10480,597653388139,509,1⟩],
  [⟨31,263,5973,10480,607116774318,510,1⟩],
  [⟨32,263,6039,10480,616653423787,510,1⟩],
  [⟨32,263,6105,10480,626263330817,510,1⟩],
  [⟨32,263,6171,10480,635946481421,511,1⟩],
  [⟨33,263,6237,10480,645702853549,511,1⟩],
  [⟨33,263,8880,8880,641361247506,1001,1⟩],
  [⟨33,263,8880,8880,647216921950,1001,1⟩],
  [⟨34,263,8880,8880,653077790287,1001,1⟩],
  [⟨34,263,8880,8880,658943889739,1001,1⟩],
  [⟨34,263,8880,8880,664815256095,1001,1⟩],
  [⟨35,263,8880,8880,670691923764,1001,1⟩],
  [⟨35,263,8880,8880,676573925840,1001,1⟩],
  [⟨35,263,8880,8880,682461294146,1001,1⟩],
  [⟨36,263,8880,8880,688354059296,1001,1⟩],
  [⟨36,263,8880,8880,694252250736,1001,1⟩],
  [⟨36,263,8880,8880,700155896796,1001,1⟩],
  [⟨37,263,8880,8880,706065024731,1001,1⟩],
  [⟨37,263,8880,8880,711979660766,1001,1⟩],
  [⟨37,263,8880,8880,717899830136,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨11,131,1881,5200,34814287013,4,1⟩],
  [⟨11,131,1947,5200,36365514335,4,1⟩],
  [⟨11,131,2013,5200,37949864079,4,1⟩],
  [⟨12,131,2079,5200,39567603219,4,1⟩],
  [⟨12,131,2145,5200,41218966747,4,1⟩],
  [⟨12,131,2211,5200,42904159451,4,1⟩],
  [⟨13,131,2277,5200,44623357619,4,1⟩],
  [⟨13,131,2343,5200,46376710660,4,1⟩],
  [⟨13,131,2409,5200,48164342639,4,1⟩],
  [⟨14,131,2475,5200,49986353740,4,1⟩],
  [⟨14,131,2541,5200,51842821639,4,1⟩],
  [⟨14,131,2607,5200,53733802806,4,1⟩],
  [⟨15,131,2673,5200,55659333725,4,1⟩],
  [⟨15,131,2739,5200,57619432047,4,1⟩],
  [⟨15,131,2805,5200,59614097665,4,1⟩],
  [⟨16,131,2871,5200,61643313725,4,1⟩],
  [⟨16,131,2937,5200,63707047571,4,1⟩],
  [⟨16,131,3003,5200,65805251633,5,1⟩],
  [⟨17,131,3069,5200,67937864247,5,1⟩],
  [⟨17,131,3135,5200,70104810429,5,1⟩],
  [⟨17,131,3201,5200,72306002591,5,1⟩],
  [⟨18,131,3267,5200,74541341213,5,1⟩],
  [⟨18,131,3333,5200,76810715462,5,1⟩],
  [⟨18,131,3399,5200,79114003776,5,1⟩],
  [⟨19,131,3465,5200,81451074399,5,1⟩]]
theorem valid : Trimmed late9 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate9
def late10 : Trial := ⟨1828,12,10,84,[22, 17, 11, 4]⟩
namespace Passlate10
def home : List (List Window) := [
  [⟨23,51,880,2000,866663300,4,1⟩,⟨52,263,2040,10480,1982809376,1,1⟩],
  [⟨18,108,680,4280,1773829670,4,1⟩,⟨109,263,4320,10480,4987673675,1,1⟩],
  [⟨12,101,440,4000,2207260926,4,1⟩,⟨102,263,4040,10480,6423568013,1,1⟩],
  [⟨5,45,231,1760,2116584120,5,1⟩,⟨46,253,1800,10080,4336003019,1,5⟩,⟨254,263,10120,10480,7879397884,1,1⟩],
  [⟨3,142,297,5640,4508699589,4,1⟩,⟨143,263,5680,10480,9362113923,1,1⟩],
  [⟨3,221,363,8800,6624902106,4,5⟩,⟨222,263,8840,10480,10877797473,1,1⟩],
  [⟨3,212,429,8440,7431906745,4,5⟩,⟨213,263,8480,10480,12432018105,1,1⟩],
  [⟨4,204,495,8120,8242041434,4,5⟩,⟨205,263,8160,10480,14029954351,1,1⟩],
  [⟨4,199,561,7920,9114646391,4,5⟩,⟨200,263,7960,10480,15676439031,1,1⟩],
  [⟨4,194,627,7720,9990865203,4,5⟩,⟨195,263,7760,10480,17375978331,1,1⟩],
  [⟨5,191,693,7600,10937196262,4,5⟩,⟨192,263,7640,10480,19132762060,1,1⟩],
  [⟨5,188,759,7480,11901079289,4,5⟩,⟨189,263,7520,10480,20950671900,1,1⟩],
  [⟨5,186,825,7400,12924976079,4,5⟩,⟨187,263,7440,10480,22833290265,1,1⟩],
  [⟨6,184,891,7320,13974852400,4,5⟩,⟨185,263,7360,10480,24783910698,1,1⟩],
  [⟨6,248,957,9880,32808983274,4,5⟩,⟨249,263,9920,10480,26805549946,1,1⟩],
  [⟨6,248,1023,9880,35314238583,4,5⟩,⟨249,263,9920,10480,28900961477,1,1⟩],
  [⟨7,248,1089,9880,37904165313,4,5⟩,⟨249,263,9920,10480,31072650110,1,1⟩],
  [⟨7,248,1155,9880,40581466956,4,5⟩,⟨249,263,9920,10480,33322887346,1,1⟩],
  [⟨7,248,1221,9880,43348609834,4,5⟩,⟨249,263,9920,10480,35653727030,1,1⟩],
  [⟨8,248,1287,9880,46207837753,4,6⟩,⟨249,263,9920,10480,38067021023,1,1⟩],
  [⟨8,248,1353,9880,49161186709,4,6⟩,⟨249,263,9920,10480,40564434603,1,1⟩],
  [⟨8,248,1419,9880,52210499426,4,6⟩,⟨249,263,9920,10480,43147461382,1,1⟩],
  [⟨9,248,1485,9880,55357439516,4,6⟩,⟨249,263,9920,10480,45817437576,1,6⟩],
  [⟨9,248,1551,9880,58603505138,4,6⟩,⟨249,263,9920,10480,48575555523,1,6⟩],
  [⟨9,248,1617,9880,61950042027,4,6⟩,⟨249,263,9920,10480,51422876363,1,7⟩],
  [⟨10,248,1683,9880,65398255832,4,7⟩,⟨249,263,9920,10480,54360341858,1,7⟩],
  [⟨10,248,1749,9880,68949223715,4,7⟩,⟨249,263,9920,10480,57388785333,6,8⟩],
  [⟨10,248,1815,9880,77704632823,4,6⟩,⟨249,263,9920,10480,60508941753,6,9⟩],
  [⟨11,248,1881,9880,81666108208,4,6⟩,⟨249,263,9920,10480,63721456961,6,9⟩],
  [⟨11,248,1947,9880,85736310112,5,6⟩,⟨249,263,9920,10480,67026896111,7,10⟩],
  [⟨11,248,2013,9880,89916007148,5,6⟩,⟨249,263,9920,10480,70425751349,7,11⟩],
  [⟨12,248,2079,9880,94205879579,5,6⟩,⟨249,263,9920,10480,73918448785,7,13⟩],
  [⟨12,247,2145,9840,98295034721,5,6⟩,⟨248,263,9880,10480,141115923371,501,1⟩],
  [⟨12,238,2211,9480,99825403065,5,5⟩,⟨239,263,9520,10480,144895458857,501,1⟩],
  [⟨13,236,2277,9400,103573035962,5,5⟩,⟨237,263,9440,10480,148690935311,501,1⟩],
  [⟨13,228,2343,9080,105152582619,5,1⟩,⟨229,263,9120,10480,152502455573,501,1⟩],
  [⟨13,221,2409,8800,106914752746,5,1⟩,⟨222,263,8840,10480,156330107535,501,1⟩],
  [⟨14,219,2475,8720,110532851242,5,1⟩,⟨220,263,8760,10480,160173965833,501,1⟩],
  [⟨14,213,2541,8480,112461924980,5,1⟩,⟨214,263,8520,10480,186757167917,501,1⟩],
  [⟨14,206,2607,8200,113790092828,5,1⟩,⟨207,263,8240,10480,191063497931,501,1⟩],
  [⟨15,206,2673,8200,118198068218,5,1⟩,⟨207,263,8240,10480,195387049233,501,1⟩],
  [⟨15,200,2739,7960,119750561968,5,1⟩,⟨201,263,8000,10480,199727899859,501,1⟩],
  [⟨15,195,2805,7760,121638287386,5,1⟩,⟨196,263,7800,10480,204086116822,501,1⟩],
  [⟨16,195,2871,7760,126067971509,5,1⟩,⟨196,263,7800,10480,208461757200,501,1⟩],
  [⟨16,190,2937,7560,127782286039,5,1⟩,⟨191,263,7600,10480,212566975507,501,1⟩],
  [⟨16,186,3003,7400,129925862412,5,1⟩,⟨187,263,7440,10480,216556558129,501,1⟩],
  [⟨17,187,3069,7440,134999451870,5,1⟩,⟨188,263,7480,10480,220550777812,501,1⟩],
  [⟨17,183,3135,7280,137034730058,5,1⟩,⟨184,263,7320,10480,224549741828,501,1⟩],
  [⟨17,186,3201,7400,148128994290,5,1⟩,⟨187,263,7440,10480,230084955654,501,1⟩],
  [⟨18,187,3267,7440,153654776323,5,1⟩,⟨188,263,7480,10480,235673253488,501,1⟩],
  [⟨18,184,3333,7320,156400492179,5,1⟩,⟨185,263,7360,10480,241315140194,501,1⟩],
  [⟨18,181,3399,7200,159061369209,5,1⟩,⟨182,263,7240,10480,247011102435,501,1⟩],
  [⟨19,183,3465,7280,165557669478,5,1⟩,⟨184,263,7320,10480,252761608988,501,1⟩],
  [⟨19,181,3531,7200,168992041989,6,1⟩,⟨182,263,7240,10480,258567111066,501,1⟩],
  [⟨19,179,3597,7120,172387880833,6,1⟩,⟨180,263,7160,10480,264428042636,501,1⟩],
  [⟨20,263,8880,8880,410540742540,1006,1⟩],
  [⟨20,263,8880,8880,416247044911,1006,1⟩],
  [⟨20,263,8880,8880,421954453028,1006,1⟩],
  [⟨21,263,8880,8880,427663193513,1006,1⟩],
  [⟨21,263,8880,8880,433373481036,1006,1⟩],
  [⟨21,263,8880,8880,439085519085,1006,1⟩],
  [⟨22,263,8880,8880,444799500677,1006,1⟩],
  [⟨22,263,8880,8880,450515609013,1006,1⟩],
  [⟨22,263,8880,8880,456234018083,1006,1⟩],
  [⟨23,263,8880,8880,461954893232,1006,1⟩],
  [⟨23,263,8880,8880,467678391674,1006,1⟩],
  [⟨23,263,8880,8880,473404662981,1006,1⟩],
  [⟨24,263,8880,8880,479133849527,1006,1⟩],
  [⟨24,263,8880,8880,484866086906,1006,1⟩],
  [⟨24,263,8880,8880,490601504319,1006,1⟩],
  [⟨25,263,4653,10480,431555694579,506,1⟩],
  [⟨25,263,4719,10480,439637164824,506,1⟩],
  [⟨25,263,4785,10480,447790150043,507,1⟩],
  [⟨26,263,4851,10480,456014846388,507,1⟩],
  [⟨26,263,4917,10480,464311436885,507,1⟩],
  [⟨26,263,4983,10480,472680091745,507,1⟩],
  [⟨27,263,5049,10480,481120968669,507,1⟩],
  [⟨27,263,5115,10480,489634213150,507,1⟩],
  [⟨27,263,5181,10480,498219958763,507,1⟩],
  [⟨28,263,5247,10480,506878327455,507,1⟩],
  [⟨28,263,5313,10480,515609429824,508,1⟩],
  [⟨28,263,5379,10480,524413365394,508,1⟩],
  [⟨29,263,5445,10480,533290222883,508,1⟩],
  [⟨29,263,5511,10480,542240080465,508,1⟩],
  [⟨29,263,5577,10480,551263006026,508,1⟩],
  [⟨30,263,5643,10480,560359057412,508,1⟩],
  [⟨30,263,5709,10480,569528282677,509,1⟩],
  [⟨30,263,5775,10480,578770720316,509,1⟩],
  [⟨31,263,5841,10480,588086399495,509,1⟩],
  [⟨31,263,5907,10480,597475340284,509,1⟩],
  [⟨31,263,5973,10480,606937553869,509,1⟩],
  [⟨32,263,6039,10480,616473042769,510,1⟩],
  [⟨32,263,6105,10480,626081801044,510,1⟩],
  [⟨32,263,6171,10480,635763814499,510,1⟩],
  [⟨33,263,6237,10480,645519060876,511,1⟩],
  [⟨33,263,6303,10480,655347510054,511,1⟩],
  [⟨33,263,6369,10480,665249124227,511,1⟩],
  [⟨34,263,8880,8880,652863302122,1001,1⟩],
  [⟨34,263,8880,8880,658727772395,1001,1⟩],
  [⟨34,263,8880,8880,664597512318,1001,1⟩],
  [⟨35,263,8880,8880,670472556279,1001,1⟩],
  [⟨35,263,8880,8880,676352937347,1001,1⟩],
  [⟨35,263,8880,8880,682238687327,1001,1⟩],
  [⟨36,263,8880,8880,688129836810,1001,1⟩],
  [⟨36,263,8880,8880,694026415223,1001,1⟩],
  [⟨36,263,8880,8880,699928450874,1001,1⟩],
  [⟨37,263,8880,8880,705835971000,1001,1⟩],
  [⟨37,263,8880,8880,711749001807,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨11,131,1881,5200,34801609018,4,1⟩],
  [⟨11,131,1947,5200,36352555542,4,1⟩],
  [⟨11,131,2013,5200,37936632309,4,1⟩],
  [⟨12,131,2079,5200,39554106051,4,1⟩],
  [⟨12,131,2145,5200,41205211510,4,1⟩],
  [⟨12,131,2211,5200,42890153229,4,1⟩],
  [⟨13,131,2277,5200,44609107247,4,1⟩],
  [⟨13,131,2343,5200,46362222726,4,1⟩],
  [⟨13,131,2409,5200,48149623490,4,1⟩],
  [⟨14,131,2475,5200,49971409483,4,1⟩],
  [⟨14,131,2541,5200,51827658145,4,1⟩],
  [⟨14,131,2607,5200,53718425715,4,1⟩],
  [⟨15,131,2673,5200,55643748453,4,1⟩],
  [⟨15,131,2739,5200,57603643789,4,1⟩],
  [⟨15,131,2805,5200,59598111403,4,1⟩],
  [⟨16,131,2871,5200,61627134234,4,1⟩],
  [⟨16,131,2937,5200,63690679427,4,1⟩],
  [⟨16,131,3003,5200,65788699214,5,1⟩],
  [⟨17,131,3069,5200,67921131745,5,1⟩],
  [⟨17,131,3135,5200,70087901855,5,1⟩],
  [⟨17,131,3201,5200,72288921780,5,1⟩],
  [⟨18,131,3267,5200,74524091831,5,1⟩],
  [⟨18,131,3333,5200,76793301014,5,1⟩],
  [⟨18,131,3399,5200,79096427610,5,1⟩],
  [⟨19,131,3465,5200,81433339712,5,1⟩]]
theorem valid : Trimmed late10 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate10
end Pine71.Tests
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def late11 : Trial := ⟨1814,13,11,111,[18, 12, 6]⟩
namespace Passlate11
def home : List (List Window) := [
  [⟨19,30,720,1160,658306425,1,1⟩,⟨31,262,1200,10440,1971440348,1,1⟩],
  [⟨13,30,480,1160,923572973,4,1⟩,⟨31,262,1200,10440,2765277093,1,1⟩],
  [⟨7,71,240,2800,1839672426,4,1⟩,⟨72,262,2840,10440,6386897317,1,1⟩],
  [⟨2,91,231,3600,3012559804,4,1⟩,⟨92,262,3640,10440,7834580416,1,1⟩],
  [⟨3,218,297,8680,5619155968,4,4⟩,⟨219,262,8720,10440,9309100868,1,1⟩],
  [⟨3,226,363,9000,6681435624,4,5⟩,⟨227,262,9040,10440,10816523856,1,1⟩],
  [⟨3,217,429,8640,7501499493,4,5⟩,⟨218,262,8680,10440,12362404022,1,1⟩],
  [⟨4,209,495,8320,8326185068,4,5⟩,⟨210,262,8360,10440,13951905414,1,1⟩],
  [⟨4,203,561,8080,9188429096,4,5⟩,⟨204,262,8120,10440,15589846525,1,1⟩],
  [⟨4,199,627,7920,10107687199,4,5⟩,⟨200,262,7960,10440,17280719252,1,1⟩],
  [⟨5,195,693,7760,11038568561,4,5⟩,⟨196,262,7800,10440,19028699172,1,1⟩],
  [⟨5,192,759,7640,12018082276,4,5⟩,⟨193,262,7680,10440,20837653815,1,1⟩],
  [⟨5,190,825,7560,13058751005,4,5⟩,⟨191,262,7600,10440,22711151595,1,1⟩],
  [⟨6,189,891,7520,14174573387,4,6⟩,⟨190,262,7560,10440,24652472280,1,1⟩],
  [⟨6,251,957,10000,30609502810,4,5⟩,⟨252,262,10040,10440,26664619139,1,1⟩],
  [⟨6,250,1023,9960,32903138858,4,5⟩,⟨251,262,10000,10440,28750332531,1,1⟩],
  [⟨7,249,1089,9920,35265591574,4,6⟩,⟨250,262,9960,10440,30912104589,1,1⟩],
  [⟨7,248,1155,9880,40470788292,4,5⟩,⟨249,262,9920,10440,33152194606,1,1⟩],
  [⟨7,248,1221,9880,43234073158,4,5⟩,⟨249,262,9920,10440,35472644734,1,1⟩],
  [⟨8,249,1287,9920,43130055057,4,6⟩,⟨250,262,9960,10440,37875295686,1,1⟩],
  [⟨8,249,1353,9920,45934318869,4,7⟩,⟨250,262,9960,10440,40361802154,1,1⟩],
  [⟨8,251,1419,10000,49108413654,4,7⟩,⟨252,262,10040,10440,42933647731,1,1⟩],
  [⟨9,251,1485,10000,52124440591,4,7⟩,⟨252,262,10040,10440,45592159189,1,1⟩],
  [⟨9,251,1551,10000,55238686644,4,8⟩,⟨252,262,10040,10440,48338519983,1,6⟩],
  [⟨9,251,1617,10000,58452367903,4,8⟩,⟨252,262,10040,10440,51173782920,1,6⟩],
  [⟨10,252,1683,10040,61950141262,4,9⟩,⟨253,262,10080,10440,54098881966,1,6⟩],
  [⟨10,252,1749,10040,65378524593,5,9⟩,⟨253,262,10080,10440,57114643161,6,7⟩],
  [⟨10,252,1815,10040,68909722216,5,9⟩,⟨253,262,10080,10440,60221794678,6,7⟩],
  [⟨11,253,1881,10080,72767619209,5,10⟩,⟨254,262,10120,10440,63420976031,6,7⟩],
  [⟨11,248,1947,9880,85572233522,4,5⟩,⟨249,262,9920,10440,66712746487,6,8⟩],
  [⟨11,248,2013,9880,89749395050,5,6⟩,⟨249,262,9920,10440,70097592719,6,9⟩],
  [⟨12,248,2079,9880,94036843670,5,6⟩,⟨249,262,9920,10440,73575935753,7,9⟩],
  [⟨12,248,2145,9880,98435172784,5,6⟩,⟨249,262,9920,10440,77148137252,7,10⟩],
  [⟨12,248,2211,9880,102944901944,5,6⟩,⟨249,262,9920,10440,80814505207,7,10⟩],
  [⟨13,247,2277,9840,107219518371,5,6⟩,⟨248,262,9880,10440,84575299059,7,11⟩],
  [⟨13,238,2343,9480,108641938466,5,5⟩,⟨239,262,9520,10440,88430734332,6,13⟩],
  [⟨13,231,2409,9200,110598621169,5,1⟩,⟨232,262,9240,10440,92380986788,6,15⟩],
  [⟨14,229,2475,9120,114412617881,5,1⟩,⟨230,262,9160,10440,159405860379,501,1⟩],
  [⟨14,222,2541,8840,116120021376,5,1⟩,⟨223,262,8880,10440,185888913921,501,1⟩],
  [⟨14,215,2607,8560,117637527268,5,1⟩,⟨216,262,8600,10440,190175868428,501,1⟩],
  [⟨15,215,2673,8560,122234520699,5,1⟩,⟨216,262,8600,10440,194479984171,501,1⟩],
  [⟨15,209,2739,8320,123985117972,5,1⟩,⟨210,262,8360,10440,198801338617,501,1⟩],
  [⟨15,203,2805,8080,125561854228,5,1⟩,⟨204,262,8120,10440,203139998265,501,1⟩],
  [⟨16,203,2871,8080,130172149862,5,1⟩,⟨204,262,8120,10440,207469061297,501,1⟩],
  [⟨16,198,2937,7880,132074461543,5,1⟩,⟨199,262,7920,10440,211433419973,501,1⟩],
  [⟨16,194,3003,7720,134409629711,5,1⟩,⟨195,262,7760,10440,215402292845,501,1⟩],
  [⟨17,195,3069,7760,139676135777,5,1⟩,⟨196,262,7800,10440,219375795007,501,1⟩],
  [⟨17,191,3135,7600,141911473449,5,1⟩,⟨192,262,7640,10440,223354033079,501,1⟩],
  [⟨17,194,3201,7720,153323162508,5,1⟩,⟨195,262,7760,10440,228862430953,501,1⟩],
  [⟨18,195,3267,7760,159059580654,5,1⟩,⟨196,262,7800,10440,234423748364,501,1⟩],
  [⟨18,192,3333,7640,162022452710,5,1⟩,⟨193,262,7680,10440,240038486938,501,1⟩],
  [⟨18,189,3399,7520,164904819571,5,1⟩,⟨190,262,7560,10440,245707130128,501,1⟩],
  [⟨19,191,3465,7600,171624762110,5,1⟩,⟨192,262,7640,10440,251430143529,501,1⟩],
  [⟨19,189,3531,7520,175289006339,6,1⟩,⟨190,262,7560,10440,257207975199,501,1⟩],
  [⟨19,187,3597,7440,178919107070,6,1⟩,⟨188,262,7480,10440,263041055983,501,1⟩],
  [⟨20,262,8880,8880,408952028305,1006,1⟩],
  [⟨20,262,8880,8880,414641418627,1006,1⟩],
  [⟨20,262,8880,8880,420331985960,1006,1⟩],
  [⟨21,262,3861,10440,338296660282,505,1⟩],
  [⟨21,262,8880,8880,431717538865,1006,1⟩],
  [⟨21,262,8880,8880,437412939144,1006,1⟩],
  [⟨22,262,8880,8880,443110347314,1006,1⟩],
  [⟨22,262,8880,8880,448809945036,1006,1⟩],
  [⟨22,262,8880,8880,454511904830,1006,1⟩],
  [⟨23,262,4257,10440,382579859964,506,1⟩],
  [⟨23,262,8880,8880,465923558304,1006,1⟩],
  [⟨23,262,8880,8880,471633556129,1006,1⟩],
  [⟨24,262,4455,10440,405655112059,506,1⟩],
  [⟨24,262,4521,10440,413487171313,506,1⟩],
  [⟨24,262,4587,10440,421389811856,506,1⟩],
  [⟨25,262,4653,10440,429363268109,506,1⟩],
  [⟨25,262,4719,10440,437407760431,506,1⟩],
  [⟨25,262,4785,10440,445523495459,506,1⟩],
  [⟨26,262,4851,10440,453710666427,506,1⟩],
  [⟨26,262,4917,10440,461969453481,507,1⟩],
  [⟨26,262,4983,10440,470300023996,507,1⟩],
  [⟨27,262,5049,10440,478702532878,507,1⟩],
  [⟨27,262,5115,10440,487177122862,507,1⟩],
  [⟨27,262,5181,10440,495723924809,507,1⟩],
  [⟨28,262,5247,10440,504343057989,507,1⟩],
  [⟨28,262,5313,10440,513034630362,507,1⟩],
  [⟨28,262,5379,10440,521798738853,507,1⟩],
  [⟨29,262,5445,10440,530635469620,508,1⟩],
  [⟨29,262,5511,10440,539544898312,508,1⟩],
  [⟨29,262,5577,10440,548527090331,508,1⟩],
  [⟨30,262,5643,10440,557582101073,508,1⟩],
  [⟨30,262,5709,10440,566709976177,508,1⟩],
  [⟨30,262,5775,10440,575910751760,508,1⟩],
  [⟨31,262,5841,10440,585184454645,509,1⟩],
  [⟨31,262,5907,10440,594531102592,509,1⟩],
  [⟨31,262,5973,10440,603950704511,509,1⟩],
  [⟨32,262,6039,10440,613443260678,509,1⟩],
  [⟨32,262,6105,10440,623008762941,510,1⟩],
  [⟨32,262,6171,10440,632647194927,510,1⟩],
  [⟨33,262,6237,10440,642358532230,510,1⟩],
  [⟨33,262,6303,10440,652142742610,510,1⟩],
  [⟨33,262,6369,10440,661999786174,511,1⟩],
  [⟨34,262,6435,10440,671929615556,511,1⟩],
  [⟨34,262,6501,10440,681932176097,512,1⟩],
  [⟨34,262,6567,10440,692007406012,512,1⟩],
  [⟨35,262,6633,10440,702155236555,513,1⟩],
  [⟨35,262,8880,8880,674041176806,1001,1⟩],
  [⟨35,262,8880,8880,679912157730,1001,1⟩],
  [⟨36,262,8880,8880,685788569818,1001,1⟩],
  [⟨36,262,8880,8880,691670442137,1001,1⟩],
  [⟨36,262,8880,8880,697557802642,1001,1⟩],
  [⟨37,262,8880,8880,703450678228,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨10,131,0,0,1,0,0⟩],
  [⟨11,131,1881,5200,34712733407,4,1⟩],
  [⟨11,131,1947,5200,36261714321,4,1⟩],
  [⟨11,131,2013,5200,37843880385,4,1⟩],
  [⟨12,131,2079,5200,39459496604,4,1⟩],
  [⟨12,131,2145,5200,41108795981,4,1⟩],
  [⟨12,131,2211,5200,42791981310,4,1⟩],
  [⟨13,131,2277,5200,44509226888,4,1⟩],
  [⟨13,131,2343,5200,46260680145,4,1⟩],
  [⟨13,131,2409,5200,48046463192,4,1⟩],
  [⟨14,131,2475,5200,49866674285,4,1⟩],
  [⟨14,131,2541,5200,51721389209,4,1⟩],
  [⟨14,131,2607,5200,53610662580,4,1⟩],
  [⟨15,131,2673,5200,55534529076,4,1⟩],
  [⟨15,131,2739,5200,57493004582,4,1⟩],
  [⟨15,131,2805,5200,59486087278,4,1⟩],
  [⟨16,131,2871,5200,61513758646,4,1⟩],
  [⟨16,131,2937,5200,63575984419,4,1⟩],
  [⟨16,131,3003,5200,65672715465,4,1⟩],
  [⟨17,131,3069,5200,67803888613,4,1⟩],
  [⟨17,131,3135,5200,69969427423,5,1⟩],
  [⟨17,131,3201,5200,72169242904,5,1⟩],
  [⟨18,131,3267,5200,74403234183,5,1⟩],
  [⟨18,131,3333,5200,76671289126,5,1⟩],
  [⟨18,131,3399,5200,78973284917,5,1⟩]]
theorem valid : Trimmed late11 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate11
def late80 : Trial := ⟨1913,10,8,13,[28, 24, 19, 14, 7]⟩
namespace Passlate80
def home : List (List Window) := [
  [⟨29,58,1120,2280,946419083,4,1⟩,⟨59,265,2320,10560,3658299703,1,1⟩],
  [⟨25,82,960,3240,1578904010,4,1⟩,⟨83,265,3280,10560,5121147851,1,1⟩],
  [⟨20,27,760,1040,1157944916,4,1⟩,⟨28,265,1080,10560,3687443258,1,4⟩],
  [⟨15,79,560,3120,2441279394,4,1⟩,⟨80,265,3160,10560,8087545872,1,1⟩],
  [⟨8,32,297,1240,2159234656,4,1⟩,⟨33,265,1280,10560,9607144714,1,4⟩],
  [⟨3,69,363,2720,3687185482,4,1⟩,⟨70,265,2760,10560,11159374605,1,4⟩],
  [⟨3,149,429,5920,6273188407,4,1⟩,⟨150,265,5960,10560,12749779569,1,1⟩],
  [⟨4,198,495,7880,8271262191,4,5⟩,⟨199,265,7920,10560,14383518927,1,1⟩],
  [⟨4,263,561,10480,18862247133,4,5⟩,⟨264,265,10520,10560,16065414378,1,1⟩],
  [⟨4,257,627,10240,20628302486,4,5⟩,⟨258,265,10280,10560,17799969616,1,1⟩],
  [⟨5,252,693,10040,22443790254,4,5⟩,⟨253,265,10080,10560,19591380484,1,1⟩],
  [⟨5,248,759,9880,24324767627,4,5⟩,⟨249,265,9920,10560,21443542694,1,1⟩],
  [⟨5,248,825,9880,28572058834,4,5⟩,⟨249,265,9920,10560,23360059920,1,1⟩],
  [⟨6,248,891,9880,30946212657,4,5⟩,⟨249,265,9920,10560,25344253269,1,1⟩],
  [⟨6,248,957,9880,33397688749,4,5⟩,⟨249,265,9920,10560,27399172357,1,1⟩],
  [⟨6,248,1023,9880,35929716563,4,5⟩,⟨249,265,9920,10560,29527607836,1,1⟩],
  [⟨7,248,1089,9880,38545267969,4,5⟩,⟨249,265,9920,10560,31732105034,1,1⟩],
  [⟨7,248,1155,9880,41247069722,4,6⟩,⟨249,265,9920,10560,34014978389,1,1⟩],
  [⟨7,247,1221,9840,43921773597,4,6⟩,⟨248,265,9880,10560,36378326276,1,1⟩],
  [⟨8,247,1287,9840,46793648428,4,6⟩,⟨248,265,9880,10560,38824045955,1,1⟩],
  [⟨8,248,1353,9880,49893847369,4,6⟩,⟨249,265,9920,10560,41353848340,1,1⟩],
  [⟨8,248,1419,9880,52963484011,4,6⟩,⟨249,265,9920,10560,43969272382,1,1⟩],
  [⟨9,248,1485,9880,56129798600,4,7⟩,⟨249,265,9920,10560,46671698904,1,7⟩],
  [⟨9,248,1551,9880,59394330056,4,7⟩,⟨249,265,9920,10560,49462363767,1,7⟩],
  [⟨9,248,1617,9880,62758465244,4,7⟩,⟨249,265,9920,10560,52342370282,1,8⟩],
  [⟨10,248,1683,9880,66223450854,4,7⟩,⟨249,265,9920,10560,55312700822,1,9⟩],
  [⟨10,248,1749,9880,69790404609,5,8⟩,⟨249,265,9920,10560,58374227627,1,11⟩],
  [⟨10,248,1815,9880,78660969714,5,6⟩,⟨249,265,9920,10560,124641330573,501,1⟩],
  [⟨11,248,1881,9880,82639409141,5,6⟩,⟨249,265,9920,10560,128401708182,501,1⟩],
  [⟨11,248,1947,9880,86725826001,5,6⟩,⟨249,265,9920,10560,132177120373,501,1⟩],
  [⟨11,241,2013,9600,88966847497,5,6⟩,⟨242,265,9640,10560,135967788627,501,1⟩],
  [⟨12,239,2079,9520,92564760670,5,6⟩,⟨240,265,9560,10560,139773905455,501,1⟩],
  [⟨12,231,2145,9200,94321003240,5,1⟩,⟨232,265,9240,10560,143595638009,501,1⟩],
  [⟨12,223,2211,8880,95898603593,5,1⟩,⟨224,265,8920,10560,147433131186,501,1⟩],
  [⟨13,221,2277,8800,99385603023,5,1⟩,⟨222,265,8840,10560,151286510283,501,1⟩],
  [⟨13,214,2343,8520,101053002780,5,1⟩,⟨215,265,8560,10560,155155883298,501,1⟩],
  [⟨13,207,2409,8240,102547320114,5,1⟩,⟨208,265,8280,10560,159041342912,501,1⟩],
  [⟨14,206,2475,8200,106307995654,5,1⟩,⟨207,265,8240,10560,162942968224,501,1⟩],
  [⟨14,200,2541,7960,107976415749,5,1⟩,⟨201,265,8000,10560,189688759350,501,1⟩],
  [⟨14,194,2607,7720,109484662155,5,1⟩,⟨195,265,7760,10560,194054155848,501,1⟩],
  [⟨15,194,2673,7720,113650398222,5,1⟩,⟨195,265,7760,10560,198436763428,501,1⟩],
  [⟨15,189,2739,7520,115436170649,5,1⟩,⟨190,265,7560,10560,202836664048,501,1⟩],
  [⟨15,184,2805,7320,117082053578,5,1⟩,⟨185,265,7360,10560,207253928390,501,1⟩],
  [⟨16,184,2871,7320,121272462002,5,1⟩,⟨185,265,7360,10560,211688616976,501,1⟩],
  [⟨16,179,2937,7120,122733097472,5,1⟩,⟨180,265,7160,10560,216140781159,501,1⟩],
  [⟨16,175,3003,6960,124618761337,5,1⟩,⟨176,265,7000,10560,220610463997,501,1⟩],
  [⟨17,176,3069,7000,129436482465,5,1⟩,⟨177,265,7040,10560,225097701048,501,1⟩],
  [⟨17,172,3135,6840,131202025390,5,1⟩,⟨173,265,6880,10560,229602521070,501,1⟩],
  [⟨17,175,3201,6960,141924818497,5,1⟩,⟨176,265,7000,10560,235328522515,501,1⟩],
  [⟨18,177,3267,7040,147873507606,5,1⟩,⟨178,265,7080,10560,241015339650,501,1⟩],
  [⟨18,173,3333,6880,149623737301,5,1⟩,⟨174,265,6920,10560,246755600522,501,1⟩],
  [⟨18,170,3399,6760,151986244179,5,1⟩,⟨171,265,6800,10560,252549800446,501,1⟩],
  [⟨19,172,3465,6840,158184598053,5,1⟩,⟨173,265,6880,10560,258398417068,501,1⟩],
  [⟨19,170,3531,6760,161309572237,5,1⟩,⟨171,265,6800,10560,264301910670,501,1⟩],
  [⟨19,167,3597,6640,163545511071,6,1⟩,⟨168,265,6680,10560,270260724474,501,1⟩],
  [⟨20,265,8880,8880,417756990178,1006,1⟩],
  [⟨20,265,8880,8880,423547249213,1006,1⟩],
  [⟨20,265,8880,8880,429338337016,1006,1⟩],
  [⟨21,265,8880,8880,435130486740,1006,1⟩],
  [⟨21,265,8880,8880,440923919281,1006,1⟩],
  [⟨21,265,8880,8880,446718844067,1006,1⟩],
  [⟨22,265,8880,8880,452515459783,1006,1⟩],
  [⟨22,265,8880,8880,458313955047,1006,1⟩],
  [⟨22,265,8880,8880,464114509027,1006,1⟩],
  [⟨23,265,8880,8880,469917292023,1006,1⟩],
  [⟨23,265,8880,8880,475722465991,1006,1⟩],
  [⟨23,265,8880,8880,481530185047,1006,1⟩],
  [⟨24,265,8880,8880,487340595920,1006,1⟩],
  [⟨24,265,8880,8880,493153838383,1006,1⟩],
  [⟨24,265,8880,8880,498970045647,1006,1⟩],
  [⟨25,265,8880,8880,504789344733,1001,1⟩],
  [⟨25,265,8880,8880,510611856818,1001,1⟩],
  [⟨25,265,8880,8880,516437697555,1001,1⟩],
  [⟨26,265,8880,8880,522266977375,1001,1⟩],
  [⟨26,265,4917,10560,473487197579,507,1⟩],
  [⟨26,265,4983,10560,481971275259,507,1⟩],
  [⟨27,265,5049,10560,490527708516,507,1⟩],
  [⟨27,265,5115,10560,499156654664,507,1⟩],
  [⟨27,265,5181,10560,507858259029,507,1⟩],
  [⟨28,265,5247,10560,516632655219,508,1⟩],
  [⟨28,265,5313,10560,525479965411,508,1⟩],
  [⟨28,265,5379,10560,534400300614,508,1⟩],
  [⟨29,265,5445,10560,543393760936,508,1⟩],
  [⟨29,265,5511,10560,552460435841,508,1⟩],
  [⟨29,265,5577,10560,561600404404,508,1⟩],
  [⟨30,265,5643,10560,570813735554,509,1⟩],
  [⟨30,265,5709,10560,580100488316,509,1⟩],
  [⟨30,265,5775,10560,589460712048,509,1⟩],
  [⟨31,265,5841,10560,598894446669,509,1⟩],
  [⟨31,265,5907,10560,608401722880,510,1⟩],
  [⟨31,265,8880,8880,621977489301,1001,1⟩],
  [⟨32,265,6039,10560,627636978113,510,1⟩],
  [⟨32,265,8880,8880,633793298610,1001,1⟩],
  [⟨32,265,8880,8880,639708499430,1001,1⟩],
  [⟨33,265,8880,8880,645628625391,1001,1⟩],
  [⟨33,265,8880,8880,651553720048,1001,1⟩],
  [⟨33,265,8880,8880,657483825274,1001,1⟩],
  [⟨34,265,8880,8880,663418981330,1001,1⟩],
  [⟨34,265,8880,8880,669359226940,1001,1⟩],
  [⟨34,265,8880,8880,675304599347,1001,1⟩],
  [⟨35,265,8880,8880,681255134380,1001,1⟩],
  [⟨35,265,8880,8880,687210866510,1001,1⟩],
  [⟨35,265,8880,8880,693171828910,1001,1⟩],
  [⟨36,265,8880,8880,699138053502,1001,1⟩],
  [⟨36,265,8880,8880,705109571011,1001,1⟩],
  [⟨36,265,8880,8880,711086411013,1001,1⟩],
  [⟨37,265,8880,8880,717068601978,1001,1⟩],
  [⟨37,265,8880,8880,723056171316,1001,1⟩],
  [⟨37,265,8880,8880,729049145421,1001,1⟩],
  [⟨38,265,8880,8880,735047549702,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨2,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨3,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨4,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨5,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨6,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨7,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨8,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨9,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨10,132,0,0,1,0,0⟩],
  [⟨11,132,0,0,1,0,0⟩],
  [⟨11,132,1947,5240,37089469986,4,1⟩],
  [⟨11,132,2013,5240,38695741621,4,1⟩],
  [⟨12,132,2079,5240,40335444594,4,1⟩],
  [⟨12,132,2145,5240,42008826336,4,1⟩],
  [⟨12,132,2211,5240,43716103912,4,1⟩],
  [⟨13,132,2277,5240,45457465680,4,1⟩],
  [⟨13,132,2343,5240,47233072891,4,1⟩],
  [⟨13,132,2409,5240,49043061200,4,1⟩],
  [⟨14,132,2475,5240,50887542109,4,1⟩],
  [⟨14,132,2541,5240,52766604326,4,1⟩],
  [⟨14,132,2607,5240,54680315058,4,1⟩],
  [⟨15,132,2673,5240,56628721222,4,1⟩],
  [⟨15,132,2739,5240,58611850597,4,1⟩],
  [⟨15,132,2805,5240,60629712895,4,1⟩],
  [⟨16,132,2871,5240,62682300773,4,1⟩],
  [⟨16,132,2937,5240,64769590783,5,1⟩],
  [⟨16,132,3003,5240,66891544262,5,1⟩],
  [⟨17,132,3069,5240,69048108157,5,1⟩],
  [⟨17,132,3135,5240,71239215808,5,1⟩],
  [⟨17,132,3201,5240,73464787671,5,1⟩],
  [⟨18,132,3267,5240,75724731995,5,1⟩],
  [⟨18,132,3333,5240,78018945456,5,1⟩],
  [⟨18,132,3399,5240,80347313744,5,1⟩],
  [⟨19,132,3465,5240,82709712111,5,1⟩],
  [⟨19,132,3531,5240,85106005884,5,1⟩]]
theorem valid : Trimmed late80 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate80
end Pine71.Tests
end
end
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def late81 : Trial := ⟨1749,20,8,16,[18, 14, 9, 4]⟩
namespace Passlate81
def home : List (List Window) := [
  [⟨19,55,720,2160,880892148,4,1⟩,⟨56,255,2200,10160,3431244006,1,1⟩],
  [⟨15,89,560,3520,1573721507,4,1⟩,⟨90,255,3560,10160,4803966648,1,1⟩],
  [⟨10,34,360,1320,1244651757,4,1⟩,⟨35,255,1360,10160,6187357155,1,1⟩],
  [⟨5,50,231,1960,2184000810,4,1⟩,⟨51,255,2000,10160,7590240827,1,1⟩],
  [⟨3,157,297,6240,4650084401,4,1⟩,⟨158,255,6280,10160,9019377031,1,1⟩],
  [⟨3,205,363,8160,6233917037,4,5⟩,⟨206,255,8200,10160,10480682074,1,1⟩],
  [⟨3,197,429,7840,6997947878,4,5⟩,⟨198,255,7880,10160,11979573185,1,1⟩],
  [⟨4,255,495,10160,15941433581,4,4⟩],
  [⟨4,253,561,10080,17737144948,4,5⟩,⟨254,255,10120,10160,15109911027,1,1⟩],
  [⟨4,247,627,9840,19396968079,4,5⟩,⟨248,255,9880,10160,16750426397,1,1⟩],
  [⟨5,243,693,9680,21154457012,4,5⟩,⟨244,255,9720,10160,18446693715,1,1⟩],
  [⟨5,239,759,9520,22931550781,4,5⟩,⟨240,255,9560,10160,20202473493,1,1⟩],
  [⟨5,247,825,9840,27471350532,4,5⟩,⟨248,255,9880,10160,22021232689,1,1⟩],
  [⟨6,245,891,9760,29636657449,4,5⟩,⟨246,255,9800,10160,23906155210,1,1⟩],
  [⟨6,243,957,9680,31851415244,4,5⟩,⟨244,255,9720,10160,25860154045,1,1⟩],
  [⟨6,242,1023,9640,34204397339,4,5⟩,⟨243,255,9680,10160,27885884807,1,1⟩],
  [⟨7,241,1089,9600,36624245621,4,5⟩,⟨242,255,9640,10160,29985760322,1,1⟩],
  [⟨7,240,1155,9560,39112183951,4,6⟩,⟨241,255,9600,10160,32161965864,1,1⟩],
  [⟨7,240,1221,9560,41783828017,4,6⟩,⟨241,255,9600,10160,34416474689,1,1⟩],
  [⟨8,241,1287,9600,44668976554,4,6⟩,⟨242,255,9640,10160,36751063523,1,1⟩],
  [⟨8,241,1353,9600,47531214334,4,6⟩,⟨242,255,9640,10160,39167327752,1,1⟩],
  [⟨8,242,1419,9640,50631955642,4,7⟩,⟨243,255,9680,10160,41666696104,1,1⟩],
  [⟨9,244,1485,9720,54006120096,4,7⟩,⟨245,255,9760,10160,44250444662,1,1⟩],
  [⟨9,244,1551,9720,57188347329,4,8⟩,⟨245,255,9760,10160,46919710114,1,7⟩],
  [⟨9,244,1617,9720,60469839657,4,8⟩,⟨245,255,9760,10160,49675502167,1,7⟩],
  [⟨10,244,1683,9720,63851752583,4,8⟩,⟨245,255,9760,10160,52518715087,1,8⟩],
  [⟨10,245,1749,9760,67540961012,4,9⟩,⟨246,255,9800,10160,55450138377,7,9⟩],
  [⟨10,248,1815,9880,76805126166,4,7⟩,⟨249,255,9920,10160,58470466589,7,9⟩],
  [⟨11,248,1881,9880,80750993160,4,7⟩,⟨249,255,9920,10160,61580308311,8,10⟩],
  [⟨11,248,1947,9880,84806291123,4,7⟩,⟨249,255,9920,10160,64780194360,9,12⟩],
  [⟨11,248,2013,9880,88971751874,4,7⟩,⟨249,255,9920,10160,129066805934,501,1⟩],
  [⟨12,248,2079,9880,93248020224,4,8⟩,⟨249,255,9920,10160,132689168942,501,1⟩],
  [⟨12,248,2145,9880,97635661479,4,8⟩,⟨249,255,9920,10160,136326739421,501,1⟩],
  [⟨12,248,2211,9880,102135168320,5,8⟩,⟨249,255,9920,10160,139979650773,501,1⟩],
  [⟨13,248,2277,9880,106746967100,5,8⟩,⟨249,255,9920,10160,143648017941,501,1⟩],
  [⟨13,248,2343,9880,111471423602,5,8⟩,⟨249,255,9920,10160,147331939583,501,1⟩],
  [⟨13,248,2409,9880,116308848290,5,8⟩,⟨249,255,9920,10160,151031499945,501,1⟩],
  [⟨14,248,2475,9880,121259501092,5,8⟩,⟨249,255,9920,10160,154746770491,501,1⟩],
  [⟨14,244,2541,9720,124626690081,5,8⟩,⟨245,255,9760,10160,180506084890,501,1⟩],
  [⟨14,238,2607,9480,127049782991,5,7⟩,⟨239,255,9520,10160,184669198678,501,1⟩],
  [⟨15,237,2673,9440,131661241776,5,7⟩,⟨238,255,9480,10160,188848976954,501,1⟩],
  [⟨15,231,2739,9200,133893716366,5,6⟩,⟨232,255,9240,10160,193045494818,501,1⟩],
  [⟨15,226,2805,9000,136475481995,5,6⟩,⟨227,255,9040,10160,197258816729,501,1⟩],
  [⟨16,226,2871,9000,141604050425,5,6⟩,⟨227,255,9040,10160,201184745720,501,1⟩],
  [⟨16,221,2937,8800,144045263954,5,1⟩,⟨222,255,8840,10160,205029984488,501,1⟩],
  [⟨16,217,3003,8640,146929883734,5,1⟩,⟨218,255,8680,10160,208879620934,501,1⟩],
  [⟨17,218,3069,8680,152750454432,5,1⟩,⟨219,255,8720,10160,212733766456,501,1⟩],
  [⟨17,214,3135,8520,155559759620,5,1⟩,⟨215,255,8560,10160,216592524244,501,1⟩],
  [⟨17,218,3201,8680,168531190961,5,1⟩,⟨219,255,8720,10160,221939390196,501,1⟩],
  [⟨18,220,3267,8760,175599124197,5,1⟩,⟨221,255,8800,10160,227337737850,501,1⟩],
  [⟨18,217,3333,8640,179240058348,5,1⟩,⟨218,255,8680,10160,232788047419,501,1⟩],
  [⟨18,215,3399,8560,183569130241,5,1⟩,⟨216,255,8600,10160,238290781291,501,1⟩],
  [⟨19,218,3465,8680,191800050533,6,1⟩,⟨219,255,8720,10160,243846384349,501,1⟩],
  [⟨19,216,3531,8600,196240376674,6,1⟩,⟨217,255,8640,10160,249455284292,501,1⟩],
  [⟨19,215,3597,8560,201503246628,6,1⟩,⟨216,255,8600,10160,255117891949,501,1⟩],
  [⟨20,255,8880,8880,400175921893,1006,1⟩],
  [⟨20,255,8880,8880,405775875782,1006,1⟩],
  [⟨20,255,3795,10160,321198628163,505,1⟩],
  [⟨21,255,3861,10160,328132619971,505,1⟩],
  [⟨21,255,3927,10160,335132070301,505,1⟩],
  [⟨21,255,3993,10160,342197352160,505,1⟩],
  [⟨22,255,4059,10160,349328821310,505,1⟩],
  [⟨22,255,4125,10160,356526816639,505,1⟩],
  [⟨22,255,4191,10160,363791660529,505,1⟩],
  [⟨23,255,4257,10160,371123659213,505,1⟩],
  [⟨23,255,4323,10160,378523103141,505,1⟩],
  [⟨23,255,4389,10160,385990267331,506,1⟩],
  [⟨24,255,4455,10160,393525411719,506,1⟩],
  [⟨24,255,4521,10160,401128781505,506,1⟩],
  [⟨24,255,4587,10160,408800607492,506,1⟩],
  [⟨25,255,4653,10160,416541106418,506,1⟩],
  [⟨25,255,4719,10160,424350481290,506,1⟩],
  [⟨25,255,4785,10160,432228921701,506,1⟩],
  [⟨26,255,4851,10160,440176604153,506,1⟩],
  [⟨26,255,4917,10160,448193692362,506,1⟩],
  [⟨26,255,4983,10160,456280337567,506,1⟩],
  [⟨27,255,5049,10160,464436678829,506,1⟩],
  [⟨27,255,5115,10160,472662843321,506,1⟩],
  [⟨27,255,5181,10160,480958946616,506,1⟩],
  [⟨28,255,5247,10160,489325092968,507,1⟩],
  [⟨28,255,5313,10160,497761375583,507,1⟩],
  [⟨28,255,5379,10160,506267876891,507,1⟩],
  [⟨29,255,5445,10160,514844668803,507,1⟩],
  [⟨29,255,5511,10160,523491812968,507,1⟩],
  [⟨29,255,5577,10160,532209361022,507,1⟩],
  [⟨30,255,5643,10160,540997354833,507,1⟩],
  [⟨30,255,5709,10160,549855826732,507,1⟩],
  [⟨30,255,5775,10160,558784799748,508,1⟩],
  [⟨31,255,5841,10160,567784287835,508,1⟩],
  [⟨31,255,5907,10160,576854296083,508,1⟩],
  [⟨31,255,5973,10160,585994820941,508,1⟩],
  [⟨32,255,6039,10160,595205850414,508,1⟩],
  [⟨32,255,6105,10160,604487364274,508,1⟩],
  [⟨32,255,6171,10160,613839334252,508,1⟩],
  [⟨33,255,6237,10160,623261724227,509,1⟩],
  [⟨33,255,6303,10160,632754490416,509,1⟩],
  [⟨33,255,6369,10160,642317581550,509,1⟩],
  [⟨34,255,6435,10160,651950939054,509,1⟩],
  [⟨34,255,6501,10160,661654497211,510,1⟩],
  [⟨34,255,6567,10160,671428183331,510,1⟩],
  [⟨35,255,6633,10160,681271917914,510,1⟩],
  [⟨35,255,6699,10160,691185614798,510,1⟩],
  [⟨35,255,6765,10160,701169181318,511,1⟩],
  [⟨36,255,6831,10160,711222518447,511,1⟩],
  [⟨36,255,6897,10160,721345520943,512,1⟩],
  [⟨36,255,6963,10160,731538077481,512,1⟩],
  [⟨37,255,7029,10160,741800070793,512,1⟩],
  [⟨37,255,7095,10160,752131377792,513,1⟩],
  [⟨37,255,7161,10160,762531869704,514,1⟩],
  [⟨38,255,7227,10160,773001412182,514,1⟩]]
def far : List (List Window) := [
  [⟨1,127,0,0,1,0,0⟩],
  [⟨2,127,0,0,1,0,0⟩],
  [⟨2,127,0,0,1,0,0⟩],
  [⟨2,127,0,0,1,0,0⟩],
  [⟨3,127,0,0,1,0,0⟩],
  [⟨3,127,0,0,1,0,0⟩],
  [⟨3,127,0,0,1,0,0⟩],
  [⟨4,127,0,0,1,0,0⟩],
  [⟨4,127,0,0,1,0,0⟩],
  [⟨4,127,0,0,1,0,0⟩],
  [⟨5,127,0,0,1,0,0⟩],
  [⟨5,127,0,0,1,0,0⟩],
  [⟨5,127,0,0,1,0,0⟩],
  [⟨6,127,0,0,1,0,0⟩],
  [⟨6,127,0,0,1,0,0⟩],
  [⟨6,127,0,0,1,0,0⟩],
  [⟨7,127,0,0,1,0,0⟩],
  [⟨7,127,0,0,1,0,0⟩],
  [⟨7,127,0,0,1,0,0⟩],
  [⟨8,127,0,0,1,0,0⟩],
  [⟨8,127,0,0,1,0,0⟩],
  [⟨8,127,0,0,1,0,0⟩],
  [⟨9,127,0,0,1,0,0⟩],
  [⟨9,127,0,0,1,0,0⟩],
  [⟨9,127,0,0,1,0,0⟩],
  [⟨10,127,0,0,1,0,0⟩],
  [⟨10,127,0,0,1,0,0⟩],
  [⟨10,127,0,0,1,0,0⟩],
  [⟨11,127,1881,5040,33585030906,4,1⟩],
  [⟨11,127,1947,5040,35083864133,4,1⟩],
  [⟨11,127,2013,5040,36614731153,4,1⟩],
  [⟨12,127,2079,5040,38177878141,4,1⟩],
  [⟨12,127,2145,5040,39773520175,4,1⟩],
  [⟨12,127,2211,5040,41401842974,4,1⟩],
  [⟨13,127,2277,5040,43063004570,4,1⟩],
  [⟨13,127,2343,5040,44757136881,4,1⟩],
  [⟨13,127,2409,5040,46484347224,4,1⟩],
  [⟨14,127,2475,5040,48244719723,4,1⟩],
  [⟨14,127,2541,5040,50038316660,4,1⟩],
  [⟨14,127,2607,5040,51865179731,4,1⟩],
  [⟨15,127,2673,5040,53725331237,4,1⟩],
  [⟨15,127,2739,5040,55618775194,4,1⟩],
  [⟨15,127,2805,5040,57545498384,4,1⟩],
  [⟨16,127,2871,5040,59505471326,4,1⟩],
  [⟨16,127,2937,5040,61498649194,4,1⟩],
  [⟨16,127,3003,5040,63524972671,4,1⟩],
  [⟨17,127,3069,5040,65584368744,4,1⟩],
  [⟨17,127,3135,5040,67676751444,4,1⟩],
  [⟨17,127,3201,5040,69802022542,4,1⟩],
  [⟨18,127,3267,5040,71960072191,4,1⟩],
  [⟨18,127,3333,5040,74150779521,4,1⟩],
  [⟨18,127,3399,5040,76374013201,5,1⟩],
  [⟨19,127,3465,5040,78629631950,5,1⟩],
  [⟨19,127,3531,5040,80917485022,5,1⟩]]
theorem valid : Trimmed late81 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate81
def late82 : Trial := ⟨1421,25,8,36,[14, 10, 6]⟩
namespace Passlate82
def home : List (List Window) := [
  [⟨15,50,560,1960,756507908,4,1⟩,⟨51,250,2000,9960,3062655928,1,1⟩],
  [⟨11,68,400,2680,1238560310,4,1⟩,⟨69,250,2720,9960,4290090318,1,1⟩],
  [⟨7,86,240,3400,1796002651,4,1⟩,⟨87,250,3440,9960,5529899053,1,1⟩],
  [⟨2,65,231,2560,2251065259,4,1⟩,⟨66,250,2600,9960,6790975870,1,1⟩],
  [⟨3,192,297,7640,4682670442,4,5⟩,⟨193,250,7680,9960,8080307651,1,1⟩],
  [⟨3,182,363,7240,5312273800,4,5⟩,⟨183,250,7280,9960,9404055354,1,1⟩],
  [⟨3,175,429,6960,5970812025,4,5⟩,⟨176,250,7000,9960,10767853321,1,1⟩],
  [⟨4,170,495,6760,6661394699,4,5⟩,⟨171,250,6800,9960,12176908227,1,1⟩],
  [⟨4,165,561,6560,7351315618,4,5⟩,⟨166,250,6600,9960,13636036337,1,1⟩],
  [⟨4,162,627,6440,8097582707,4,5⟩,⟨163,250,6480,9960,15149680965,1,1⟩],
  [⟨5,217,693,8640,18149889573,4,5⟩,⟨218,250,8680,9960,16721924726,1,1⟩],
  [⟨5,214,759,8520,19724937049,4,5⟩,⟨215,250,8560,9960,18356501868,1,1⟩],
  [⟨5,221,825,8800,23637569493,4,5⟩,⟨222,250,8840,9960,20056812445,1,1⟩],
  [⟨6,219,891,8720,25512078166,4,5⟩,⟨220,250,8760,9960,21825938624,1,1⟩],
  [⟨6,217,957,8640,27429742862,4,5⟩,⟨218,250,8680,9960,23666662809,1,1⟩],
  [⟨6,217,1023,8640,29563448976,4,5⟩,⟨218,250,8680,9960,25581487040,1,6⟩],
  [⟨7,216,1089,8600,31678759741,4,6⟩,⟨217,250,8640,9960,27572653090,1,7⟩],
  [⟨7,216,1155,8600,33958474881,4,6⟩,⟨217,250,8640,9960,77579207451,501,6⟩],
  [⟨7,216,1221,8600,36318241061,4,6⟩,⟨217,250,8640,9960,80825446059,501,6⟩],
  [⟨8,217,1287,8640,38882166029,4,6⟩,⟨218,250,8680,9960,84082586568,501,1⟩],
  [⟨8,218,1353,8680,41549930581,4,7⟩,⟨219,250,8720,9960,87351435560,501,1⟩],
  [⟨8,219,1419,8720,44324510301,4,7⟩,⟨220,250,8760,9960,90632678916,501,1⟩],
  [⟨9,219,1485,8720,47054578253,4,7⟩,⟨220,250,8760,9960,93926901945,501,1⟩],
  [⟨9,219,1551,8720,49873636009,4,8⟩,⟨220,250,8760,9960,97234605590,501,1⟩],
  [⟨9,220,1617,8760,52960825924,4,8⟩,⟨221,250,8800,9960,100556219594,501,1⟩],
  [⟨10,220,1683,8760,55973603763,4,9⟩,⟨221,250,8800,9960,103892113267,501,1⟩],
  [⟨10,221,1749,8800,59282681055,4,9⟩,⟨222,250,8840,9960,107242604358,501,1⟩],
  [⟨10,231,1815,9200,69076505924,4,9⟩,⟨232,250,9240,9960,110607966423,501,1⟩],
  [⟨11,231,1881,9200,72705641476,4,10⟩,⟨232,250,9240,9960,113988434961,501,1⟩],
  [⟨11,231,1947,9200,76438030338,4,10⟩,⟨232,250,9240,9960,117384212571,501,1⟩],
  [⟨11,232,2013,9240,80549045508,4,11⟩,⟨233,250,9280,9960,120795473301,501,1⟩],
  [⟨12,232,2079,9240,84506061076,4,11⟩,⟨233,250,9280,9960,124222366334,501,1⟩],
  [⟨12,232,2145,9240,88568305023,5,11⟩,⟨233,250,9280,9960,127665019130,501,1⟩],
  [⟨12,232,2211,9240,92736121005,5,12⟩,⟨233,250,9280,9960,131123540111,501,1⟩],
  [⟨13,233,2277,9280,97353976146,5,13⟩,⟨234,250,9320,9960,134598020967,501,1⟩],
  [⟨13,233,2343,9280,101752449576,5,13⟩,⟨234,250,9320,9960,138088538650,501,1⟩],
  [⟨13,233,2409,9280,106257744440,5,13⟩,⟨234,250,9320,9960,141595157089,501,1⟩],
  [⟨14,233,2475,9280,110870005312,5,14⟩,⟨234,250,9320,9960,145117928692,501,1⟩],
  [⟨14,230,2541,9160,114322485864,5,11⟩,⟨231,250,9200,9960,165672248338,501,1⟩],
  [⟨14,224,2607,8920,116426560741,5,9⟩,⟨225,250,8960,9960,169180121398,501,1⟩],
  [⟨15,224,2673,8920,121167613220,5,9⟩,⟨225,250,8960,9960,172692310675,501,1⟩],
  [⟨15,219,2739,8720,123576993014,5,8⟩,⟨220,250,8760,9960,176208962962,501,1⟩],
  [⟨15,215,2805,8560,126372763410,5,7⟩,⟨216,250,8600,9960,179730213237,501,1⟩],
  [⟨16,216,2871,8600,131746127814,5,7⟩,⟨217,250,8640,9960,183256185767,501,1⟩],
  [⟨16,212,2937,8440,134483901914,5,7⟩,⟨213,250,8480,9960,186786995082,501,1⟩],
  [⟨16,209,3003,8320,137706716401,5,7⟩,⟨210,250,8360,9960,190322746851,501,1⟩],
  [⟨17,211,3069,8400,143901266337,5,7⟩,⟨212,250,8440,9960,193863538659,501,1⟩],
  [⟨17,209,3135,8320,147770482309,5,7⟩,⟨210,250,8360,9960,197409460713,501,1⟩],
  [⟨17,213,3201,8480,160194916420,5,7⟩,⟨214,250,8520,9960,202411874134,501,1⟩],
  [⟨18,216,3267,8600,167791378586,6,7⟩,⟨217,250,8640,9960,207467423263,501,1⟩],
  [⟨18,215,3333,8560,172748044569,6,7⟩,⟨216,250,8600,9960,212576555517,501,1⟩],
  [⟨18,214,3399,8520,177747840138,6,7⟩,⟨215,250,8560,9960,217739699226,501,1⟩],
  [⟨19,220,3465,8760,188261645797,6,8⟩,⟨221,250,8800,9960,222957264052,501,1⟩],
  [⟨19,221,3531,8800,195167250880,6,8⟩,⟨222,250,8840,9960,228229641397,501,1⟩],
  [⟨19,222,3597,8840,202232722021,6,9⟩,⟨223,250,8880,9960,233557204821,501,1⟩],
  [⟨20,250,8880,8880,372803343008,1006,7⟩],
  [⟨20,250,8880,8880,378076694746,1006,6⟩],
  [⟨20,250,3795,9960,294603405096,505,1⟩],
  [⟨21,250,3861,9960,301148891019,505,1⟩],
  [⟨21,250,3927,9960,307761345010,505,1⟩],
  [⟨21,250,3993,9960,314441091294,505,1⟩],
  [⟨22,250,4059,9960,321188436353,505,1⟩],
  [⟨22,250,4125,9960,328003669379,506,1⟩],
  [⟨22,250,4191,9960,334887062709,506,1⟩],
  [⟨23,250,4257,9960,341838872261,506,1⟩],
  [⟨23,250,4323,9960,348859337961,506,1⟩],
  [⟨23,250,4389,9960,355948684158,506,1⟩],
  [⟨24,250,4455,9960,363107120036,506,1⟩],
  [⟨24,250,4521,9960,370334840012,506,1⟩],
  [⟨24,250,4587,9960,377632024131,506,1⟩],
  [⟨25,250,4653,9960,384998838449,506,1⟩],
  [⟨25,250,4719,9960,392435435408,506,1⟩],
  [⟨25,250,4785,9960,399941954199,506,1⟩],
  [⟨26,250,4851,9960,407518521125,506,1⟩],
  [⟨26,250,4917,9960,415165249947,507,1⟩],
  [⟨26,250,4983,9960,422882242220,507,1⟩],
  [⟨27,250,5049,9960,430669587630,507,1⟩],
  [⟨27,250,5115,9960,438527364313,507,1⟩],
  [⟨27,250,5181,9960,446455639168,507,1⟩],
  [⟨28,250,5247,9960,454454468164,507,1⟩],
  [⟨28,250,5313,9960,462523896635,507,1⟩],
  [⟨28,250,5379,9960,470663959569,507,1⟩],
  [⟨29,250,5445,9960,478874681885,508,1⟩],
  [⟨29,250,5511,9960,487156078712,508,1⟩],
  [⟨29,250,5577,9960,495508155646,508,1⟩],
  [⟨30,250,5643,9960,503930909007,508,1⟩],
  [⟨30,250,5709,9960,512424326091,508,1⟩],
  [⟨30,250,5775,9960,520988385407,508,1⟩],
  [⟨31,250,5841,9960,529623056914,508,1⟩],
  [⟨31,250,5907,9960,538328302243,509,1⟩],
  [⟨31,250,5973,9960,547104074921,509,1⟩],
  [⟨32,250,6039,9960,555950320579,509,1⟩],
  [⟨32,250,6105,9960,564866977160,509,1⟩],
  [⟨32,250,6171,9960,573853975118,510,7⟩],
  [⟨33,250,6237,9960,582911237610,510,7⟩],
  [⟨33,250,6303,9960,592038680682,510,7⟩],
  [⟨33,250,6369,9960,601236213451,511,7⟩],
  [⟨34,250,6435,9960,610503738276,511,7⟩],
  [⟨34,250,6501,9960,619841150933,511,7⟩],
  [⟨34,250,6567,9960,629248340770,512,8⟩],
  [⟨35,250,6633,9960,638725190871,512,8⟩],
  [⟨35,250,6699,9960,648271578206,513,8⟩],
  [⟨35,250,6765,9960,657887373777,513,8⟩],
  [⟨36,250,6831,9960,667572442763,514,8⟩],
  [⟨36,250,6897,9960,677326644654,515,8⟩],
  [⟨36,250,6963,9960,687149833389,516,8⟩],
  [⟨37,250,7029,9960,697041857478,517,8⟩],
  [⟨37,250,8880,8880,653011133364,1001,1⟩],
  [⟨37,250,8880,8880,658549343379,1001,1⟩],
  [⟨38,250,8880,8880,664093829523,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,125,0,0,1,0,0⟩],
  [⟨2,125,0,0,1,0,0⟩],
  [⟨2,125,0,0,1,0,0⟩],
  [⟨2,125,0,0,1,0,0⟩],
  [⟨3,125,0,0,1,0,0⟩],
  [⟨3,125,0,0,1,0,0⟩],
  [⟨3,125,0,0,1,0,0⟩],
  [⟨4,125,0,0,1,0,0⟩],
  [⟨4,125,0,0,1,0,0⟩],
  [⟨4,125,0,0,1,0,0⟩],
  [⟨5,125,0,0,1,0,0⟩],
  [⟨5,125,0,0,1,0,0⟩],
  [⟨5,125,0,0,1,0,0⟩],
  [⟨6,125,0,0,1,0,0⟩],
  [⟨6,125,0,0,1,0,0⟩],
  [⟨6,125,0,0,1,0,0⟩],
  [⟨7,125,0,0,1,0,0⟩],
  [⟨7,125,0,0,1,0,0⟩],
  [⟨7,125,0,0,1,0,0⟩],
  [⟨8,125,0,0,1,0,0⟩],
  [⟨8,125,0,0,1,0,0⟩],
  [⟨8,125,0,0,1,0,0⟩],
  [⟨9,125,0,0,1,0,0⟩],
  [⟨9,125,0,0,1,0,0⟩],
  [⟨9,125,0,0,1,0,0⟩],
  [⟨10,125,0,0,1,0,0⟩],
  [⟨10,125,1749,4960,28310170964,4,1⟩],
  [⟨10,125,1815,4960,29677588562,4,1⟩],
  [⟨11,125,1881,4960,31077197150,4,1⟩],
  [⟨11,125,1947,4960,32509257845,4,1⟩],
  [⟨11,125,2013,4960,33973996870,4,1⟩],
  [⟨12,125,2079,4960,35471607752,4,1⟩],
  [⟨12,125,2145,4960,37002253397,4,1⟩],
  [⟨12,125,2211,4960,38566068052,4,1⟩],
  [⟨13,125,2277,4960,40163159146,4,1⟩],
  [⟨13,125,2343,4960,41793609023,4,1⟩],
  [⟨13,125,2409,4960,43457476563,4,1⟩],
  [⟨14,125,2475,4960,45154798692,4,1⟩],
  [⟨14,125,2541,4960,46885591798,4,1⟩],
  [⟨14,125,2607,4960,48649853037,4,1⟩],
  [⟨15,125,2673,4960,50447561560,4,1⟩],
  [⟨15,125,2739,4960,52278679646,4,1⟩],
  [⟨15,125,2805,4960,54143153746,4,1⟩],
  [⟨16,125,2871,4960,56040915464,4,1⟩],
  [⟨16,125,2937,4960,57971882450,4,1⟩],
  [⟨16,125,3003,4960,59935959238,4,1⟩],
  [⟨17,125,3069,4960,61933038011,4,1⟩],
  [⟨17,125,3135,4960,63962999313,5,1⟩],
  [⟨17,125,3201,4960,66025712703,5,1⟩],
  [⟨18,125,3267,4960,68121037358,5,1⟩],
  [⟨18,125,3333,4960,70248822633,5,1⟩],
  [⟨18,125,3399,4960,72408908571,5,1⟩],
  [⟨19,125,3465,4960,74601126376,5,1⟩],
  [⟨19,125,3531,4960,76825298850,5,1⟩]]
theorem valid : Trimmed late82 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate82
end Pine71.Tests
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def clamp13 : Trial := ⟨1387,12,13,84,[5]⟩
namespace Passclamp13
def home : List (List Window) := [
  [⟨6,14,200,520,386872337,1,1⟩,⟨15,193,560,7680,1478662404,4,1⟩,⟨194,263,7720,10480,3103910047,1,1⟩],
  [⟨2,49,99,1920,1222139864,4,1⟩,⟨50,263,1960,10480,2426731925,1,1⟩],
  [⟨2,155,165,6160,2823343873,4,1⟩,⟨156,263,6200,10480,5607404237,1,1⟩],
  [⟨2,245,231,9760,4406375845,4,5⟩,⟨246,263,9800,10480,6889365425,1,1⟩],
  [⟨3,229,297,9120,5086309660,4,5⟩,⟨230,263,9160,10480,8202152301,1,1⟩],
  [⟨3,217,363,8640,5781366920,4,5⟩,⟨218,263,8680,10480,9552414528,1,1⟩],
  [⟨3,209,429,8320,6519221706,4,5⟩,⟨210,263,8360,10480,10946228933,1,1⟩],
  [⟨4,202,495,8040,7270395404,4,5⟩,⟨203,263,8080,10480,12389197604,1,1⟩],
  [⟨4,197,561,7840,8066089846,4,5⟩,⟨198,263,7880,10480,13886485081,1,1⟩],
  [⟨4,193,627,7680,8897738879,4,5⟩,⟨194,263,7720,10480,15442836910,1,1⟩],
  [⟨5,190,693,7560,9775482225,4,5⟩,⟨191,263,7600,10480,17062594045,1,1⟩],
  [⟨5,188,759,7480,10710810251,4,5⟩,⟨189,263,7520,10480,18749708166,1,1⟩],
  [⟨5,187,825,7440,11716692320,4,6⟩,⟨188,263,7480,10480,20507759425,1,5⟩],
  [⟨6,248,891,9880,27291703067,4,5⟩,⟨249,263,9920,10480,22339976644,1,1⟩],
  [⟨6,248,957,9880,29567068335,4,5⟩,⟨249,263,9920,10480,24249259437,1,1⟩],
  [⟨6,248,1023,9880,31931114496,4,5⟩,⟨249,263,9920,10480,26238201538,1,1⟩],
  [⟨7,248,1089,9880,34386629650,4,6⟩,⟨249,263,9920,10480,28309114630,1,1⟩],
  [⟨7,248,1155,9880,36936116019,4,6⟩,⟨249,263,9920,10480,30464052033,1,1⟩],
  [⟨7,248,1221,9880,39581812170,4,6⟩,⟨249,263,9920,10480,32704831782,1,5⟩],
  [⟨8,248,1287,9880,42325714748,4,6⟩,⟨249,263,9920,10480,35033058683,1,6⟩],
  [⟨8,248,1353,9880,45169599387,4,6⟩,⟨249,263,9920,10480,37450145116,1,6⟩],
  [⟨8,248,1419,9880,48115040583,4,6⟩,⟨249,263,9920,10480,39957330402,5,6⟩],
  [⟨9,248,1485,9880,51163430352,4,7⟩,⟨249,263,9920,10480,42555698671,5,7⟩],
  [⟨9,248,1551,9880,54315995603,4,7⟩,⟨249,263,9920,10480,45246195194,6,7⟩],
  [⟨9,248,1617,9880,57573814176,4,7⟩,⟨249,263,9920,10480,48029641225,6,8⟩],
  [⟨10,248,1683,9880,60937829562,4,7⟩,⟨249,263,9920,10480,50906747406,6,9⟩],
  [⟨10,248,1749,9880,64408864330,5,7⟩,⟨249,263,9920,10480,53878125809,6,9⟩],
  [⟨10,248,1815,9880,72540820410,5,6⟩,⟨249,263,9920,10480,56944300728,7,10⟩],
  [⟨11,248,1881,9880,76417650561,5,6⟩,⟨249,263,9920,10480,60105718312,7,11⟩],
  [⟨11,248,1947,9880,80407223814,5,6⟩,⟨249,263,9920,10480,63362755141,7,11⟩],
  [⟨11,241,2013,9600,82593264362,5,6⟩,⟨242,263,9640,10480,66715725848,7,14⟩],
  [⟨12,238,2079,9480,85821865148,5,5⟩,⟨239,263,9520,10480,128530906520,501,1⟩],
  [⟨12,229,2145,9120,87209172674,5,5⟩,⟨230,263,9160,10480,132110779048,501,1⟩],
  [⟨12,220,2211,8760,88384284787,5,5⟩,⟨221,263,8800,10480,135707801992,501,1⟩],
  [⟨13,218,2277,8680,91746198605,5,5⟩,⟨219,263,8720,10480,139322062364,501,1⟩],
  [⟨13,211,2343,8400,93315800779,5,1⟩,⟨212,263,8440,10480,142953632162,501,1⟩],
  [⟨13,204,2409,8120,94713026160,5,1⟩,⟨205,263,8160,10480,146602570137,501,1⟩],
  [⟨14,203,2475,8080,98345084578,5,1⟩,⟨204,263,8120,10480,150268923325,501,1⟩],
  [⟨14,197,2541,7840,99911587533,5,1⟩,⟨198,263,7880,10480,169323260443,501,1⟩],
  [⟨14,191,2607,7600,101317991324,5,1⟩,⟨192,263,7640,10480,172921141317,501,1⟩],
  [⟨15,191,2673,7600,105350469397,5,1⟩,⟨192,263,7640,10480,176523924981,501,1⟩],
  [⟨15,186,2739,7400,107028729549,5,1⟩,⟨187,263,7440,10480,180131759447,501,1⟩],
  [⟨15,182,2805,7240,109077111530,5,1⟩,⟨183,263,7280,10480,183744780691,501,1⟩],
  [⟨16,183,2871,7280,113690278837,5,1⟩,⟨184,263,7320,10480,187363113780,501,1⟩],
  [⟨16,179,2937,7120,115645896906,5,1⟩,⟨180,263,7160,10480,190986873865,501,1⟩],
  [⟨16,175,3003,6960,117489030100,5,1⟩,⟨176,263,7000,10480,194616167074,501,1⟩],
  [⟨17,177,3069,7040,122846526256,5,1⟩,⟨178,263,7080,10480,198251091306,501,1⟩],
  [⟨17,174,3135,6920,125226839204,6,1⟩,⟨175,263,6960,10480,201891736942,501,1⟩],
  [⟨17,177,3201,7040,135498705071,6,1⟩,⟨178,263,7080,10480,207068452735,501,1⟩],
  [⟨18,180,3267,7160,142129266351,6,1⟩,⟨181,263,7200,10480,148782016117,5,28⟩],
  [⟨18,178,3333,7080,145371625126,6,1⟩,⟨179,263,7120,10480,154065138391,5,26⟩],
  [⟨18,177,3399,7040,149335345194,6,1⟩,⟨178,263,7080,10480,159443809088,5,24⟩],
  [⟨19,182,3465,7240,158013165870,6,1⟩,⟨183,263,7280,10480,164917855895,6,23⟩],
  [⟨19,181,3531,7200,162190789601,6,1⟩,⟨182,263,7240,10480,170487100364,6,22⟩],
  [⟨19,181,3597,7200,167229571961,6,1⟩,⟨182,263,7240,10480,176151358375,6,21⟩],
  [⟨20,263,8880,8880,377652589191,1006,5⟩],
  [⟨20,263,8880,8880,382952535057,1006,5⟩],
  [⟨20,263,8880,8880,388254733635,1006,5⟩],
  [⟨21,263,8880,8880,393559388243,1006,1⟩],
  [⟨21,263,8880,8880,398866691340,1006,1⟩],
  [⟨21,263,8880,8880,404176825227,1006,1⟩],
  [⟨22,263,8880,8880,409489962693,1006,1⟩],
  [⟨22,263,8880,8880,414806267610,1006,1⟩],
  [⟨22,263,8880,8880,420125895489,1006,1⟩],
  [⟨23,263,8880,8880,425448993984,1006,1⟩],
  [⟨23,263,8880,8880,430775703372,1006,1⟩],
  [⟨23,263,4389,10480,366028268094,507,1⟩],
  [⟨24,263,4455,10480,373492407959,507,1⟩],
  [⟨24,263,4521,10480,381031267443,507,1⟩],
  [⟨24,263,4587,10480,388645036395,507,1⟩],
  [⟨25,263,4653,10480,396333890038,507,1⟩],
  [⟨25,263,4719,10480,404097989390,507,1⟩],
  [⟨25,263,4785,10480,411937481668,507,1⟩],
  [⟨26,263,4851,10480,419852500680,508,1⟩],
  [⟨26,263,4917,10480,427843167215,508,1⟩],
  [⟨26,263,4983,10480,435909589414,508,1⟩],
  [⟨27,263,5049,10480,444051863131,508,1⟩],
  [⟨27,263,5115,10480,452270072291,508,1⟩],
  [⟨27,263,5181,10480,460564289231,508,1⟩],
  [⟨28,263,5247,10480,468934575032,509,1⟩],
  [⟨28,263,5313,10480,477380979844,509,1⟩],
  [⟨28,263,5379,10480,485903543199,509,1⟩],
  [⟨29,263,5445,10480,494502294314,509,1⟩],
  [⟨29,263,5511,10480,503177252388,510,1⟩],
  [⟨29,263,5577,10480,511928426886,510,1⟩],
  [⟨30,263,5643,10480,520755817815,510,1⟩],
  [⟨30,263,5709,10480,529659415992,511,1⟩],
  [⟨30,263,5775,10480,538639203306,511,1⟩],
  [⟨31,263,5841,10480,547695152965,511,1⟩],
  [⟨31,263,8880,8880,559969005861,1006,1⟩],
  [⟨31,263,8880,8880,565416654754,1006,1⟩],
  [⟨32,263,8880,8880,570869954872,1006,1⟩],
  [⟨32,263,8880,8880,576328946811,1006,1⟩],
  [⟨32,263,8880,8880,581793669479,1006,1⟩],
  [⟨33,263,8880,8880,587264160167,1006,1⟩],
  [⟨33,263,8880,8880,592740454624,1006,1⟩],
  [⟨33,263,8880,8880,598222587120,1006,1⟩],
  [⟨34,263,8880,8880,603710590511,1006,1⟩],
  [⟨34,263,8880,8880,609204496303,1006,1⟩],
  [⟨34,263,8880,8880,614704334702,1006,1⟩],
  [⟨35,263,8880,8880,620210134676,1001,1⟩],
  [⟨35,263,8880,8880,625721924003,1001,1⟩],
  [⟨35,263,8880,8880,631239729320,1001,1⟩],
  [⟨36,263,8880,8880,636763576171,1001,1⟩],
  [⟨36,263,8880,8880,642293489052,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨10,131,1683,5200,27622945241,4,1⟩],
  [⟨10,131,1749,5200,29008758738,4,1⟩],
  [⟨10,131,1815,5200,30428753563,4,1⟩],
  [⟨11,131,1881,5200,31883238622,4,1⟩],
  [⟨11,131,1947,5200,33372483781,4,1⟩],
  [⟨11,131,2013,5200,34896722433,4,1⟩],
  [⟨12,131,2079,5200,36456153911,4,1⟩],
  [⟨12,131,2145,5200,38050945780,4,1⟩],
  [⟨12,131,2211,5200,39681235974,4,1⟩],
  [⟨13,131,2277,5200,41347134808,4,1⟩],
  [⟨13,131,2343,5200,43048726849,4,1⟩],
  [⟨13,131,2409,5200,44786072667,4,1⟩],
  [⟨14,131,2475,5200,46559210459,4,1⟩],
  [⟨14,131,2541,5200,48368157558,4,1⟩],
  [⟨14,131,2607,5200,50212911833,4,1⟩],
  [⟨15,131,2673,5200,52093452984,4,1⟩],
  [⟨15,131,2739,5200,54009743740,5,1⟩],
  [⟨15,131,2805,5200,55961730968,5,1⟩],
  [⟨16,131,2871,5200,57949346690,5,1⟩],
  [⟨16,131,2937,5200,59972509029,5,1⟩],
  [⟨16,131,3003,5200,62031123075,5,1⟩],
  [⟨17,131,3069,5200,64125081687,5,1⟩],
  [⟨17,131,3135,5200,66254266225,5,1⟩],
  [⟨17,131,3201,5200,68418547233,5,1⟩],
  [⟨18,131,3267,5200,70617785055,5,1⟩],
  [⟨18,131,3333,5200,72851830416,5,1⟩]]
theorem valid : Trimmed clamp13 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp13
def clamp14 : Trial := ⟨1380,12,14,111,[1]⟩
namespace Passclamp14
def home : List (List Window) := [
  [⟨2,3,40,80,168157013,1,1⟩,⟨4,26,120,1000,533390469,4,1⟩,⟨27,263,1040,10480,1723436804,1,1⟩],
  [⟨2,69,99,2720,1449793556,4,1⟩,⟨70,263,2760,10480,4337846536,1,1⟩],
  [⟨2,180,165,7160,3040120148,4,1⟩,⟨181,263,7200,10480,5593489185,1,1⟩],
  [⟨2,249,231,9920,4433445468,4,5⟩,⟨250,263,9960,10480,6872500839,1,1⟩],
  [⟨3,233,297,9280,5121801485,4,5⟩,⟨234,263,9320,10480,8182414529,1,1⟩],
  [⟨3,221,363,8800,5826264591,4,5⟩,⟨222,263,8840,10480,9529890665,1,1⟩],
  [⟨3,212,429,8440,6557010383,4,5⟩,⟨213,263,8480,10480,10921015352,1,1⟩],
  [⟨4,205,495,8160,7316481814,4,5⟩,⟨206,263,8200,10480,12361398111,1,1⟩],
  [⟨4,200,561,7960,8121258402,4,5⟩,⟨201,263,8000,10480,13856208971,1,1⟩],
  [⟨4,197,627,7840,8990507894,4,5⟩,⟨198,263,7880,10480,15410197064,1,1⟩],
  [⟨5,194,693,7720,9883125555,4,5⟩,⟨195,263,7760,10480,17027705160,1,1⟩],
  [⟨5,192,759,7640,10834537506,4,6⟩,⟨193,263,7680,10480,18712685177,1,1⟩],
  [⟨5,191,825,7600,11857729178,4,6⟩,⟨192,263,7640,10480,20468716138,1,4⟩],
  [⟨6,190,891,7560,12921968718,4,6⟩,⟨191,263,7600,10480,22299024601,1,5⟩],
  [⟨6,248,957,9880,29512738313,4,5⟩,⟨249,263,9920,10480,24206507002,1,1⟩],
  [⟨6,248,1023,9880,31874519162,4,5⟩,⟨249,263,9920,10480,26193753194,1,1⟩],
  [⟨7,248,1089,9880,34327889852,4,5⟩,⟨249,263,9920,10480,28263070460,1,1⟩],
  [⟨7,248,1155,9880,36875347983,4,5⟩,⟨249,263,9920,10480,30416507376,1,1⟩],
  [⟨7,248,1221,9880,39519127120,4,6⟩,⟨249,263,9920,10480,32655877020,1,5⟩],
  [⟨8,249,1287,9920,39658647116,4,8⟩,⟨250,263,9960,10480,34982779155,1,5⟩],
  [⟨8,249,1353,9920,42368810428,4,8⟩,⟨250,263,9960,10480,37398621118,5,6⟩],
  [⟨8,249,1419,9920,45178427635,4,8⟩,⟨250,263,9960,10480,39904637269,5,6⟩],
  [⟨9,250,1485,9960,48233395520,4,9⟩,⟨251,263,10000,10480,42501906910,5,6⟩],
  [⟨9,251,1551,10000,51412772537,4,9⟩,⟨252,263,10040,10480,45191370663,5,7⟩],
  [⟨9,251,1617,10000,54551269437,5,10⟩,⟨252,263,10040,10480,47973845339,6,7⟩],
  [⟨10,252,1683,10040,57974367642,5,10⟩,⟨253,263,10080,10480,50850037357,6,7⟩],
  [⟨10,248,1749,9880,64334211692,5,7⟩,⟨249,263,9920,10480,53820554804,6,8⟩],
  [⟨10,248,1815,9880,72455888067,5,6⟩,⟨249,263,9920,10480,56885918227,6,8⟩],
  [⟨11,248,1881,9880,76331432195,5,6⟩,⟨249,263,9920,10480,60046570266,6,9⟩],
  [⟨11,248,1947,9880,80319784491,5,6⟩,⟨249,263,9920,10480,63302884222,7,9⟩],
  [⟨11,245,2013,9760,83600461541,5,6⟩,⟨246,263,9800,10480,66655171672,6,10⟩],
  [⟨12,242,2079,9640,86895008399,5,5⟩,⟨243,263,9680,10480,70103689228,6,11⟩],
  [⟨12,232,2145,9240,88043922333,5,5⟩,⟨233,263,9280,10480,73648644519,6,12⟩],
  [⟨12,224,2211,8920,89598831990,5,5⟩,⟨225,263,8960,10480,77290201487,6,14⟩],
  [⟨13,221,2277,8800,92688531643,5,5⟩,⟨222,263,8840,10480,81028485083,6,15⟩],
  [⟨13,214,2343,8520,94314661238,5,4⟩,⟨215,263,8560,10480,84863585408,5,16⟩],
  [⟨13,207,2409,8240,95770024656,5,1⟩,⟨208,263,8280,10480,88795561389,5,18⟩],
  [⟨14,206,2475,8200,99460534518,5,1⟩,⟨207,263,8240,10480,92824444023,5,17⟩],
  [⟨14,199,2541,7920,100664907243,5,1⟩,⟨200,263,7960,10480,96950239253,5,18⟩],
  [⟨14,194,2607,7720,102557258317,5,1⟩,⟨195,263,7760,10480,101172930511,5,18⟩],
  [⟨15,194,2673,7720,106652800455,5,1⟩,⟨195,263,7760,10480,105492480977,5,17⟩],
  [⟨15,189,2739,7520,108396734770,5,1⟩,⟨190,263,7560,10480,109908835575,5,17⟩],
  [⟨15,184,2805,7320,110001928982,5,1⟩,⟨185,263,7360,10480,114421922748,5,16⟩],
  [⟨16,185,2871,7360,114659964947,5,1⟩,⟨186,263,7400,10480,119031656034,5,16⟩],
  [⟨16,181,2937,7200,116662231922,5,1⟩,⟨182,263,7240,10480,123737935463,5,15⟩],
  [⟨16,178,3003,7080,119133938180,5,1⟩,⟨179,263,7120,10480,128540648805,5,15⟩],
  [⟨17,180,3069,7160,124563938439,5,1⟩,⟨181,263,7200,10480,133439672679,5,14⟩],
  [⟨17,177,3135,7040,127019146592,6,1⟩,⟨178,263,7080,10480,138434873538,5,14⟩],
  [⟨17,180,3201,7160,137407645839,6,1⟩,⟨181,263,7200,10480,143526108553,5,14⟩],
  [⟨18,183,3267,7280,144117318339,6,1⟩,⟨184,263,7320,10480,148713226400,5,13⟩],
  [⟨18,181,3333,7200,147441122126,6,1⟩,⟨182,263,7240,10480,153996067962,5,13⟩],
  [⟨18,179,3399,7120,150734111316,6,1⟩,⟨180,263,7160,10480,159374466961,5,13⟩],
  [⟨19,184,3465,7320,159467731307,6,1⟩,⟨185,263,7360,10480,164848250520,5,13⟩],
  [⟨19,184,3531,7320,164513834256,6,1⟩,⟨185,263,7360,10480,170417239671,6,13⟩],
  [⟨19,184,3597,7320,169640634993,6,1⟩,⟨185,263,7360,10480,176081249806,6,13⟩],
  [⟨20,263,8880,8880,377107430665,1006,5⟩],
  [⟨20,263,8880,8880,382400679510,1006,5⟩],
  [⟨20,263,8880,8880,387696200892,1006,5⟩],
  [⟨21,263,8880,8880,392994197737,1006,5⟩],
  [⟨21,263,8880,8880,398294862127,1006,1⟩],
  [⟨21,263,8880,8880,403598376005,1006,1⟩],
  [⟨22,263,8880,8880,408904911816,1006,1⟩],
  [⟨22,263,8880,8880,414214633105,1006,1⟩],
  [⟨22,263,8880,8880,419527695069,1006,1⟩],
  [⟨23,263,8880,8880,424844245063,1006,1⟩],
  [⟨23,263,4323,10480,358080332607,507,1⟩],
  [⟨23,263,4389,10480,365464607562,507,1⟩],
  [⟨24,263,4455,10480,372923469673,507,1⟩],
  [⟨24,263,4521,10480,380457122599,507,1⟩],
  [⟨24,263,4587,10480,388065754950,507,1⟩],
  [⟨25,263,4653,10480,395749540717,507,1⟩],
  [⟨25,263,4719,10480,403508639690,507,1⟩],
  [⟨25,263,4785,10480,411343197861,507,1⟩],
  [⟨26,263,4851,10480,419253347826,508,1⟩],
  [⟨26,263,4917,10480,427239209166,508,1⟩],
  [⟨26,263,4983,10480,435300888822,508,1⟩],
  [⟨27,263,5049,10480,443438481464,508,1⟩],
  [⟨27,263,5115,10480,451652069837,508,1⟩],
  [⟨27,263,5181,10480,459941725115,508,1⟩],
  [⟨28,263,5247,10480,468307507226,509,1⟩],
  [⟨28,263,5313,10480,476749465179,509,1⟩],
  [⟨28,263,5379,10480,485267637380,509,1⟩],
  [⟨29,263,5445,10480,493862051934,509,1⟩],
  [⟨29,263,5511,10480,502532726940,510,1⟩],
  [⟨29,263,5577,10480,511279670780,510,1⟩],
  [⟨30,263,5643,10480,520102882393,510,1⟩],
  [⟨30,263,5709,10480,529002351541,511,1⟩],
  [⟨30,263,5775,10480,537978059076,511,1⟩],
  [⟨31,263,5841,10480,547029977182,511,1⟩],
  [⟨31,263,5907,10480,556158069626,512,5⟩],
  [⟨31,263,8880,8880,564647002907,1006,1⟩],
  [⟨32,263,8880,8880,570094144176,1006,1⟩],
  [⟨32,263,8880,8880,575546989552,1006,1⟩],
  [⟨32,263,8880,8880,581005577828,1006,1⟩],
  [⟨33,263,8880,8880,586469946189,1006,1⟩],
  [⟨33,263,8880,8880,591940130273,1006,1⟩],
  [⟨33,263,8880,8880,597416164249,1006,1⟩],
  [⟨34,263,8880,8880,602898080871,1006,1⟩],
  [⟨34,263,8880,8880,608385911545,1006,1⟩],
  [⟨34,263,8880,8880,613879686381,1006,1⟩],
  [⟨35,263,8880,8880,619379434252,1006,1⟩],
  [⟨35,263,8880,8880,624885182845,1006,1⟩],
  [⟨35,263,8880,8880,630396958705,1006,1⟩],
  [⟨36,263,8880,8880,635914787290,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨2,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨3,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨4,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨5,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨6,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨7,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨8,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,0,0,1,0,0⟩],
  [⟨9,131,1617,5200,26226712153,4,1⟩],
  [⟨10,131,1683,5200,27577582971,4,1⟩],
  [⟨10,131,1749,5200,28962321691,4,1⟩],
  [⟨10,131,1815,5200,30381277633,4,1⟩],
  [⟨11,131,1881,5200,31834758365,4,1⟩],
  [⟨11,131,1947,5200,33323032414,4,1⟩],
  [⟨11,131,2013,5200,34846331835,4,1⟩],
  [⟨12,131,2079,5200,36404854640,4,1⟩],
  [⟨12,131,2145,5200,37998767091,4,1⟩],
  [⟨12,131,2211,5200,39628205847,4,1⟩],
  [⟨13,131,2277,5200,41293279976,4,1⟩],
  [⟨13,131,2343,5200,42994072836,4,1⟩],
  [⟨13,131,2409,5200,44730643819,4,1⟩],
  [⟨14,131,2475,5200,46503029986,4,1⟩],
  [⟨14,131,2541,5200,48311247573,4,1⟩],
  [⟨14,131,2607,5200,50155293392,4,1⟩],
  [⟨15,131,2673,5200,52035146129,4,1⟩],
  [⟨15,131,2739,5200,53950767538,5,1⟩],
  [⟨15,131,2805,5200,55902103550,5,1⟩],
  [⟨16,131,2871,5200,57889085294,5,1⟩],
  [⟨16,131,2937,5200,59911630037,5,1⟩],
  [⟨16,131,3003,5200,61969642052,5,1⟩],
  [⟨17,131,3069,5200,64063013417,5,1⟩],
  [⟨17,131,3135,5200,66191624748,5,1⟩],
  [⟨17,131,3201,5200,68355345878,5,1⟩],
  [⟨18,131,3267,5200,70554036476,5,1⟩],
  [⟨18,131,3333,5200,72787546619,5,1⟩]]
theorem valid : Trimmed clamp14 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp14
end Pine71.Tests
end
end

section
set_option autoImplicit false

section UnitEarlyStep9
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def clamp110 : Trial := ⟨1357,23,11,36,[3]⟩
namespace Passclamp110
def home : List (List Window) := [
  [⟨4,18,120,680,436890188,4,1⟩,⟨19,252,720,10040,1672713127,4,1⟩],
  [⟨2,71,99,2800,1458640993,4,1⟩,⟨72,252,2840,10040,4210001582,1,1⟩],
  [⟨2,197,165,7840,3158018504,4,1⟩,⟨198,252,7880,10040,5428032286,1,1⟩],
  [⟨2,232,231,9240,4237639871,4,5⟩,⟨233,252,9280,10040,6668150936,1,1⟩],
  [⟨3,217,297,8640,4891723610,4,5⟩,⟨218,252,8680,10040,7937513565,1,1⟩],
  [⟨3,206,363,8200,5563666225,1,5⟩,⟨207,252,8240,10040,9242440797,1,1⟩],
  [⟨3,198,429,7880,6264197446,1,5⟩,⟨199,252,7920,10040,10588708952,1,1⟩],
  [⟨4,192,495,7640,6996217008,1,5⟩,⟨193,252,7680,10040,11981645764,1,1⟩],
  [⟨4,188,561,7480,7777031240,1,5⟩,⟨189,252,7520,10040,13426166647,1,1⟩],
  [⟨4,246,627,9800,17354756938,1,5⟩,⟨247,252,9840,10040,14926792507,1,1⟩],
  [⟨5,242,693,9640,18978437907,1,5⟩,⟨243,252,9680,10040,16487663189,1,1⟩],
  [⟨5,238,759,9480,20628666500,1,5⟩,⟨239,252,9520,10040,18112551576,1,1⟩],
  [⟨5,246,825,9800,24766331627,4,5⟩,⟨247,252,9840,10040,19804879861,1,1⟩],
  [⟨6,244,891,9720,26794567078,4,5⟩,⟨245,252,9760,10040,21567738113,1,1⟩],
  [⟨6,243,957,9680,28954509908,4,6⟩,⟨244,252,9720,10040,23403904662,1,1⟩],
  [⟨6,242,1023,9640,31186157931,4,6⟩,⟨243,252,9680,10040,25315867689,1,1⟩],
  [⟨7,242,1089,9640,33582898116,4,6⟩,⟨243,252,9680,10040,27305847330,1,1⟩],
  [⟨7,242,1155,9640,36071180160,4,6⟩,⟨243,252,9680,10040,29375817753,1,1⟩],
  [⟨7,243,1221,9680,38763209054,4,7⟩,⟨244,252,9720,10040,31527528699,1,1⟩],
  [⟨8,245,1287,9760,41689984988,4,7⟩,⟨246,252,9800,10040,33762526162,1,1⟩],
  [⟨8,245,1353,9760,44495787735,4,7⟩,⟨246,252,9800,10040,36082171925,1,5⟩],
  [⟨8,246,1419,9800,47542642085,4,8⟩,⟨247,252,9840,10040,38487661814,1,6⟩],
  [⟨9,246,1485,9800,50561961269,4,8⟩,⟨247,252,9840,10040,40980042567,5,6⟩],
  [⟨9,247,1551,9840,53848405104,4,9⟩,⟨248,252,9880,10040,43560227306,6,6⟩],
  [⟨9,248,1617,9880,57263963529,4,9⟩,⟨249,252,9920,10040,46229009616,6,7⟩],
  [⟨10,248,1683,9880,60622478241,4,10⟩,⟨249,252,9920,10040,48987076295,7,7⟩],
  [⟨10,248,1749,9880,64088312197,4,10⟩,⟨249,252,9920,10040,51835018839,7,8⟩],
  [⟨10,248,1815,9880,72176120979,4,7⟩,⟨249,252,9920,10040,54773343741,7,8⟩],
  [⟨11,248,1881,9880,76047455043,4,7⟩,⟨249,252,9920,10040,57802481714,8,8⟩],
  [⟨11,248,1947,9880,80031811234,4,7⟩,⟨249,252,9920,10040,60922795908,8,9⟩],
  [⟨11,248,2013,9880,84129712958,4,7⟩,⟨249,252,9920,10040,64134589231,8,9⟩],
  [⟨12,248,2079,9880,88341606515,4,7⟩,⟨249,252,9920,10040,67438110859,9,10⟩],
  [⟨12,248,2145,9880,92667868703,5,7⟩,⟨249,252,9920,10040,70833562006,9,10⟩],
  [⟨12,248,2211,9880,97108813658,5,7⟩,⟨249,252,9920,10040,74321101053,9,11⟩],
  [⟨13,248,2277,9880,101664699002,5,7⟩,⟨249,252,9920,10040,77900848087,10,11⟩],
  [⟨13,248,2343,9880,106335731348,5,7⟩,⟨249,252,9920,10040,81572888927,10,12⟩],
  [⟨13,248,2409,9880,111122071254,5,7⟩,⟨249,252,9920,10040,85337278690,10,12⟩],
  [⟨14,248,2475,9880,116023837654,5,7⟩,⟨249,252,9920,10040,89194044952,11,12⟩],
  [⟨14,248,2541,9880,121041111827,5,7⟩,⟨249,252,9920,10040,93143190550,11,13⟩],
  [⟨14,243,2607,9680,123962303887,5,7⟩,⟨244,252,9720,10040,97184696066,9,14⟩],
  [⟨15,243,2673,9680,129103414069,5,7⟩,⟨244,252,9720,10040,101318522032,9,14⟩],
  [⟨15,238,2739,9480,131927926540,5,6⟩,⟨239,252,9520,10040,105544610884,8,15⟩],
  [⟨15,233,2805,9280,134639462866,5,6⟩,⟨234,252,9320,10040,109862888701,8,15⟩],
  [⟨16,235,2871,9360,140951631943,5,6⟩,⟨236,252,9400,10040,114273266752,8,15⟩],
  [⟨16,231,2937,9200,144134155736,5,6⟩,⟨232,252,9240,10040,118775642867,8,16⟩],
  [⟨16,228,3003,9080,147811072780,5,6⟩,⟨229,252,9120,10040,123369902663,7,16⟩],
  [⟨17,232,3069,9240,155674536191,5,6⟩,⟨233,252,9280,10040,128055920633,8,15⟩],
  [⟨17,230,3135,9160,160068234767,6,6⟩,⟨231,252,9200,10040,132833561123,8,15⟩],
  [⟨17,233,3201,9280,172621503315,6,6⟩,⟨234,252,9320,10040,137702679194,8,15⟩],
  [⟨18,238,3267,9480,182142443778,6,6⟩,⟨239,252,9520,10040,142663121406,9,14⟩],
  [⟨18,238,3333,9480,188422231741,6,6⟩,⟨239,252,9520,10040,147714726507,9,14⟩],
  [⟨18,238,3399,9480,194813380562,6,6⟩,⟨239,252,9520,10040,152857326058,9,14⟩],
  [⟨19,246,3465,9800,207566616559,6,7⟩,⟨247,252,9840,10040,158090744990,11,14⟩],
  [⟨19,249,3531,9920,190489190156,7,13⟩,⟨250,252,9960,10040,163414802103,12,13⟩],
  [⟨19,252,3597,10040,199050691966,7,15⟩],
  [⟨20,252,3663,10040,205540843403,7,15⟩],
  [⟨20,252,3729,10040,212137178530,8,15⟩],
  [⟨20,252,3795,10040,218839459595,8,15⟩],
  [⟨21,252,3861,10040,225647443791,8,14⟩],
  [⟨21,252,3927,10040,232560883566,8,14⟩],
  [⟨21,252,3993,10040,239579526910,8,14⟩],
  [⟨22,252,4059,10040,246703117606,9,14⟩],
  [⟨22,252,4125,10040,253931395470,9,14⟩],
  [⟨22,252,4191,10040,261264096554,9,14⟩],
  [⟨23,252,4257,10040,268700953342,9,13⟩],
  [⟨23,252,4323,10040,276241694916,10,13⟩],
  [⟨23,252,4389,10040,283886047121,10,13⟩],
  [⟨24,252,4455,10040,291633732700,11,13⟩],
  [⟨24,252,4521,10040,299484471426,11,13⟩],
  [⟨24,252,4587,10040,307437980223,12,13⟩],
  [⟨25,252,4653,10040,315493973264,12,13⟩],
  [⟨25,252,4719,10040,389345087388,506,1⟩],
  [⟨25,252,4785,10040,396860796409,506,1⟩],
  [⟨26,252,4851,10040,404447923139,506,1⟩],
  [⟨26,252,4917,10040,412106573055,506,1⟩],
  [⟨26,252,4983,10040,419836839416,507,1⟩],
  [⟨27,252,5049,10040,427638803610,507,1⟩],
  [⟨27,252,5115,10040,435512535486,507,1⟩],
  [⟨27,252,5181,10040,443458093679,507,1⟩],
  [⟨28,252,5247,10040,451475525924,507,1⟩],
  [⟨28,252,5313,10040,459564869366,507,1⟩],
  [⟨28,252,5379,10040,467726150850,507,1⟩],
  [⟨29,252,5445,10040,475959387214,507,1⟩],
  [⟨29,252,5511,10040,484264585568,507,1⟩],
  [⟨29,252,5577,10040,492641743562,508,1⟩],
  [⟨30,252,5643,10040,501090849649,508,1⟩],
  [⟨30,252,5709,10040,509611883342,508,1⟩],
  [⟨30,252,5775,10040,518204815455,508,1⟩],
  [⟨31,252,5841,10040,526869608345,508,1⟩],
  [⟨31,252,5907,10040,535606216140,508,1⟩],
  [⟨31,252,5973,10040,544414584965,508,1⟩],
  [⟨32,252,6039,10040,553294653155,509,1⟩],
  [⟨32,252,6105,10040,562246351462,509,1⟩],
  [⟨32,252,6171,10040,571269603263,509,1⟩],
  [⟨33,252,6237,10040,580364324747,509,1⟩],
  [⟨33,252,6303,10040,589530425111,510,1⟩],
  [⟨33,252,6369,10040,598767806736,510,1⟩],
  [⟨34,252,6435,10040,608076365366,510,1⟩],
  [⟨34,252,6501,10040,617455990277,510,1⟩],
  [⟨34,252,6567,10040,626906564442,511,1⟩],
  [⟨35,252,6633,10040,636427964688,511,1⟩],
  [⟨35,252,6699,10040,646020061849,511,1⟩],
  [⟨35,252,6765,10040,655682720915,512,1⟩],
  [⟨36,252,6831,10040,665415801173,512,1⟩],
  [⟨36,252,6897,10040,675219156345,513,1⟩],
  [⟨36,252,6963,10040,685092634722,513,1⟩],
  [⟨37,252,7029,10040,695036079288,514,6⟩]]
def far : List (List Window) := [
  [⟨1,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨10,126,1683,5000,26710147963,4,1⟩],
  [⟨10,126,1749,5000,28045032408,4,1⟩],
  [⟨10,126,1815,5000,29412478938,4,1⟩],
  [⟨11,126,1881,5000,30812777451,4,1⟩],
  [⟨11,126,1947,5000,32246180251,4,1⟩],
  [⟨11,126,2013,5000,33712904483,4,1⟩],
  [⟨12,126,2079,5000,35213134426,4,1⟩],
  [⟨12,126,2145,5000,36747023666,4,1⟩],
  [⟨12,126,2211,5000,38314697130,4,1⟩],
  [⟨13,126,2277,5000,39916252995,4,1⟩],
  [⟨13,126,2343,5000,41551764479,4,1⟩],
  [⟨13,126,2409,5000,43221281500,4,1⟩],
  [⟨14,126,2475,5000,44924832231,4,1⟩],
  [⟨14,126,2541,5000,46662424540,4,1⟩],
  [⟨14,126,2607,5000,48434047324,4,1⟩],
  [⟨15,126,2673,5000,50239671751,4,1⟩],
  [⟨15,126,2739,5000,52079252402,4,1⟩],
  [⟨15,126,2805,5000,53952728335,4,1⟩],
  [⟨16,126,2871,5000,55860024060,4,1⟩],
  [⟨16,126,2937,5000,57801050444,4,1⟩],
  [⟨16,126,3003,5000,59775705540,4,1⟩],
  [⟨17,126,3069,5000,61783875359,4,1⟩],
  [⟨17,126,3135,5000,63825434571,4,1⟩],
  [⟨17,126,3201,5000,65900247158,5,1⟩],
  [⟨18,126,3267,5000,68008167015,5,1⟩],
  [⟨18,126,3333,5000,70149038494,5,1⟩],
  [⟨18,126,3399,5000,72322696912,5,1⟩]]
theorem valid : Trimmed clamp110 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp110
def clamp120 : Trial := ⟨1205,23,12,61,[]⟩
namespace Passclamp120
def home : List (List Window) := [
  [⟨1,5,33,160,239474387,1,1⟩,⟨6,81,200,3200,889724024,4,1⟩,⟨82,252,3240,10040,2832012049,1,1⟩],
  [⟨2,93,99,3680,1576061918,4,1⟩,⟨94,252,3720,10040,3969159321,1,1⟩],
  [⟨2,227,165,9040,3206432845,4,4⟩,⟨228,252,9080,10040,5120630854,1,1⟩],
  [⟨2,224,231,8920,3932172453,4,5⟩,⟨225,252,8960,10040,6295674046,1,1⟩],
  [⟨3,210,297,8360,4548854408,1,5⟩,⟨211,252,8400,10040,7501700574,1,1⟩],
  [⟨3,199,363,7920,5173891938,1,5⟩,⟨200,252,7960,10040,8745273795,1,1⟩],
  [⟨3,192,429,7640,5844099098,1,5⟩,⟨193,252,7680,10040,10032377516,1,1⟩],
  [⟨4,186,495,7400,6531072567,1,5⟩,⟨187,252,7440,10040,11368503606,1,1⟩],
  [⟨4,182,561,7240,7266000470,1,5⟩,⟨183,252,7280,10040,12758686313,1,1⟩],
  [⟨4,179,627,7120,8041120034,1,5⟩,⟨180,252,7160,10040,14207521468,1,1⟩],
  [⟨5,176,693,7000,8835841420,4,5⟩,⟨177,252,7040,10040,15719183359,1,1⟩],
  [⟨5,175,759,6960,9720558425,4,6⟩,⟨176,252,7000,10040,17297443449,1,5⟩],
  [⟨5,238,825,9480,23182802446,4,5⟩,⟨239,252,9520,10040,18945691869,1,1⟩],
  [⟨6,236,891,9400,25103763048,4,5⟩,⟨237,252,9440,10040,20666961375,1,1⟩],
  [⟨6,235,957,9360,27154392826,4,6⟩,⟨236,252,9400,10040,22463952961,1,1⟩],
  [⟨6,235,1023,9360,29358234711,4,6⟩,⟨236,252,9400,10040,24339062300,1,1⟩],
  [⟨7,235,1089,9360,31650496271,4,6⟩,⟨236,252,9400,10040,26294406195,1,5⟩],
  [⟨7,236,1155,9400,34132912933,4,7⟩,⟨237,252,9440,10040,28331848408,1,6⟩],
  [⟨7,237,1221,9440,36726506987,4,7⟩,⟨238,252,9480,10040,30453024381,1,6⟩],
  [⟨8,238,1287,9480,39434579659,4,8⟩,⟨239,252,9520,10040,32659364502,5,6⟩],
  [⟨8,238,1353,9480,42131633928,4,8⟩,⟨239,252,9520,10040,34952115723,5,7⟩],
  [⟨8,239,1419,9520,45067065399,4,8⟩,⟨240,252,9560,10040,37332361405,6,8⟩],
  [⟨9,240,1485,9560,48125255077,4,9⟩,⟨241,252,9600,10040,39801039394,6,8⟩],
  [⟨9,240,1551,9560,51146404175,4,9⟩,⟨241,252,9600,10040,42358958342,6,9⟩],
  [⟨9,241,1617,9600,54445523530,4,10⟩,⟨242,252,9640,10040,45006812367,7,10⟩],
  [⟨10,241,1683,9600,57686775843,4,10⟩,⟨242,252,9640,10040,47745194148,7,11⟩],
  [⟨10,242,1749,9640,61234180181,4,11⟩,⟨243,252,9680,10040,50574606576,8,12⟩],
  [⟨10,248,1815,9880,70299238709,4,9⟩,⟨249,252,9920,10040,53495473085,10,12⟩],
  [⟨11,248,1881,9880,74143395735,4,9⟩,⟨249,252,9920,10040,56508146796,11,13⟩],
  [⟨11,248,1947,9880,78101992681,5,9⟩,⟨249,252,9920,10040,59612918587,11,14⟩],
  [⟨11,248,2013,9880,82175459985,5,9⟩,⟨249,252,9920,10040,62810024200,12,16⟩],
  [⟨12,248,2079,9880,86364156609,5,9⟩,⟨249,252,9920,10040,120506746264,501,1⟩],
  [⟨12,248,2145,9880,90668377479,5,9⟩,⟨249,252,9920,10040,123880255295,501,1⟩],
  [⟨12,248,2211,9880,95088360131,5,9⟩,⟨249,252,9920,10040,127270516510,501,1⟩],
  [⟨13,248,2277,9880,99624290626,5,9⟩,⟨249,252,9920,10040,130677603670,501,1⟩],
  [⟨13,245,2343,9760,103193997366,5,8⟩,⟨246,252,9800,10040,134101576725,501,1⟩],
  [⟨13,238,2409,9480,105242416945,5,7⟩,⟨239,252,9520,10040,137542483450,501,1⟩],
  [⟨14,238,2475,9480,109928017701,5,7⟩,⟨239,252,9520,10040,141000360868,501,1⟩],
  [⟨14,232,2541,9240,112200320518,5,6⟩,⟨233,252,9280,10040,156374447093,501,1⟩],
  [⟨14,227,2607,9040,114773157993,5,6⟩,⟨228,252,9080,10040,159711012225,501,1⟩],
  [⟨15,227,2673,9040,119555055147,5,6⟩,⟨228,252,9080,10040,163052594070,501,1⟩],
  [⟨15,223,2739,8880,122500422396,5,6⟩,⟨224,252,8920,10040,166399326653,501,1⟩],
  [⟨15,219,2805,8720,125369897597,5,5⟩,⟨220,252,8760,10040,169751332970,501,1⟩],
  [⟨16,222,2871,8840,131874653428,5,6⟩,⟨223,252,8880,10040,173108726017,501,1⟩],
  [⟨16,219,2937,8720,135293310235,5,5⟩,⟨220,252,8760,10040,176471609703,501,1⟩],
  [⟨16,217,3003,8640,139247532445,6,5⟩,⟨218,252,8680,10040,179840079669,501,1⟩],
  [⟨17,221,3069,8800,146824328113,6,6⟩,⟨222,252,8840,10040,183214224016,501,1⟩],
  [⟨17,220,3135,8760,151557806624,6,6⟩,⟨221,252,8800,10040,131344454752,7,26⟩],
  [⟨17,224,3201,8920,164206967380,6,6⟩,⟨225,252,8960,10040,136207072089,8,23⟩],
  [⟨18,231,3267,9200,174864433197,6,6⟩,⟨232,252,9240,10040,141161231158,9,20⟩],
  [⟨18,231,3333,9200,180939909875,6,6⟩,⟨232,252,9240,10040,146206756751,9,19⟩],
  [⟨18,233,3399,9280,188628094393,6,6⟩,⟨234,252,9320,10040,151343467485,9,18⟩],
  [⟨19,244,3465,9720,203567047062,6,7⟩,⟨245,252,9760,10040,156571176270,12,17⟩],
  [⟨19,248,3531,9880,213584773221,7,7⟩,⟨249,252,9920,10040,161889690745,13,16⟩],
  [⟨19,248,3597,9880,220595270462,7,7⟩,⟨249,252,9920,10040,167298813651,13,16⟩],
  [⟨20,252,8880,8880,356927129162,1006,5⟩],
  [⟨20,252,8880,8880,361999478630,1006,5⟩],
  [⟨20,252,3795,10040,280251269023,505,1⟩],
  [⟨21,252,3861,10040,223819217694,9,16⟩],
  [⟨21,252,3927,10040,230727078323,9,16⟩],
  [⟨21,252,3993,10040,237740270133,9,15⟩],
  [⟨22,252,4059,10040,244858529425,10,15⟩],
  [⟨22,252,4125,10040,312977415632,506,1⟩],
  [⟨22,252,4191,10040,319735567390,506,1⟩],
  [⟨23,252,4257,10040,326565247438,506,1⟩],
  [⟨23,252,4323,10040,333466659969,506,1⟩],
  [⟨23,252,4389,10040,340439993410,506,1⟩],
  [⟨24,252,4455,10040,347485420894,506,1⟩],
  [⟨24,252,4521,10040,354603100718,506,1⟩],
  [⟨24,252,4587,10040,361793176787,506,1⟩],
  [⟨25,252,4653,10040,369055779046,506,1⟩],
  [⟨25,252,4719,10040,376391023905,507,1⟩],
  [⟨25,252,4785,10040,383799014644,507,1⟩],
  [⟨26,252,4851,10040,391279841812,507,1⟩],
  [⟨26,252,4917,10040,398833583611,507,1⟩],
  [⟨26,252,4983,10040,406460306268,507,1⟩],
  [⟨27,252,5049,10040,414160064399,507,1⟩],
  [⟨27,252,5115,10040,421932901357,507,1⟩],
  [⟨27,252,5181,10040,429778849572,507,1⟩],
  [⟨28,252,5247,10040,437697930882,508,1⟩],
  [⟨28,252,5313,10040,445690156844,508,1⟩],
  [⟨28,252,5379,10040,453755529047,508,1⟩],
  [⟨29,252,5445,10040,461894039407,508,1⟩],
  [⟨29,252,5511,10040,470105670454,508,1⟩],
  [⟨29,252,5577,10040,478390395608,508,1⟩],
  [⟨30,252,5643,10040,486748179448,509,1⟩],
  [⟨30,252,5709,10040,495178977973,509,1⟩],
  [⟨30,252,5775,10040,503682738845,509,1⟩],
  [⟨31,252,5841,10040,512259401638,509,5⟩],
  [⟨31,252,5907,10040,520908898063,509,5⟩],
  [⟨31,252,5973,10040,529631152199,510,5⟩],
  [⟨32,252,6039,10040,538426080704,510,5⟩],
  [⟨32,252,6105,10040,547293593026,510,5⟩],
  [⟨32,252,6171,10040,556233591604,511,5⟩],
  [⟨33,252,6237,10040,565245972060,511,5⟩],
  [⟨33,252,6303,10040,574330623390,511,6⟩],
  [⟨33,252,6369,10040,583487428140,512,6⟩],
  [⟨34,252,6435,10040,592716262579,512,6⟩],
  [⟨34,252,6501,10040,602016996870,513,6⟩],
  [⟨34,252,6567,10040,611389495228,513,6⟩],
  [⟨35,252,6633,10040,620833616075,514,6⟩],
  [⟨35,252,6699,10040,630349212190,515,6⟩],
  [⟨35,252,6765,10040,639936130852,516,6⟩],
  [⟨36,252,6831,10040,649594213979,517,6⟩],
  [⟨36,252,6897,10040,659323298261,518,6⟩],
  [⟨36,252,8880,8880,616575503658,1006,1⟩]]
def far : List (List Window) := [
  [⟨1,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨2,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨3,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨4,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨5,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨6,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨7,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨8,126,0,0,1,0,0⟩],
  [⟨9,126,0,0,1,0,0⟩],
  [⟨9,126,1551,5000,23187421452,4,1⟩],
  [⟨9,126,1617,5000,24433118539,4,1⟩],
  [⟨10,126,1683,5000,25711526690,4,1⟩],
  [⟨10,126,1749,5000,27022988651,4,1⟩],
  [⟨10,126,1815,5000,28367803853,4,1⟩],
  [⟨11,126,1881,5000,29746231370,4,1⟩],
  [⟨11,126,1947,5000,31158492725,4,1⟩],
  [⟨11,126,2013,5000,32604774527,4,1⟩],
  [⟨12,126,2079,5000,34085230941,4,1⟩],
  [⟨12,126,2145,5000,35599986003,4,1⟩],
  [⟨12,126,2211,5000,37149135768,4,1⟩],
  [⟨13,126,2277,5000,38732750314,4,1⟩],
  [⟨13,126,2343,5000,40350875594,4,1⟩],
  [⟨13,126,2409,5000,42003535154,4,1⟩],
  [⟨14,126,2475,5000,43690731719,4,1⟩],
  [⟨14,126,2541,5000,45412448652,4,1⟩],
  [⟨14,126,2607,5000,47168651304,4,1⟩],
  [⟨15,126,2673,5000,48959288251,4,1⟩],
  [⟨15,126,2739,5000,50784292434,4,1⟩],
  [⟨15,126,2805,5000,52643582203,4,1⟩],
  [⟨16,126,2871,5000,54537062278,4,1⟩],
  [⟨16,126,2937,5000,56464624629,4,1⟩],
  [⟨16,126,3003,5000,58426149282,5,1⟩],
  [⟨17,126,3069,5000,60421505060,5,1⟩],
  [⟨17,126,3135,5000,62450550254,5,1⟩],
  [⟨17,126,3201,5000,64513133249,5,1⟩],
  [⟨18,126,3267,5000,66609093086,5,1⟩],
  [⟨18,126,3333,5000,68738259983,5,1⟩],
  [⟨18,126,3399,5000,70900455808,5,1⟩]]
theorem valid : Trimmed clamp120 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp120
end Pine71.Tests
end
end UnitEarlyStep9

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


theorem small_range {u : ℕ} (h : 3≤u) (hi : u≤59) :
    (u ≤ 22 → 275 ≤ top7110 u) ∧ (u ≤ 59 → 137 ≤ top7110 u) ∧
      (u≤18 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((i+3 ≤ 22 → 275 ≤ top7110 (i+3)) ∧
      (i+3 ≤ 59 → 137 ≤ top7110 (i+3)) ∧
      (i+3≤18 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 57 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 57 by omega))

theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 264940000000000000)
    (fit : Fits fam 132102) (g : Concrete k fam jets)
    (mode : (F.totalDegree ≤ 137 ∧ Raw.index F ≤ 61) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g))) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ screenPrice H.totalDegree (Raw.index H) := by
    by_contra! hn
    have hl : openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      have hle : openingPrice H.totalDegree (Raw.index H) ≤ screenPrice H.totalDegree (Raw.index H) :=
        Nat.mul_le_mul_right _ (by unfold charge15 enlarged;omega)
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H ⟨0,0,0,0,[]⟩ := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact lt_of_le_of_lt (by simp [Trial.price]) hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (204*178315) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    have bill : bill15 (Raw.index H) ≤ (sites fam jets 1 H).card := by
      rw [sites_one]
      exact (bill15_le (index_le_degree H) hi).trans hn.le
    obtain ⟨hf,ha⟩ := Aperture.focus g hg.incidence hd.prior hq hg.positive hx hi hu (by decide) bill
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have hu₀ := index_le_degree H
    by_cases hover : 81 ≤ Raw.index H
    · have htest := fastScan.sound fastReady hover hi hu₀ hx low
      have hm := mode.resolve_left fun hsmall => by
        have := (index_factor h.ne hH.divides).trans hsmall.2
        omega
      have hh := hf.price_fast (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest hi hm.1
        (hm.2.imp_left (fun hsmall => ⟨(degree_factor h.ne hH.divides).trans hsmall.1,
          (index_factor h.ne hH.divides).trans hsmall.2⟩))
      rw [sites_one] at hh
      exact hn.not_ge hh
    by_cases hmid : 23 ≤ Raw.index H ∧ midStart (Raw.index H) ≤ H.totalDegree
    · have hm := mode.symm.imp (fun h => h.1) (fun hsmall =>
        And.intro ((degree_factor h.ne hH.divides).trans hsmall.1)
          ((index_factor h.ne hH.divides).trans hsmall.2))
      have htest := midScan.sound midReady hmid.1 (by omega) hmid.2 hx low
      have hh := hf.price_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest (by omega) hm
      rw [sites_one] at hh
      exact hn.not_ge hh
    have hu₁ : Raw.index H ≤ 59 := by
      unfold midStart at hmid
      split at hmid <;> omega
    obtain ⟨hw,_,hw'⟩ := small_range low hu₁
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      have hh : H.totalDegree ≤ top7110 (Raw.index H) := by
        unfold midStart at hmid
        rw [ite_eq_left hu₁] at hmid
        omega
      refine ⟨?_,hh⟩
      by_contra! hbad
      exact (no H hH (Or.inr ⟨low,by omega,hu₀,he,hbad⟩)).not_gt hl
    obtain ⟨n₀,hpos,hle,Hstart⟩ := screenScan.sound screened low low hi clear.1 clear.2
    have hh := hf.price_start (tiny_supply ρ fam (fun {_} hz => fit _ hz))
      (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hpos Hstart low
    rw [sites_one] at hh
    exact hn.not_ge (hh.le.trans hle)
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  unfold screenPrice enlarged charge15 at ht
  have := h.low
  have := h.thin
  omega

end Pine71.Contact
end
end
