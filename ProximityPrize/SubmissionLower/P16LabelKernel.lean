import ProximityPrize.SubmissionLower.P17SilverGateGroup
import ProximityPrize.SubmissionLower.P16QuinticRelation

set_option linter.all false
set_option Elab.async false

section UnitTaxRapid
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests.Eval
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

def seriesFast (n : ℕ) (f : ℕ → PairN) : PairN :=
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

theorem amt_seriesFast (n : ℕ) (f : ℕ → PairN) :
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

def tailFast (a w b u n : ℕ) : PairN :=
  lnU a fun a => lnU w fun w => lnU b fun b => lnU u fun u =>
  lnU (fMin n (fMin (Nat.div a b) (Nat.div w u))) fun m =>
  runningFast (Nat.sub a b) (Nat.sub w u) b u m

theorem amt_tailFast (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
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


def volumeFast (a w b u n : ℕ) :=
  lpU (tailFast (a+b) (w+u) b u n) fun l r => Nat.div (Nat.sub l r) 864

theorem volumeFast_eq {b u : ℕ} (a w n : ℕ) (hb : 0<b) (hu : 0<u) :
    volumeFast a w b u n = (amt (tailI (a+b) (w+u) b u n)).toNat/864 := by
  rw [volumeFast,lpU_eq,←amt_tailFast hb hu,amt,fDiv_eq,fSub_eq]
  omega
end Pine71.Tests.Eval
end
end UnitTaxRapid
