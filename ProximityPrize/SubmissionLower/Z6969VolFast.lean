import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000

/-! Kernel-fast evaluators for `volume` and the far-source phase sums (copied from the
`Research6969.PhysicalWindow.Fast` tower, which cannot be imported here without a cycle). -/

namespace ZVol
open Research6966.HelperWindowPrefix (volume)
open Research6966.HelperWindowGrouping (sumCount)

def mn (x y : ℕ) : ℕ := cond (Nat.ble x y) x y

theorem mn_eq (x y : ℕ) : mn x y = min x y := by
  unfold mn
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, Nat.min_def, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.min_def, h]

def volF (stop B J w : ℕ) : ℕ :=
  cond (Nat.beq stop 0) 0
    (let last := mn B (Nat.div (Nat.sub stop 1) w)
     let n := mn last J
     let len := Nat.sub (mn (Nat.add last 1) J) (Nat.sub (Nat.mul w (Nat.add last 1)) stop)
     let mom := Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)
     let r := Nat.sub last n
     Nat.add (Nat.add
      (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 stop) (Nat.add n 1)) (Nat.add n 2)) mom)
         (Nat.mul (Nat.mul 2 w) mom)) 6)
      (Nat.div (Nat.sub (Nat.mul r (Nat.add (Nat.mul (Nat.mul 2 stop) (Nat.add J 1)) (Nat.mul J (Nat.add J 1))))
         (Nat.mul (Nat.mul (Nat.mul w (Nat.add J 1)) (Nat.add (Nat.add last n) 1)) r)) 2))
      (cond (Nat.ble (Nat.add last 1) B) (Nat.div (Nat.mul len (Nat.add len 1)) 2) 0))

theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem volF_eq (stop B J w : ℕ) : volF stop B J w = volume stop B J w := by
  unfold volF Research6966.HelperWindowPrefix.volume
  simp only [mn_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h0 : stop = 0
  · simp [h0]
  · have : Nat.beq stop 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h0
    simp only [this, h0, Bool.cond_false, ite_false]
    by_cases hl : min B ((stop-1)/w) < B
    · have : Nat.ble (min B ((stop-1)/w) + 1) B = true := by simpa using hl
      simp only [this, hl, Bool.cond_true, ite_true]
      rfl
    · have : Nat.ble (min B ((stop-1)/w) + 1) B = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using hl
      simp only [this, hl, Bool.cond_false, ite_false]
      rfl

def mnA (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)

theorem mnA_eq (x y : ℕ) : mnA x y = mn x y := by
  rw [mn_eq]; unfold mnA; simp only [Nat.sub_eq]; omega

def volA (stop B J w : ℕ) : ℕ :=
  let last := mnA B (Nat.div (Nat.sub stop 1) w)
  let n := mnA last J
  let l1 := Nat.add last 1
  let len := Nat.sub (mnA l1 J) (Nat.sub (Nat.mul w l1) stop)
  let mom := Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)
  let r := Nat.sub last n
  let J1 := Nat.add J 1
  Nat.mul (Nat.sub 1 (Nat.sub 1 stop)) (Nat.add (Nat.add
      (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 stop) (Nat.add n 1)) (Nat.add n 2)) mom)
         (Nat.mul (Nat.mul 2 w) mom)) 6)
      (Nat.div (Nat.sub (Nat.mul r (Nat.add (Nat.mul (Nat.mul 2 stop) J1) (Nat.mul J J1)))
         (Nat.mul (Nat.mul (Nat.mul w J1) (Nat.add (Nat.add last n) 1)) r)) 2))
      (Nat.mul (Nat.sub 1 (Nat.sub l1 B)) (Nat.div (Nat.mul len (Nat.add len 1)) 2)))

theorem volA_eq (stop B J w : ℕ) : volA stop B J w = volF stop B J w := by
  unfold volA volF
  simp only [mnA_eq]
  by_cases h0 : stop = 0
  · subst h0; simp
  · have hb : Nat.beq stop 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h0
    have h1 : Nat.sub 1 (Nat.sub 1 stop) = 1 := by simp only [Nat.sub_eq]; omega
    simp only [hb, h1, Bool.cond_false, Nat.mul_eq, Nat.one_mul]
    generalize mn B (Nat.div (Nat.sub stop 1) w) = L
    by_cases hl : L + 1 ≤ B
    · have h2 : Nat.sub 1 (Nat.sub (Nat.add L 1) B) = 1 := by
        simp only [Nat.sub_eq, Nat.add_eq]; omega
      have h3 : Nat.ble (Nat.add L 1) B = true := by simpa [Nat.ble_eq] using hl
      simp only [h2, h3, Nat.one_mul, Bool.cond_true]
    · have h2 : Nat.sub 1 (Nat.sub (Nat.add L 1) B) = 0 := by
        simp only [Nat.sub_eq, Nat.add_eq]; omega
      have h3 : Nat.ble (Nat.add L 1) B = false := by
        simpa [Bool.eq_false_iff, Nat.ble_eq] using hl
      simp only [h2, h3, Nat.zero_mul, Bool.cond_false]

theorem cond_ble' {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h]

def lp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n

theorem lp_eq_sumCount (g f : ℕ → ℕ) (h : ∀ k, g k = f k) (n : ℕ) : lp g n = sumCount f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add _ _ = sumCount f n + f n
    rw [← h n]; exact congrArg (· + g n) ih

def triF (n : ℕ) : ℕ := Nat.div (Nat.mul (Nat.add n 1) (Nat.add n 2)) 2

/-! far-source phase sums -/
def slotsF (U spent : ℕ) : ℕ := cond (Nat.ble spent U) (triF (Nat.sub U spent)) 0

theorem slotsF_eq (U spent : ℕ) : slotsF U spent = K1_14.slots U spent := by
  unfold slotsF K1_14.slots K1_14.triangle triF
  by_cases h : spent ≤ U
  · simp [Nat.ble_eq_true_of_le h, h, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  · have : Nat.ble spent U = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h]

def layerF (m B J U A h r d c v δ i : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.add i δ) d) J)
    (cond (Nat.ble (Nat.add (Nat.mul (Nat.add i δ) c) (Nat.mul (Nat.add i δ) d)) B)
      (Nat.mul (slotsF U (Nat.mul (Nat.add i δ) v))
        (volA (Nat.sub (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 h) (Nat.add r i)))
            (Nat.mul (Nat.sub (Nat.sub 131071 h) 1) (Nat.mul (Nat.add i δ) d)))
          (Nat.sub (Nat.sub B (Nat.mul (Nat.add i δ) c)) (Nat.mul (Nat.add i δ) d))
          (Nat.sub J (Nat.mul (Nat.add i δ) d)) (Nat.sub 131071 h))) 0) 0

theorem layerF_eq (s : K1_14.Shape) (A h r d c v δ i : ℕ) :
    layerF s.m s.B s.J s.U A h r d c v δ i = Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ i := by
  unfold layerF Research6966.FarSourceArithmetic.fastLayer
  simp only [cond_ble', Nat.add_eq, Nat.sub_eq, Nat.mul_eq, slotsF_eq, volA_eq, volF_eq]
  by_cases h1 : (i+δ)*d ≤ s.J <;> by_cases h2 : (i+δ)*c + (i+δ)*d ≤ s.B <;> simp [h1, h2, and_comm]

def phaseF (m B J U A h r d c v δ : ℕ) : ℕ :=
  lp (layerF m B J U A h r d c v δ) (Nat.add (Nat.div J d) 1)

theorem phaseF_eq (s : K1_14.Shape) (A h r d c v δ : ℕ) :
    phaseF s.m s.B s.J s.U A h r d c v δ = Research6966.FarSourceArithmetic.fastPhase s A h r d c v δ := by
  unfold phaseF Research6966.FarSourceArithmetic.fastPhase
  exact lp_eq_sumCount _ _ (fun i => layerF_eq s A h r d c v δ i) _

def debitF (h U rows pole : ℕ) : ℕ :=
  Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul (Nat.mul 2 h) (Nat.add U 1)) pole)

theorem debitF_eq (h : ℕ) (t : P1_7.Bank) : P1_7.debit h t = debitF h t.shape.U t.nodeRows t.poleMoment := by
  unfold P1_7.debit debitF triF K1_14.triangle
  simp only [Nat.add_eq, Nat.mul_eq, nat_div_eq]

theorem value_ofFast (q : Research6966.FarSourceArithmetic.Request) (A h n : ℕ)
    (hh : Nat.beq (Nat.sub (phaseF q.bank.shape.m q.bank.shape.B q.bank.shape.J q.bank.shape.U A h q.reserve q.slope q.excess q.seed 0)
        (phaseF q.bank.shape.m q.bank.shape.B q.bank.shape.J q.bank.shape.U A h q.reserve q.slope q.excess q.seed 1))
        (Nat.add n (debitF h q.bank.shape.U q.bank.nodeRows q.bank.poleMoment)) = true) :
    (((Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
      Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) : ℤ) -
        (P1_7.debit h q.bank : ℤ)) = (n : ℤ) := by
  rw [debitF_eq, ← phaseF_eq, ← phaseF_eq]
  have := Nat.eq_of_beq_eq_true hh
  simp only [Nat.sub_eq, Nat.add_eq] at this
  omega

end ZVol
