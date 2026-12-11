import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Z6969Pack0558

set_option Elab.async true
-- merged module: Z6969Pack0642
section
set_option Elab.async true

-- merged module Z6969FastTri
section Merged_Z6969FastTri
set_option Elab.async true
set_option maxRecDepth 30000


namespace Research6969.PhysicalWindow.Fast
open Research6966.HelperWindowIntervals (bound cutoff slotLimit)
open Research6966.HelperWindowPrefix (volume)
open Research6966.HelperAvoidance (triSlots)
open Research6966.HelperWindowGrouping (sumCount)

/-! Kernel-friendly evaluator.  Every operation is written with the explicit
`Nat.*` constants so the kernel's GMP acceleration fires without unfolding
`HAdd`/`HMul`/`min`/`ite` instance chains. -/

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


def triF (n : ℕ) : ℕ := Nat.div (Nat.mul (Nat.add n 1) (Nat.add n 2)) 2

/-- layer term with an abstract slot function `sl` (evaluated at `k+1`). -/
def termG (sl : ℕ → ℕ) (B J reserve lo hi a b wt c w k : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.add k 1) a) B && Nat.ble (Nat.mul (Nat.add k 1) b) J)
    (let stop := Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt)
     let B2 := Nat.sub B (Nat.mul (Nat.add k 1) a)
     let J2 := Nat.sub J (Nat.mul (Nat.add k 1) b)
     Nat.mul (Nat.sub (volF stop B2 J2 w) (volF (Nat.sub stop (Nat.mul 2 hi)) B2 J2 w))
       (sl (Nat.add k 1))) 0

def boundG (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit

def limF (J U seed : ℕ) : ℕ := cond (Nat.beq seed 0) J (mn J (Nat.div U seed))

def slotT (U seed j : ℕ) : ℕ := cond (Nat.ble (Nat.mul j seed) U) (triF (Nat.sub U (Nat.mul j seed))) 0

def slotR (CAP v seed j : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul j seed) v)
    (Nat.mul (Nat.add (Nat.sub CAP v) 1) (Nat.add (Nat.sub v (Nat.mul j seed)) 1)) 0

theorem rec_eq (g f : ℕ → ℕ) (h : ∀ k, g k = f k) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (g k)) n = sumCount f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add _ _ = sumCount f n + f n
    rw [← h n]; exact congrArg (· + g n) ih

theorem limF_eq (s : K1_14.Shape) (u : ℕ) (U : ℕ) :
    limF s.J U u = slotLimit s U u := by
  unfold limF slotLimit
  by_cases h : u = 0
  · simp [h]
  · have : Nat.beq u 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h
    simp [this, h, mn_eq, nat_div_eq]

theorem boundG_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    boundG sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s agreement reserve lo hi a b wt limit slots := by
  unfold boundG Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq, agreement]

theorem slotT_eq (U seed j : ℕ) : slotT U seed j = triSlots U seed j := by
  unfold slotT triSlots K1_14.triangle triF
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h : j*seed ≤ U <;> simp [h, Nat.ble_eq]

theorem slotR_eq (CAP v seed j : ℕ) :
    slotR CAP v seed j = Research6966.HelperAvoidance.rectSlots (Research6966.HelperWindowIntervals.box CAP v)
      (Research6966.HelperWindowIntervals.axis seed) j := by
  unfold slotR Research6966.HelperAvoidance.rectSlots KoalaRect.area
    Research6966.HelperWindowIntervals.box Research6966.HelperWindowIntervals.axis
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h : j*seed ≤ v
  · have : ∀ z : Fin 2, j * (![0, seed] : Fin 2 → ℕ) z ≤ (![CAP - v, v] : Fin 2 → ℕ) z := by
      intro z; fin_cases z <;> simp [h]
    simp [h, this, Nat.ble_eq]
  · have : ¬ ∀ z : Fin 2, j * (![0, seed] : Fin 2 → ℕ) z ≤ (![CAP - v, v] : Fin 2 → ℕ) z := by
      intro hz; exact h (by simpa using hz 1)
    simp [h, this, Nat.ble_eq]

def TF (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (boundG (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed)))
    (Nat.mul (triF U)
      (volF (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

/-- Rectangle certificate; `v` is the width. -/
def RF (m B J U v rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1)) rows)
        (Nat.mul (Nat.mul hi (Nat.add (Nat.add (Nat.sub U v) v) 2)) pole))
      (boundG (slotR U v seed) m B J reserve lo hi jet slope weight (limF J v seed)))
    (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1))
      (volF (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

/-! CUT3: branch-free evaluator.  `mn x y = x - (x - y)` and `ble`-flags written as `1 - (a - b)`
avoid `cond` unfolding in the kernel; the slot test and the activity flags are removed by capping the loop
at `capL`. -/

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

def lp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) n

theorem lp_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, k < n → g k = f k) : lp g n = lp f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (lp g n) (g n) = Nat.add (lp f n) (f n)
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem lp_trunc (f : ℕ → ℕ) (n : ℕ) : ∀ N, n ≤ N → (∀ k, n ≤ k → k < N → f k = 0) → lp f N = lp f n := by
  intro N
  induction N with
  | zero => intro h _; have : n = 0 := by omega
            subst this; rfl
  | succ N ih =>
    intro h hz
    by_cases hn : n = N + 1
    · subst hn; rfl
    · show Nat.add (lp f N) (f N) = lp f n
      rw [hz N (by omega) (by omega), ih (by omega) (fun k a b => hz k a (by omega))]; rfl

def termB (U seed B J lo hi a b wt c w k : ℕ) : ℕ :=
  let k1 := Nat.add k 1
  let stop := Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul k1 wt)
  let B2 := Nat.sub B (Nat.mul k1 a)
  let J2 := Nat.sub J (Nat.mul k1 b)
  Nat.mul (Nat.sub (volA stop B2 J2 w) (volA (Nat.sub stop (Nat.mul 2 hi)) B2 J2 w))
    (triF (Nat.sub U (Nat.mul k1 seed)))

def capL (limit B J a b : ℕ) : ℕ :=
  mn (mn limit (cond (Nat.beq a 0) limit (Nat.div B a))) (cond (Nat.beq b 0) limit (Nat.div J b))

def TFB (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope)))
    (Nat.mul (triF U)
      (volA (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

theorem capL_le (limit B J a b : ℕ) : capL limit B J a b ≤ limit := by
  unfold capL; rw [mn_eq, mn_eq]
  have : min limit (cond (Nat.beq a 0) limit (Nat.div B a)) ≤ limit := Nat.min_le_left _ _
  exact le_trans (Nat.min_le_left _ _) this

theorem capL_lt (limit B J a b k : ℕ) (hk : k < capL limit B J a b) :
    (k + 1) * a ≤ B ∧ (k + 1) * b ≤ J := by
  unfold capL at hk; rw [mn_eq, mn_eq] at hk
  rw [lt_min_iff, lt_min_iff] at hk
  obtain ⟨⟨_, h1⟩, h2⟩ := hk
  constructor
  · by_cases ha : a = 0
    · subst ha; simp
    · have hb : Nat.beq a 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using ha
      rw [hb] at h1; simp only [Bool.cond_false, nat_div_eq] at h1
      exact (Nat.le_div_iff_mul_le (by omega)).mp h1 |>.trans' (by rw [Nat.mul_comm]) |> fun h => by
        have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)).mp (by omega : k + 1 ≤ B / a)
        exact this
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb : Nat.beq b 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hb0
      rw [hb] at h2; simp only [Bool.cond_false, nat_div_eq] at h2
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb0)).mp (by omega : k + 1 ≤ J / b)

theorem capL_ge (limit B J a b k : ℕ) (hk : capL limit B J a b ≤ k) (hl : k < limit) :
    ¬ ((k + 1) * a ≤ B ∧ (k + 1) * b ≤ J) := by
  unfold capL at hk; rw [mn_eq, mn_eq] at hk
  intro ⟨h1, h2⟩
  rw [min_le_iff, min_le_iff] at hk
  rcases hk with (hk | hk) | hk
  · omega
  · by_cases ha : a = 0
    · subst ha; simp at hk; omega
    · have hb : Nat.beq a 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using ha
      rw [hb] at hk; simp only [Bool.cond_false, nat_div_eq] at hk
      have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)).mpr h1
      omega
  · by_cases hb0 : b = 0
    · subst hb0; simp at hk; omega
    · have hb : Nat.beq b 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hb0
      rw [hb] at hk; simp only [Bool.cond_false, nat_div_eq] at hk
      have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb0)).mpr h2
      omega

theorem termB_eq (U seed B J reserve lo hi a b wt c w k : ℕ) (h1 : (k + 1) * a ≤ B) (h2 : (k + 1) * b ≤ J)
    (h3 : (k + 1) * seed ≤ U) :
    termB U seed B J lo hi a b wt c w k = termG (slotT U seed) B J reserve lo hi a b wt c w k := by
  unfold termB termG slotT
  have e1 : Nat.ble (Nat.mul (Nat.add k 1) a) B = true := by simpa [Nat.ble_eq] using h1
  have e2 : Nat.ble (Nat.mul (Nat.add k 1) b) J = true := by simpa [Nat.ble_eq] using h2
  have e3 : Nat.ble (Nat.mul (Nat.add k 1) seed) U = true := by simpa [Nat.ble_eq] using h3
  simp only [e1, e2, e3, Bool.and_self, Bool.cond_true, volA_eq]

theorem termG_zero (U seed B J reserve lo hi a b wt c w k : ℕ) (h : ¬ ((k + 1) * a ≤ B ∧ (k + 1) * b ≤ J)) :
    termG (slotT U seed) B J reserve lo hi a b wt c w k = 0 := by
  unfold termG
  have : (Nat.ble (Nat.mul (Nat.add k 1) a) B && Nat.ble (Nat.mul (Nat.add k 1) b) J) = false := by
    by_contra hh
    apply h
    have hh' : (Nat.ble (Nat.mul (Nat.add k 1) a) B && Nat.ble (Nat.mul (Nat.add k 1) b) J) = true := by simpa using hh
    simp only [Bool.and_eq_true, Nat.ble_eq] at hh'
    exact hh'
  simp only [this, Bool.cond_false]

theorem limF_slot (J U seed k : ℕ) (hk : k < limF J U seed) : (k + 1) * seed ≤ U := by
  unfold limF at hk
  by_cases h : seed = 0
  · subst h; simp
  · have hb : Nat.beq seed 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h
    rw [hb] at hk; simp only [Bool.cond_false, mn_eq, nat_div_eq] at hk
    have : k < U / seed := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mp (by omega)

theorem TFB_eq (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) :
    TFB m B J U rows pole reserve jet slope weight seed lo hi =
      TF m B J U rows pole reserve jet slope weight seed lo hi := by
  have key : lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope) =
      boundG (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed) := by
    unfold boundG
    show lp _ _ = lp (fun k => termG (slotT U seed) B J reserve lo hi jet slope weight _ _ k) _
    refine Eq.trans ?_ (lp_trunc _ (capL (limF J U seed) B J jet slope) (limF J U seed)
      (capL_le _ _ _ _ _) (fun k h1 h2 => termG_zero _ _ _ _ _ _ _ _ _ _ _ _ _
        (capL_ge (limF J U seed) B J jet slope k h1 h2))).symm
    apply lp_congr
    intro k hk
    obtain ⟨c1, c2⟩ := capL_lt _ _ _ _ _ _ hk
    exact termB_eq _ _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 (limF_slot _ _ _ _ (lt_of_lt_of_le hk (capL_le _ _ _ _ _)))
  unfold TFB TF
  rw [key, volA_eq]

end Research6969.PhysicalWindow.Fast

namespace Research6969.PhysicalWindow
open Fast

/-- Kernel-fast certificate for `Triangular`. -/
theorem triangular_of_fast (b : Request) (lo hi : ℕ)
    (h : TFB b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Triangular b lo hi := by
  rw [TFB_eq] at h
  unfold TF at h
  rw [Nat.blt_eq] at h
  unfold Triangular
  rw [boundG_eq b.shape _ (Research6966.HelperAvoidance.triSlots b.shape.U b.seed) (fun j => slotT_eq _ _ _), limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, volF_eq, triF] at h
  simp only [Request.top, Request.limit, Request.shape] at *
  simpa [K1_14.triangle, Research6966.HelperWindowIntervals.cutoff, agreement, Nat.mul_assoc] using h

/-- Kernel-fast certificate for `Rectangle`. -/
theorem rectangle_of_fast (b : Request) (width lo hi : ℕ)
    (h : RF b.shape.m b.shape.B b.shape.J b.shape.U width b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Rectangle b width lo hi := by
  unfold RF at h
  rw [Nat.blt_eq] at h
  unfold Rectangle
  rw [boundG_eq b.shape _ _ (fun j => slotR_eq _ _ _ _), limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, volF_eq] at h
  simp only [Request.top, Request.limit, Request.shape, Research6966.HelperWindowIntervals.box,
    KoalaRect.area] at *
  simpa [Research6966.HelperWindowIntervals.cutoff, agreement, Nat.mul_assoc] using h

end Research6969.PhysicalWindow

end Merged_Z6969FastTri

-- merged module R6970PhysicalCoverCompact
section Merged_R6970PhysicalCoverCompact
set_option Elab.async true

set_option autoImplicit false

namespace Research6969.PhysicalWindow.Compact

def check (test : ℕ → ℕ → Bool) (last : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => lo == last + 1
  | lo, hi :: ends =>
    decide (lo ≤ hi ∧ hi ≤ last) && test lo hi && check test last (hi+1) ends

private theorem sound (fast : ℕ → ℕ → Bool) (test : ℕ → ℕ → Prop)
    (hs : ∀ lo hi, fast lo hi = true → test lo hi) (last first : ℕ) (ends : List ℕ)
    (h : check fast last first ends = true) : Cover test last first ends := by
  induction ends generalizing first with
  | nil =>
    change first = last+1
    exact beq_iff_eq.mp h
  | cons hi ends ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, hs _ _ h.1.2, ih _ h.2⟩

def triCheck (b : Request) (lo hi : ℕ) : Bool :=
  Fast.TFB b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

def rectCheck (b : Request) (width lo hi : ℕ) : Bool :=
  Fast.RF b.shape.m b.shape.B b.shape.J b.shape.U width b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

theorem triangleCover {b : Request} {last first : ℕ} {ends : List ℕ}
    (h : check (triCheck b) last first ends = true) : Cover (Triangular b) last first ends :=
  sound (triCheck b) (Triangular b) (triangular_of_fast b) last first ends h

theorem rectangleCover {b : Request} {width last first : ℕ} {ends : List ℕ}
    (h : check (rectCheck b width) last first ends = true) : Cover (Rectangle b width) last first ends :=
  sound (rectCheck b width) (Rectangle b width) (rectangle_of_fast b width) last first ends h

end Research6969.PhysicalWindow.Compact

end Merged_R6970PhysicalCoverCompact

-- merged module R6966ProofHelperWindowMoment1
section Merged_R6966ProofHelperWindowMoment1

set_option Elab.async true

-- merged module R6966ProofHelperWindowMoments
section Merged_R6966ProofHelperWindowMoments

set_option Elab.async true

namespace Research6966.HelperWindowMoments
open Finset P1_7_1 P1_7_1_3
set_option maxHeartbeats 600000

/-- A supplied cutoff replaces the search in each pole estimate. Every
admissible cutoff yields a bound, and its choice is numeric data. -/
def cutOffset (B J t k : ℕ) : ℕ :=
  (pivotRank6 B J t*k+excess6 B J t k-pivotWeight6 B J t)/6

theorem offset_le (B J t k : ℕ) (hk : k ≤ B) : offsetMoment B J t ≤ cutOffset B J t k := by
  let R := ∑ q ∈ range (B+1), pivotCount B J t q
  let W := ∑ q ∈ range (B+1), q*pivotCount B J t q
  let E := ∑ q ∈ range (B+1), (q-k)*columnCount B J t q
  have bound : largestGradeSum B J t R ≤ R*k+E :=
    inf'_le _ (mem_range.mpr (Nat.lt_succ_iff.mpr hk))
  unfold cutOffset
  rw [← pivot_rank, ← pivot_weight, ← column_excess]
  change largestGradeSum B J t R-W ≤ (6*R*k+6*E-6*W)/6
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.sub_le_sub_right bound W

def packedBlock (B J : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, start, packed =>
    cutOffset B J start (min B (packed%16384)) + packedBlock B J n (start+1) (packed/16384)

theorem block_le (B J length start packed : ℕ) :
    (∑ i ∈ range length, offsetMoment B J (start+i)) ≤ packedBlock B J length start packed := by
  induction length generalizing start packed with
  | zero => simp [packedBlock]
  | succ len ih =>
    rw [sum_range_succ', packedBlock, Nat.add_zero, Nat.add_comm (cutOffset B J start _)]
    apply Nat.add_le_add ?_ (offset_le B J start _ (min_le_left _ _))
    apply le_trans ?_ (ih (start+1) (packed/16384))
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    exact congrArg (offsetMoment B J) (by omega)

private theorem early_zero (B J t : ℕ) (lt : t < J) : offsetMoment B J t = 0 := by
  let R := ∑ q ∈ range (B+1), pivotCount B J t q
  have equal (q : ℕ) (mem : q ∈ range (B+1)) : pivotCount B J t q = columnCount B J t q := by
    have qb := mem_range.mp mem
    unfold pivotCount
    apply min_eq_left
    dsimp only [columnCount]
    omega
  have inf : largestGradeSum B J t R ≤ R*0+
      ∑ q ∈ range (B+1), (q-0)*columnCount B J t q :=
    inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))
  simp only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] at inf
  change largestGradeSum B J t R - (∑ q ∈ range (B+1), q*pivotCount B J t q) = 0
  apply Nat.sub_eq_zero_of_le
  exact inf.trans_eq (sum_congr rfl (fun q mem => congrArg (q*·) (equal q mem).symm))

structure Block where
  length : ℕ
  packed : ℕ
  total : ℕ

def Checked (B J : ℕ) : ℕ → List Block → Prop
  | _, [] => True
  | start, entry::rest =>
    packedBlock B J entry.length start entry.packed = entry.total ∧
      Checked B J (start+entry.length) rest

private theorem partition_le (B J : ℕ) (parts : List Block) (start : ℕ) (checked : Checked B J start parts) :
    (∑ i ∈ range (parts.map Block.length).sum, offsetMoment B J (start+i)) ≤ (parts.map Block.total).sum := by
  induction parts generalizing start with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨this,more⟩ := checked
    simp only [List.map_cons,List.sum_cons]
    rw [sum_range_add]
    refine Nat.add_le_add ((block_le B J entry.length start entry.packed).trans_eq this) ?_
    simpa only [← Nat.add_assoc] using ih (start+entry.length) more

theorem grouped_from_blocks (B J total : ℕ) (parts : List Block)
    (checked : Checked B J J parts) (length : (parts.map Block.length).sum = B+J)
    (price : (parts.map Block.total).sum ≤ total) : groupedPoleMoment B J ≤ total := by
  rw [groupedPoleMoment, show B+2*J=J+(B+J) by omega, sum_range_add]
  rw [sum_eq_zero (fun t ht => early_zero B J t (mem_range.mp ht)), Nat.zero_add, ← length]
  exact (partition_le B J parts J checked).trans price

end Research6966.HelperWindowMoments

end Merged_R6966ProofHelperWindowMoments

-- merged module R6966ProofHelperWindowMoment1
section Merged_R6966ProofHelperWindowMoment1

set_option Elab.async true

namespace Research6966.HelperWindowCatalogue
open HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0









































































end Research6966.HelperWindowCatalogue

end Merged_R6966ProofHelperWindowMoment1

end Merged_R6966ProofHelperWindowMoment1

-- merged module Z6970PoleSteps
section Merged_Z6970PoleSteps
set_option Elab.async true

set_option autoImplicit false

namespace PoleSteps6970

open Finset P1_7_1
open Research6966.HelperWindowMoments (cutOffset offset_le)

/-- The low bit records whether the next cutoff is one larger. -/
def stepMass (B J : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, t, k, steps =>
    cutOffset B J t (min B k) + stepMass B J n (t+1) (k + steps%2) (steps/2)

def interval (B J t n : ℕ) : ℕ := ∑ i ∈ range n, offsetMoment B J (t+i)

theorem step_bound (B J n t k steps : ℕ) : interval B J t n ≤ stepMass B J n t k steps := by
  induction n generalizing t k steps with
  | zero => simp [interval, stepMass]
  | succ n ih =>
    unfold interval
    rw [sum_range_succ', stepMass, Nat.add_zero, Nat.add_comm (cutOffset B J t _)]
    apply Nat.add_le_add ?_ (offset_le B J t _ (min_le_left _ _))
    simpa only [interval, Nat.add_assoc, Nat.add_comm 1] using ih (t+1) (k+steps%2) (steps/2)

theorem steps {B J n t k bits amount : ℕ} (h : stepMass B J n t k bits = amount) :
    interval B J t n ≤ amount := (step_bound ..).trans_eq h

theorem append {B J t n m v w : ℕ} (a : interval B J t n ≤ v)
    (b : interval B J (t+n) m ≤ w) : interval B J t (n+m) ≤ v+w := by
  unfold interval at *
  rw [sum_range_add]
  exact Nat.add_le_add a (by simpa only [Nat.add_assoc] using b)

theorem whole (B J total : ℕ) (h : interval B J J (B+J) ≤ total) : groupedPoleMoment B J ≤ total := by
  rw [groupedPoleMoment, show B+2*J = J+(B+J) by omega, sum_range_add]
  have early (t : ℕ) (ht : t ∈ range J) : offsetMoment B J t = 0 := by
    have ht' := mem_range.mp ht
    have same (q : ℕ) (hq : q ∈ range (B+1)) : pivotCount B J t q = columnCount B J t q := by
      have hq' := mem_range.mp hq
      unfold pivotCount
      apply min_eq_left
      dsimp [columnCount]
      omega
    unfold offsetMoment
    apply Nat.sub_eq_zero_of_le
    apply (inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))).trans
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    exact le_of_eq (sum_congr rfl fun q hq => congrArg (q * ·) (same q hq).symm)
  rw [sum_eq_zero early, Nat.zero_add]
  exact h

end PoleSteps6970

end Merged_Z6970PoleSteps

-- merged module Z6970PolePrices
section Merged_Z6970PolePrices
set_option Elab.async true

set_option autoImplicit false

namespace PoleAffine6970

def tri (k : ℕ) : ℕ := (k+1).choose 2

def cubicSum (N n : ℕ) : ℕ :=
  (N+1-n) * Nat.fast_choose (n+1) 3 + Nat.fast_choose (n+1) 4

def charge (N H k : ℕ) : ℕ := (N-k) * (tri k - tri (k-H))

def chargePrefix (N H n : ℕ) : ℕ := cubicSum N n - cubicSum (N-H) (n-H)

def tailTerm (B J e : ℕ) : ℕ :=
  let w := min (J+1) e
  let p := (e+1)/2
  let r := p*(e+1-p)
  let d := (r-1)/w
  (2*r*(B-d) + w*d*(d+1) - r*(e-1))/2

def tailSum (B J : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tailSum B J n + tailTerm B J (n+1)

def budget (B J : ℕ) : ℕ :=
  chargePrefix (B+1) (J+1) (B-J+1) + tailSum B J (2*J)

end PoleAffine6970

end Merged_Z6970PolePrices

-- merged module Z6970PolePieces
section Merged_Z6970PolePieces
set_option Elab.async true

set_option autoImplicit false
namespace PoleAffine6970
open Finset

theorem twice_tri (k : ℕ) : 2*tri k = k*(k+1) := by
  simpa [tri, Nat.mul_comm] using (Nat.add_one_mul_choose_eq k 1).symm

theorem twice_diff (k H : ℕ) : 2*(tri k-tri (k-H)) = min k H*(2*k+1-min k H) := by
  by_cases hk : k ≤ H
  · rw [min_eq_left hk, Nat.sub_eq_zero_of_le hk, show 2*k+1-k = k+1 by omega,
      show tri 0 = 0 by decide, Nat.sub_zero, twice_tri]
  have hh : H ≤ k := by omega
  rw [min_eq_right hh, show 2*k+1-H = 2*(k-H)+H+1 by omega]
  have hle : tri (k-H) ≤ tri k := Nat.choose_le_choose 2 (by omega : k-H+1 ≤ k+1)
  have sum := Nat.sub_add_cancel hle
  have val := twice_tri k
  have prev := twice_tri (k-H)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hh
  simp only [Nat.add_sub_cancel_left] at sum prev ⊢
  nlinarith only [sum, val, prev]

theorem late_cut (B J e : ℕ) (shape : 2*J ≤ B) (pos : 0 < e) (size : e ≤ 2*J) :
    let w := min (J+1) e
    let p := (e+1)/2
    let d := (p*(e+1-p)-1)/w
    d ≤ J ∧ w ≤ B-d+1 := by
  let w := min (J+1) e
  let p := (e+1)/2
  have wp : 0 < w := by dsimp [w]; omega
  have h1 : p ≤ w := by dsimp [p,w]; omega
  have h2 : e+1-p ≤ J+1 := by dsimp [p]; omega
  have prod : p*(e+1-p) ≤ (J+1)*w := (Nat.mul_le_mul h1 h2).trans_eq (Nat.mul_comm _ _)
  have positive : 0 < (J+1)*w := Nat.mul_pos (by omega) wp
  have lt : p*(e+1-p)-1 < (J+1)*w := by omega
  let d := (p*(e+1-p)-1)/w
  have bound : d ≤ J := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul wp).mpr lt)
  change d ≤ J ∧ w ≤ B-d+1
  have wh : w ≤ J+1 := min_le_left _ _
  exact ⟨bound, by omega⟩

theorem reverse_tail (B J n : ℕ) : (∑ i ∈ range n, tailTerm B J (n-i)) = tailSum B J n := by
  have normal (m : ℕ) : (∑ i ∈ range m, tailTerm B J (i+1)) = tailSum B J m := by
    induction m with
    | zero => simp [tailSum]
    | succ m ih => rw [sum_range_succ, ih, tailSum]
  calc
    _ = ∑ i ∈ range n, tailTerm B J ((n-1-i)+1) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      congr 1 <;> omega
    _ = _ := (sum_range_reflect (fun i => tailTerm B J (i+1)) n).trans (normal n)

end PoleAffine6970

end Merged_Z6970PolePieces

-- merged module Z6970PoleAffineSum
section Merged_Z6970PoleAffineSum
set_option Elab.async true

set_option autoImplicit false

namespace PoleAffine6970
open Finset

private theorem cubic_step {N n : ℕ} (hn : n ≤ N) :
    cubicSum N (n+1) = cubicSum N n + (N-n)*tri n := by
  simp only [cubicSum, tri, ← Nat.choose_eq_fast_choose]
  rw [show N+1-(n+1) = N-n by omega, show N+1-n = (N-n)+1 by omega,
    Nat.choose_succ_succ (n+1) 2, Nat.choose_succ_succ (n+1) 3]
  ring

theorem cubic_sum (N n : ℕ) (hn : n ≤ N+1) :
    (∑ k ∈ range n, (N-k)*tri k) = cubicSum N n := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    change 0 = (N+1-0)*0+0
    simp
  | succ n ih => rw [sum_range_succ, ih (by omega), cubic_step (by omega)]

theorem charge_sum (N H n : ℕ) (hn : n ≤ N+1) :
    (∑ k ∈ range n, charge N H k) = chargePrefix N H n := by
  have shifted : (∑ k ∈ range n, (N-k)*tri (k-H)) = cubicSum (N-H) (n-H) := by
    rw [P1_7_1_3.sum_after (fun k => (N-k)*tri (k-H)) n H (by
      intro q hq
      simp [Nat.sub_eq_zero_of_le hq.le, tri])]
    simpa only [Nat.add_sub_cancel_left, Nat.sub_add_eq] using cubic_sum (N-H) (n-H) (by omega)
  have sum : (∑ k ∈ range n, charge N H k) + (∑ k ∈ range n, (N-k)*tri (k-H)) =
      ∑ k ∈ range n, (N-k)*tri k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold charge
    have hle : tri (k-H) ≤ tri k := Nat.choose_le_choose 2 (by omega : k-H+1 ≤ k+1)
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  rw [shifted, cubic_sum N n hn] at sum
  unfold chargePrefix
  omega

theorem span_sum (N H start n : ℕ) (hn : start+n ≤ N+1) :
    (∑ i ∈ range n, charge N H (start+i)) = chargePrefix N H (start+n) - chargePrefix N H start := by
  have sum := sum_range_add (charge N H) start n
  rw [charge_sum _ _ _ hn, charge_sum _ _ _ (by omega)] at sum
  omega

end PoleAffine6970

end Merged_Z6970PoleAffineSum

-- merged module Z6970PoleAffineValue
section Merged_Z6970PoleAffineValue

set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Research6966.HelperWindowMoments

open Finset P1_7_1 P1_7_1_3

private theorem product_sum (n a b : ℕ) :
    6 * (∑ i ∈ range n, (a+i)*(b+i)) = productSum6 n a b := by
  induction n with
  | zero => simp [productSum6]
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases n with
    | zero => simp [productSum6, Nat.mul_assoc]
    | succ m => simp only [productSum6, Nat.succ_sub_one]; ring

private theorem weight_sum (N a : ℕ) :
    6 * (∑ q ∈ range N, q * ramp a q) = rampWeight6 N a := by
  rw [sum_after (fun q => q * ramp a q) N a
    (fun q hq => by rw [show ramp a q = 0 by unfold ramp; omega, mul_zero])]
  unfold rampWeight6
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show ramp a (a+i) = 1+i by unfold ramp; omega]

private theorem excess_sum (N k a : ℕ) :
    6 * (∑ q ∈ range N, (q-k) * ramp a q) = rampExcess6 N k a := by
  let s := max (k+1) a
  have hs₁ : k+1 ≤ s := le_max_left _ _
  have hs₂ : a ≤ s := le_max_right _ _
  have hz (q : ℕ) (hq : q < s) : (q-k) * ramp a q = 0 := by
    by_cases h : q ≤ k
    · rw [Nat.sub_eq_zero_of_le h, zero_mul]
    · rw [show ramp a q = 0 by dsimp [s, ramp] at *; omega, mul_zero]
  rw [sum_after (fun q => (q-k) * ramp a q) N s hz]
  change _ = productSum6 (N-s) (s-k) (s+1-a)
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [show s+i-k = s-k+i by omega, show ramp a (s+i) = s+1-a+i by unfold ramp; omega]

private theorem prod_cast (n a b : ℕ) :
    (productSum6 n a b : ℤ) =
      6*(n:ℤ)*a*b + 3*((a:ℤ)+b)*n*(n-1) + (n:ℤ)*(n-1)*(2*(n-1)+1) := by
  cases n <;> simp [productSum6, Nat.cast_succ]

private theorem affine_algebra (N H k : ℕ) (hH : H ≤ N) (hk : k < N)
    (r w e : ℤ)
    (hr : r + (rampCount6 N H : ℤ) + rampCount6 N (N-k) =
      (rampCount6 N 0 : ℤ) + 3*((k-H:ℕ):ℤ)*(((k-H:ℕ):ℤ)+1))
    (hw : w + (rampWeight6 N H : ℤ) + rampWeight6 N (N-k) =
      (rampWeight6 N 0 : ℤ) +
        (productSum6 (k-H) (N+H-k) 1 : ℤ))
    (he : e + (rampExcess6 N k H : ℤ) = rampExcess6 N k 0) :
    r*k + e - w =
      3*((N:ℤ)-k)*min k H*(2*(k:ℤ)+1-min k H) := by
  have h₁ : k+1 ≤ N := by omega
  have h₃ : k ≤ N+H := by omega
  have reduce : N - (N-k) = k := by omega
  simp only [rampCount6, rampWeight6, rampExcess6, Nat.sub_zero, max_eq_left (Nat.zero_le (k+1)),
    reduce, prod_cast] at hr hw he
  push_cast [Nat.cast_sub hH, Nat.cast_sub h₁, Nat.cast_sub h₃,
    Nat.cast_sub (Nat.le_of_lt hk)] at hr hw he
  have hR := congrArg (fun x : ℤ => x*k) hr
  clear hr
  by_cases lh : H ≤ k
  · simp only [min_eq_right lh, max_eq_left (show H ≤ k+1 by omega)] at he ⊢
    push_cast [Nat.cast_sub h₁, Nat.cast_sub lh,
      Nat.cast_sub (show H ≤ k+1+1 by omega),
      Nat.cast_sub (show k ≤ k+1 by omega)] at hR hw he
    linear_combination hR + he - hw
  · have kl : k ≤ H := by omega
    simp only [min_eq_left kl, max_eq_right (show k+1 ≤ H by omega),
      Nat.sub_eq_zero_of_le kl] at hR hw he ⊢
    push_cast [Nat.cast_sub hH, Nat.cast_sub kl,
      Nat.cast_sub (show H ≤ H+1 by omega),
      Nat.cast_sub (show k ≤ k+1 by omega)] at hR hw he
    linear_combination hR + he - hw

theorem cutOffset_affine (B J t k : ℕ) (lower : J ≤ t) (upper : t < B)
    (cut : k = t-J+1) :
    6 * cutOffset B J t k =
      3 * (B+1-k) * min k (J+1) * (2*k+1-min k (J+1)) := by
  let N := B+1
  let H := J+1
  have hN : H ≤ N := by dsimp [H,N]; omega
  have hk : k < N := by dsimp [N]; omega
  have hrow (q : ℕ) :
      pivotCount B J t q + ramp H q + ramp (N-k) q =
        ramp 0 q + ramp (N+H-k) q := by
    unfold pivotCount columnCount ramp
    dsimp [N,H]
    omega
  have hcolumn (q : ℕ) : columnCount B J t q + ramp H q = ramp 0 q := by
    unfold columnCount ramp
    dsimp [H]
    omega
  have pivot (f stat : ℕ → ℕ) (hs : ∀ a,
      6 * (∑ q ∈ range N, f q * ramp a q) = stat a) :
      6 * (∑ q ∈ range N, f q * pivotCount B J t q) + stat H + stat (N-k) =
        stat 0 + stat (N+H-k) := by
    simp only [← hs, ← Nat.mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun q _ => by simp only [hrow]
  have rank := pivot (fun _ => 1) (rampCount6 N) (by intro a; simpa only [one_mul] using ramp_count N a)
  simp only [one_mul, N, pivot_rank] at rank
  have weight := pivot id (rampWeight6 N) (weight_sum N)
  simp only [id_eq, N, pivot_weight] at weight
  have ex : excess6 B J t k + rampExcess6 N k H = rampExcess6 N k 0 := by
    rw [← column_excess, ← excess_sum, ← excess_sum, ← Nat.mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun q _ => by rw [← Nat.mul_add, hcolumn]
  have drop₁ : N - (N+H-k) = k-H := by omega
  have rankZ := congrArg (fun x : ℕ => (x:ℤ)) rank
  have weightZ := congrArg (fun x : ℕ => (x:ℤ)) weight
  have excessZ := congrArg (fun x : ℕ => (x:ℤ)) ex
  push_cast at rankZ weightZ excessZ
  have rankZ' : (pivotRank6 B J t : ℤ) + (rampCount6 N H : ℤ) + rampCount6 N (N-k) =
      (rampCount6 N 0 : ℤ) + 3*((k-H:ℕ):ℤ)*(((k-H:ℕ):ℤ)+1) := by
    have last : (rampCount6 N (N+H-k) : ℤ) = 3*((k-H:ℕ):ℤ)*(((k-H:ℕ):ℤ)+1) := by
      unfold rampCount6
      rw [drop₁]
      push_cast
      rfl
    rw [← last]
    exact rankZ
  have weightZ' : (pivotWeight6 B J t : ℤ) + (rampWeight6 N H : ℤ) + rampWeight6 N (N-k) =
      (rampWeight6 N 0 : ℤ) + (productSum6 (k-H) (N+H-k) 1 : ℤ) := by
    have last : (rampWeight6 N (N+H-k) : ℤ) = (productSum6 (k-H) (N+H-k) 1 : ℤ) := by
      unfold rampWeight6
      rw [drop₁]
    rw [← last]
    exact weightZ
  have formula := affine_algebra N H k hN hk _ _ _ rankZ' weightZ' excessZ
  let target := 3 * (N-k) * min k H * (2*k+1-min k H)
  have hm : min k H ≤ 2*k+1 := by have := min_le_left k H; omega
  have signed : (pivotRank6 B J t : ℤ)*k + excess6 B J t k - pivotWeight6 B J t =
      (target : ℤ) := by
    simpa [target, Nat.cast_sub (Nat.le_of_lt hk), Nat.cast_sub hm] using formula
  have order : pivotWeight6 B J t ≤ pivotRank6 B J t*k+excess6 B J t k := by
    have hnon : (0 : ℤ) ≤ target := by positivity
    exact_mod_cast (show (pivotWeight6 B J t : ℤ) ≤ (pivotRank6 B J t : ℤ)*k + excess6 B J t k by omega)
  unfold cutOffset
  rw [← pivot_rank, ← pivot_weight, ← column_excess]
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by decide)]
  rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← Nat.mul_assoc, pivot_rank, pivot_weight, column_excess]
  exact_mod_cast (by simpa [Nat.cast_sub order] using signed :
    ((pivotRank6 B J t*k+excess6 B J t k-pivotWeight6 B J t : ℕ):ℤ) = target)

end Research6966.HelperWindowMoments

end Merged_Z6970PoleAffineValue

-- merged module Z6970PoleLateValue
section Merged_Z6970PoleLateValue

set_option Elab.async true

namespace Research6966.HelperWindowMoments

open P1_7_1_3

private theorem late_ramp_count (N a : ℕ) (ha : a ≤ N) :
    (rampCount6 N a : ℤ) = 3*((N : ℤ)-a)*((N : ℤ)-a+1) := by
  simp only [rampCount6, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]

private theorem late_ramp_weight_diff (a d : ℕ) :
    (productSum6 d a 1 : ℤ) =
      3*(a : ℤ)*d*(d+1) + 2*(d : ℤ)*(d-1)*(d+1) := by
  cases d with
  | zero => simp [productSum6]
  | succ d =>
    simp only [productSum6, Nat.succ_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
    ring

private theorem late_ramp_weight (N a : ℕ) (ha : a ≤ N) :
    (rampWeight6 N a : ℤ) =
      3*(a : ℤ)*((N : ℤ)-a)*((N : ℤ)-a+1) +
        2*((N : ℤ)-a)*((N : ℤ)-a-1)*((N : ℤ)-a+1) := by
  unfold rampWeight6
  rw [late_ramp_weight_diff, Nat.cast_sub ha]

private theorem late_pivot_rank (N e p : ℕ) (hN : e+1 ≤ N) (hp : p ≤ e+1) :
    rampCount6 N 0 + rampCount6 N (e+1) -
      (rampCount6 N p + rampCount6 N (e+1-p)) = 6*(p*(e+1-p)) := by
  have h : rampCount6 N 0 + rampCount6 N (e+1) =
      rampCount6 N p + rampCount6 N (e+1-p) + 6*(p*(e+1-p)) := by
    have hcast : ((rampCount6 N 0 + rampCount6 N (e+1) : ℕ) : ℤ) =
        ((rampCount6 N p + rampCount6 N (e+1-p) + 6*(p*(e+1-p)) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [late_ramp_count N 0 (Nat.zero_le _), late_ramp_count N (e+1) hN,
        late_ramp_count N p (hp.trans hN),
        late_ramp_count N (e+1-p) ((Nat.sub_le _ _).trans hN), Nat.cast_sub hp]
      push_cast
      ring
    exact_mod_cast hcast
  rw [h, Nat.add_sub_cancel_left]

private theorem late_pivot_weight (N e p : ℕ) (he : 1 ≤ e) (hN : e+1 ≤ N) (hp : p ≤ e+1) :
    rampWeight6 N 0 + rampWeight6 N (e+1) -
      (rampWeight6 N p + rampWeight6 N (e+1-p)) = 3*(p*(e+1-p))*(e-1) := by
  have h : rampWeight6 N 0 + rampWeight6 N (e+1) =
      rampWeight6 N p + rampWeight6 N (e+1-p) + 3*(p*(e+1-p))*(e-1) := by
    have hcast : ((rampWeight6 N 0 + rampWeight6 N (e+1) : ℕ) : ℤ) =
        ((rampWeight6 N p + rampWeight6 N (e+1-p) + 3*(p*(e+1-p))*(e-1) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [late_ramp_weight N 0 (Nat.zero_le _), late_ramp_weight N (e+1) hN,
        late_ramp_weight N p (hp.trans hN),
        late_ramp_weight N (e+1-p) ((Nat.sub_le _ _).trans hN), Nat.cast_sub hp, Nat.cast_sub he]
      push_cast
      ring
    exact_mod_cast hcast
  rw [h, Nat.add_sub_cancel_left]

private theorem late_product_shift (n b w : ℕ) :
    productSum6 n 1 (b+w) = productSum6 n 1 b + 3*w*n*(n+1) := by
  cases n with
  | zero => simp [productSum6]
  | succ n =>
    simp only [productSum6, Nat.succ_sub_one]
    ring

private theorem late_excess (B k w : ℕ) (hw : w ≤ k+1) :
    rampExcess6 (B+1) k 0 - rampExcess6 (B+1) k w =
      3*w*(B-k)*(B-k+1) := by
  unfold rampExcess6
  rw [max_eq_left (Nat.zero_le _), max_eq_left hw]
  have hd : B+1-(k+1) = B-k := by omega
  have h1 : k+1-k = 1 := by omega
  have h2 : k+1+1 = (k+1+1-w)+w := by omega
  simp only [hd, h1, Nat.sub_zero]
  conv_lhs => arg 1; arg 3; rw [h2]
  rw [late_product_shift, Nat.add_sub_cancel_left]

theorem cutOffset_late_value (B J t k : ℕ) (hshape : 2*J ≤ B) (hlo : B ≤ t)
    (hhi : t < B+2*J) (_hk : k ≤ B) (hw : min (J+1) (B+2*J-t) ≤ k+1) :
    let e := B+2*J-t
    let w := min (J+1) e
    let p := (e+1)/2
    let R := p*(e+1-p)
    cutOffset B J t k = (2*R*k + w*(B-k)*(B-k+1) - R*(e-1))/2 := by
  let e := B+2*J-t
  let w := min (J+1) e
  let p := (e+1)/2
  let R := p*(e+1-p)
  change cutOffset B J t k = (2*R*k + w*(B-k)*(B-k+1) - R*(e-1))/2
  have he : 1 ≤ e := by dsimp [e]; omega
  have hN : e+1 ≤ B+1 := by dsimp [e]; omega
  have hp : p ≤ e+1 := by dsimp [p]; omega
  have low_eq : low J t = 0 := by unfold low; omega
  have width_eq : width B J t = w := by unfold width high; rw [low_eq]; dsimp [w, e]; omega
  have peak_eq : peak B J t = p := by
    unfold peak
    rw [width_eq, low_eq, Nat.sub_zero]
    change min w p = p
    apply min_eq_right
    dsimp [w, p, e]
    omega
  have hRank : pivotRank6 B J t = 6*R := by
    simp only [pivotRank6, pivotVolume6, low_eq, peak_eq, Nat.zero_add]
    exact late_pivot_rank (B+1) e p hN hp
  have hWeight : pivotWeight6 B J t = 3*R*(e-1) := by
    simp only [pivotWeight6, pivotVolume6, low_eq, peak_eq, Nat.zero_add]
    exact late_pivot_weight (B+1) e p he hN hp
  have hExcess : excess6 B J t k = 3*w*(B-k)*(B-k+1) := by
    simp only [excess6, columnVolume6, low_eq, width_eq, Nat.zero_add]
    exact late_excess B k w hw
  unfold cutOffset
  rw [hRank, hWeight, hExcess]
  have hnumerator : 6*R*k + 3*w*(B-k)*(B-k+1) - 3*R*(e-1) =
      3*(2*R*k + w*(B-k)*(B-k+1) - R*(e-1)) := by
    calc
      _ = 3*(2*R*k + w*(B-k)*(B-k+1)) - 3*(R*(e-1)) := by congr 1 <;> ring
      _ = _ := by conv_rhs => rw [Nat.mul_sub_left_distrib]
  rw [hnumerator]
  omega

end Research6966.HelperWindowMoments

end Merged_Z6970PoleLateValue

-- merged module Z6970PoleFormulaBound
section Merged_Z6970PoleFormulaBound
set_option Elab.async true

set_option autoImplicit false

namespace PoleAffine6970
open Finset P1_7_1 PoleSteps6970
open Research6966.HelperWindowMoments (cutOffset offset_le cutOffset_affine cutOffset_late_value)

theorem early_term (B J t : ℕ) (lo : J ≤ t) (hi : t < B) :
    offsetMoment B J t ≤ charge (B+1) (J+1) (t-J+1) := by
  let k := t-J+1
  have cut := cutOffset_affine B J t k lo hi rfl
  have charge_eq : 6*charge (B+1) (J+1) k =
      3*(B+1-k)*min k (J+1)*(2*k+1-min k (J+1)) := by
    unfold charge
    rw [show 6*((B+1-k)*(tri k - tri (k-(J+1)))) =
      3*(B+1-k)*(2*(tri k-tri (k-(J+1)))) by ring, twice_diff]
    ring
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (cut.trans charge_eq.symm)
  exact (offset_le B J t k (by dsimp [k]; omega)).trans_eq eq

theorem late_term (B J t : ℕ) (shape : 2*J ≤ B) (lo : B ≤ t) (hi : t < B+2*J) :
    offsetMoment B J t ≤ tailTerm B J (B+2*J-t) := by
  let e := B+2*J-t
  let w := min (J+1) e
  let p := (e+1)/2
  let r := p*(e+1-p)
  let d := (r-1)/w
  have cut := late_cut B J e shape (by dsimp [e];omega) (by dsimp [e];omega)
  change d ≤ J ∧ w ≤ B-d+1 at cut
  have eq := cutOffset_late_value B J t (B-d) shape lo hi (Nat.sub_le _ _) cut.2
  change cutOffset _ _ _ _ = (2*r*(B-d) + w*(B-(B-d))*(B-(B-d)+1) - r*(e-1))/2 at eq
  have hd : d ≤ B := cut.1.trans (by omega)
  rw [Nat.sub_sub_self hd] at eq
  exact (offset_le B J t (B-d) (Nat.sub_le _ _)).trans_eq eq

theorem budget_bound (B J : ℕ) (shape : 2*J ≤ B) : groupedPoleMoment B J ≤ budget B J := by
  apply whole
  have a : interval B J J (B-J) ≤ chargePrefix (B+1) (J+1) (B-J+1) := by
    have sum := span_sum (B+1) (J+1) 1 (B-J) (by omega)
    have zero : chargePrefix (B+1) (J+1) 1 = 0 := by
      rw [← charge_sum _ _ _ (by omega), sum_range_one]
      simp [charge]
    rw [zero, Nat.sub_zero, Nat.add_comm 1] at sum
    rw [← sum]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    simpa only [Nat.add_sub_cancel_left, Nat.add_comm 1] using
      early_term B J (J+i) (by omega) (by omega)
  have b : interval B J B (2*J) ≤ tailSum B J (2*J) := by
    rw [← reverse_tail]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    convert late_term B J (B+i) shape (by omega) (by omega) using 1 <;> congr 1 <;> omega
  rw [show B+J = (B-J)+(2*J) by omega]
  exact append a (by simpa only [Nat.add_sub_of_le (by omega : J ≤ B)] using b)

theorem certified (B J total : ℕ) (shape : 2*J ≤ B) (h : budget B J ≤ total) :
    groupedPoleMoment B J ≤ total := (budget_bound B J shape).trans h

end PoleAffine6970

end Merged_Z6970PoleFormulaBound

-- merged module Z6969Pack0642
section Merged_Z6969Pack0642

set_option Elab.async true

-- Source: Research6969.PhysicalChecks001
section Z6969Source0878
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src4 : Request := ⟨⟨⟨2600,3627,819,24409⟩,546063062138880,4910333421859⟩,45,1,1,128483,41⟩
theorem cover4 : PhysicalWindow.Cover (PhysicalWindow.Triangular src4) 2587 2490 [2491, 2497, 2514, 2561, 2587] := triangleCover (by decide +kernel)
def src5 : Request := ⟨⟨⟨2600,3626,775,31694⟩,523640687820800,4699589564453⟩,63,1,1,128483,49⟩
theorem cover5 : PhysicalWindow.Cover (PhysicalWindow.Triangular src5) 2587 2490 [2494, 2508, 2548, 2587] := triangleCover (by decide +kernel)
def src6 : Request := ⟨⟨⟨2600,3626,793,24211⟩,532875289296896,4784491173220⟩,63,1,1,128483,49⟩
theorem cover6 : PhysicalWindow.Cover (PhysicalWindow.Triangular src6) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src7 : Request := ⟨⟨⟨2300,3207,702,23939⟩,369170633195520,2930605494152⟩,85,1,1,128483,65⟩
theorem cover7 : PhysicalWindow.Cover (PhysicalWindow.Triangular src7) 2587 2490 [2491, 2496, 2510, 2550, 2587] := triangleCover (by decide +kernel)
def src8 : Request := ⟨⟨⟨2300,3207,702,25043⟩,369170633195520,2930605494152⟩,85,1,1,128483,65⟩
theorem cover8 : PhysicalWindow.Cover (PhysicalWindow.Triangular src8) 2587 2490 [2501, 2535, 2587] := triangleCover (by decide +kernel)
def src9 : Request := ⟨⟨⟨2800,3902,854,35655⟩,665461916958720,6418829718882⟩,150,1,1,128483,97⟩
theorem cover9 : PhysicalWindow.Cover (PhysicalWindow.Triangular src9) 2587 2490 [2508, 2562, 2587] := triangleCover (by decide +kernel)
def src10 : Request := ⟨⟨⟨2800,3902,882,30856⟩,681932636815360,6581809445307⟩,150,1,1,128483,97⟩
theorem cover10 : PhysicalWindow.Cover (PhysicalWindow.Triangular src10) 2587 2490 [2491, 2497, 2514, 2561, 2587] := triangleCover (by decide +kernel)
def src11 : Request := ⟨⟨⟨2300,3204,724,33911⟩,377903408742400,2992689220368⟩,150,1,1,128483,129⟩
theorem cover11 : PhysicalWindow.Cover (PhysicalWindow.Triangular src11) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src12 : Request := ⟨⟨⟨2300,3204,724,35722⟩,377903408742400,2992689220368⟩,150,1,1,128483,129⟩
theorem cover12 : PhysicalWindow.Cover (PhysicalWindow.Triangular src12) 2587 2490 [2496, 2516, 2572, 2587] := triangleCover (by decide +kernel)
def src13 : Request := ⟨⟨⟨2300,3203,724,43454⟩,377903408742400,2989680899568⟩,195,1,1,128483,257⟩
theorem cover13 : PhysicalWindow.Cover (PhysicalWindow.Triangular src13) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src14 : Request := ⟨⟨⟨2300,3203,724,45124⟩,377903408742400,2989680899568⟩,195,1,1,128483,257⟩
theorem cover14 : PhysicalWindow.Cover (PhysicalWindow.Triangular src14) 2587 2490 [2496, 2515, 2569, 2587] := triangleCover (by decide +kernel)
def src15 : Request := ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,1,1,128483,513⟩
theorem cover15 : PhysicalWindow.Cover (PhysicalWindow.Triangular src15) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
def src16 : Request := ⟨⟨⟨2600,3620,775,62230⟩,523640687820800,4674619806217⟩,250,1,1,128483,513⟩
theorem cover16 : PhysicalWindow.Cover (PhysicalWindow.Triangular src16) 2587 2490 [2491, 2497, 2514, 2563, 2587] := triangleCover (by decide +kernel)
def src18 : Request := ⟨⟨⟨2300,3201,702,79852⟩,369170633195520,2912992731804⟩,250,1,1,128483,1025⟩
theorem cover18 : PhysicalWindow.Cover (PhysicalWindow.Triangular src18) 2587 2490 [2495, 2512, 2561, 2587] := triangleCover (by decide +kernel)
def src19 : Request := ⟨⟨⟨2800,3896,854,108161⟩,665461916958720,6387110095257⟩,325,1,1,128483,2049⟩
theorem cover19 : PhysicalWindow.Cover (PhysicalWindow.Triangular src19) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0878

-- Source: Research6969.PhysicalChecks002
section Z6969Source0879
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src20 : Request := ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,1,1,128483,2049⟩
theorem cover20 : PhysicalWindow.Cover (PhysicalWindow.Triangular src20) 2587 2490 [2496, 2516, 2572, 2587] := triangleCover (by decide +kernel)
def src21 : Request := ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,1,1,128483,4097⟩
theorem cover21 : PhysicalWindow.Cover (PhysicalWindow.Triangular src21) 2587 2490 [2499, 2529, 2587] := triangleCover (by decide +kernel)
def src23 : Request := ⟨⟨⟨1000,1391,298,53925⟩,29875017875456,102347572200⟩,115,1,1,128483,8193⟩
theorem cover23 : PhysicalWindow.Cover (PhysicalWindow.Triangular src23) 2587 2490 [2499, 2529, 2587] := triangleCover (by decide +kernel)
def src24 : Request := ⟨⟨⟨720,1001,215,94584⟩,11188961280000,27567674131⟩,85,1,1,128483,32769⟩
theorem cover24 : PhysicalWindow.Cover (PhysicalWindow.Triangular src24) 2587 2490 [2500, 2535, 2587] := triangleCover (by decide +kernel)
def src25 : Request := ⟨⟨⟨2800,3907,854,99591⟩,665461916958720,6445344460182⟩,4,2,1,256967,21⟩
theorem cover25 : PhysicalWindow.Cover (PhysicalWindow.Triangular src25) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src26 : Request := ⟨⟨⟨3000,4184,894,375939⟩,804053213511680,8326836739738⟩,9,2,1,256967,21⟩
theorem cover26 : PhysicalWindow.Cover (PhysicalWindow.Triangular src26) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src27 : Request := ⟨⟨⟨2899,4038,864,384053⟩,725650419220480,7232363502162⟩,9,2,1,256967,22⟩
theorem cover27 : PhysicalWindow.Cover (PhysicalWindow.Triangular src27) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src28 : Request := ⟨⟨⟨2600,3628,793,54651⟩,532875289296896,4792991160379⟩,4,2,1,256967,23⟩
theorem cover28 : PhysicalWindow.Cover (PhysicalWindow.Triangular src28) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src29 : Request := ⟨⟨⟨2917,4064,890,68676⟩,752568113037312,7555988947369⟩,7,2,1,256967,23⟩
theorem cover29 : PhysicalWindow.Cover (PhysicalWindow.Triangular src29) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src30 : Request := ⟨⟨⟨3000,4184,894,126553⟩,804053213511680,8326836739738⟩,9,2,1,256967,23⟩
theorem cover30 : PhysicalWindow.Cover (PhysicalWindow.Triangular src30) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src31 : Request := ⟨⟨⟨3000,4184,894,130242⟩,804053213511680,8326836739738⟩,9,2,1,256967,23⟩
theorem cover31 : PhysicalWindow.Cover (PhysicalWindow.Triangular src31) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
def src32 : Request := ⟨⟨⟨3013,4182,898,305647⟩,814632873492480,8343071159337⟩,10,2,1,256967,23⟩
theorem cover32 : PhysicalWindow.Cover (PhysicalWindow.Triangular src32) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src33 : Request := ⟨⟨⟨2800,3907,834,115771⟩,653560508579840,6327305614587⟩,9,2,1,256967,24⟩
theorem cover33 : PhysicalWindow.Cover (PhysicalWindow.Triangular src33) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
def src34 : Request := ⟨⟨⟨2800,3907,854,74738⟩,665461916958720,6445344460182⟩,9,2,1,256967,24⟩
theorem cover34 : PhysicalWindow.Cover (PhysicalWindow.Triangular src34) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src35 : Request := ⟨⟨⟨2600,3628,775,91474⟩,523640687820800,4707932919737⟩,9,2,1,256967,25⟩
theorem cover35 : PhysicalWindow.Cover (PhysicalWindow.Triangular src35) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0879

-- Source: Research6969.PhysicalChecks003
section Z6969Source0880
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src36 : Request := ⟨⟨⟨2800,3907,854,45893⟩,665461916958720,6445344460182⟩,9,2,1,256967,25⟩
theorem cover36 : PhysicalWindow.Cover (PhysicalWindow.Triangular src36) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src37 : Request := ⟨⟨⟨2800,3907,854,42101⟩,665461916958720,6445344460182⟩,15,2,1,256967,27⟩
theorem cover37 : PhysicalWindow.Cover (PhysicalWindow.Triangular src37) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src38 : Request := ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,15,2,1,256967,27⟩
theorem cover38 : PhysicalWindow.Cover (PhysicalWindow.Triangular src38) 2587 2490 [2494, 2508, 2548, 2587] := triangleCover (by decide +kernel)
def src39 : Request := ⟨⟨⟨2800,3907,854,43425⟩,665461916958720,6445344460182⟩,22,2,1,256967,29⟩
theorem cover39 : PhysicalWindow.Cover (PhysicalWindow.Triangular src39) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src40 : Request := ⟨⟨⟨2800,3907,854,45124⟩,665461916958720,6445344460182⟩,22,2,1,256967,29⟩
theorem cover40 : PhysicalWindow.Cover (PhysicalWindow.Triangular src40) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
def src41 : Request := ⟨⟨⟨2600,3628,775,35655⟩,523640687820800,4707932919737⟩,22,2,1,256967,31⟩
theorem cover41 : PhysicalWindow.Cover (PhysicalWindow.Triangular src41) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
def src42 : Request := ⟨⟨⟨2600,3628,793,27768⟩,532875289296896,4792991160379⟩,22,2,1,256967,31⟩
theorem cover42 : PhysicalWindow.Cover (PhysicalWindow.Triangular src42) 2587 2490 [2491, 2497, 2514, 2561, 2587] := triangleCover (by decide +kernel)
def src43 : Request := ⟨⟨⟨2600,3627,819,31694⟩,546063062138880,4910333421859⟩,32,2,1,256967,33⟩
theorem cover43 : PhysicalWindow.Cover (PhysicalWindow.Triangular src43) 2587 2490 [2491, 2497, 2514, 2561, 2587] := triangleCover (by decide +kernel)
def src44 : Request := ⟨⟨⟨2800,3906,882,28077⟩,681932636815360,6603573924229⟩,32,2,1,256967,33⟩
theorem cover44 : PhysicalWindow.Cover (PhysicalWindow.Triangular src44) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src45 : Request := ⟨⟨⟨2000,2790,630,25043⟩,248682526801920,1720419448636⟩,32,2,1,256967,37⟩
theorem cover45 : PhysicalWindow.Cover (PhysicalWindow.Triangular src45) 2587 2490 [2493, 2504, 2535, 2587] := triangleCover (by decide +kernel)
def src46 : Request := ⟨⟨⟨2800,3906,882,27046⟩,681932636815360,6603573924229⟩,45,2,1,256967,37⟩
theorem cover46 : PhysicalWindow.Cover (PhysicalWindow.Triangular src46) 2587 2490 [2491, 2497, 2513, 2558, 2587] := triangleCover (by decide +kernel)
def src47 : Request := ⟨⟨⟨2600,3627,775,31694⟩,523640687820800,4703759984781⟩,45,2,1,256967,39⟩
theorem cover47 : PhysicalWindow.Cover (PhysicalWindow.Triangular src47) 2587 2490 [2493, 2504, 2536, 2587] := triangleCover (by decide +kernel)
def src48 : Request := ⟨⟨⟨2600,3627,819,23874⟩,546063062138880,4910333421859⟩,45,2,1,256967,39⟩
theorem cover48 : PhysicalWindow.Cover (PhysicalWindow.Triangular src48) 2587 2490 [2491, 2497, 2514, 2561, 2587] := triangleCover (by decide +kernel)
def src49 : Request := ⟨⟨⟨2300,3208,702,25043⟩,369170633195520,2933547980091⟩,45,2,1,256967,41⟩
theorem cover49 : PhysicalWindow.Cover (PhysicalWindow.Triangular src49) 2587 2490 [2503, 2543, 2587] := triangleCover (by decide +kernel)
def src50 : Request := ⟨⟨⟨2300,3208,724,21939⟩,377903408742400,3004743122568⟩,45,2,1,256967,41⟩
theorem cover50 : PhysicalWindow.Cover (PhysicalWindow.Triangular src50) 2587 2490 [2491, 2497, 2514, 2562, 2587] := triangleCover (by decide +kernel)
def src51 : Request := ⟨⟨⟨2000,2789,630,22261⟩,248682526801920,1718433691636⟩,45,2,1,256967,43⟩
theorem cover51 : PhysicalWindow.Cover (PhysicalWindow.Triangular src51) 2587 2490 [2492, 2500, 2523, 2587] := triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0880

-- Source: Research6969.TerminalAuxBanks
section Z6969Source0881
set_option autoImplicit true
namespace Research6969.TerminalAuxBanks
abbrev bank0 (u : ℕ) : P1_7.Bank := ⟨⟨720,1001,215,u⟩,11188961280000,27567674131⟩
abbrev bank1 (u : ℕ) : P1_7.Bank := ⟨⟨1000,1391,298,u⟩,29875017875456,102347572200⟩
abbrev bank2 (u : ℕ) : P1_7.Bank := ⟨⟨1000,1391,305,u⟩,30406634373120,104212783664⟩
abbrev bank3 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1669,366,u⟩,52501327642624,215795999824⟩
abbrev bank4 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1670,378,u⟩,53798525730816,221692026804⟩
abbrev bank5 (u : ℕ) : P1_7.Bank := ⟨⟨1450,2018,432,u⟩,90926432911360,452250342305⟩
abbrev bank6 (u : ℕ) : P1_7.Bank := ⟨⟨1450,2020,442,u⟩,92522927882240,461852681878⟩
abbrev bank7 (u : ℕ) : P1_7.Bank := ⟨⟨1450,2020,457,u⟩,94890063298560,473974537987⟩
abbrev bank8 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2435,522,u⟩,159899889172480,959076692411⟩
abbrev bank9 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2437,551,u⟩,166595992223744,1002904994165⟩
abbrev bank10 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2438,534,u⟩,162688810352640,980085107193⟩
abbrev bank11 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2438,551,u⟩,166595992223744,1004231319985⟩
abbrev bank12 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2439,551,u⟩,166595992223744,1005558840057⟩
abbrev bank13 (u : ℕ) : P1_7.Bank := ⟨⟨1750,2440,534,u⟩,162688810352640,982675143308⟩
abbrev bank14 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2782,596,u⟩,238428431581184,1632591172707⟩
abbrev bank15 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2782,610,u⟩,242679148707840,1662397981334⟩
abbrev bank16 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2784,610,u⟩,242679148707840,1666247886835⟩
abbrev bank17 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2787,610,u⟩,242679148707840,1672034111214⟩
abbrev bank18 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2787,630,u⟩,248682526801920,1714466862180⟩
abbrev bank19 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2788,630,u⟩,248682526801920,1716449496361⟩
abbrev bank20 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2789,610,u⟩,242679148707840,1675899178680⟩
abbrev bank21 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2789,630,u⟩,248682526801920,1718433691636⟩
abbrev bank22 (u : ℕ) : P1_7.Bank := ⟨⟨2000,2790,630,u⟩,248682526801920,1720419448636⟩
abbrev bank23 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3201,702,u⟩,369170633195520,2912992731804⟩
abbrev bank24 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3203,702,u⟩,369170633195520,2918855628076⟩
abbrev bank25 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3203,724,u⟩,377903408742400,2989680899568⟩
abbrev bank26 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3204,702,u⟩,369170633195520,2921790084349⟩
abbrev bank27 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3204,724,u⟩,377903408742400,2992689220368⟩
abbrev bank28 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3206,702,u⟩,369170633195520,2927665016684⟩
abbrev bank29 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3206,724,u⟩,377903408742400,2998712046218⟩
abbrev bank30 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3207,685,u⟩,362345092874240,2875125099115⟩
abbrev bank31 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3207,702,u⟩,369170633195520,2930605494152⟩
abbrev bank32 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3207,724,u⟩,377903408742400,3001726552718⟩
abbrev bank33 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3208,702,u⟩,369170633195520,2933547980091⟩
abbrev bank34 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3208,724,u⟩,377903408742400,3004743122568⟩
abbrev bank35 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3209,685,u⟩,362345092874240,2880896350916⟩
abbrev bank36 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3209,702,u⟩,369170633195520,2936492475204⟩
abbrev bank37 (u : ℕ) : P1_7.Bank := ⟨⟨2300,3209,724,u⟩,377903408742400,3007761756493⟩
abbrev bank38 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3620,775,u⟩,523640687820800,4674619806217⟩
abbrev bank39 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3623,775,u⟩,523640687820800,4687093383477⟩
abbrev bank40 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3623,793,u⟩,532875289296896,4771760428124⟩
abbrev bank41 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3624,754,u⟩,512754163384320,4591524798476⟩
abbrev bank42 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3624,775,u⟩,523640687820800,4691256264577⟩
abbrev bank43 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3624,793,u⟩,532875289296896,4776001446129⟩
abbrev bank44 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3624,819,u⟩,546063062138880,4897259437389⟩
abbrev bank45 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3625,775,u⟩,523640687820800,4695421657977⟩
abbrev bank46 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3625,793,u⟩,532875289296896,4780245027563⟩
abbrev bank47 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3626,775,u⟩,523640687820800,4699589564453⟩
abbrev bank48 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3626,793,u⟩,532875289296896,4784491173220⟩
abbrev bank49 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3627,754,u⟩,512754163384320,4603752129931⟩
abbrev bank50 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3627,775,u⟩,523640687820800,4703759984781⟩
abbrev bank51 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3627,793,u⟩,532875289296896,4788739883894⟩
abbrev bank52 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3628,775,u⟩,523640687820800,4707932919737⟩
abbrev bank53 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3628,793,u⟩,532875289296896,4792991160379⟩
abbrev bank54 (u : ℕ) : P1_7.Bank := ⟨⟨2600,3628,819,u⟩,546063062138880,4914696693929⟩
abbrev bank55 (u : ℕ) : P1_7.Bank := ⟨⟨2730,3798,830,u⟩,615323551662080,5755034811151⟩
abbrev bank56 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3896,812,u⟩,640331821875200,6140432144913⟩
abbrev bank57 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3896,854,u⟩,665461916958720,6387110095257⟩
abbrev bank58 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3896,882,u⟩,681932636815360,6549254417644⟩
abbrev bank59 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3901,854,u⟩,665461916958720,6413535689982⟩
abbrev bank60 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3901,882,u⟩,681932636815360,6576375970149⟩
abbrev bank61 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3902,834,u⟩,653560508579840,6301295063987⟩
abbrev bank62 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3902,854,u⟩,665461916958720,6418829718882⟩
abbrev bank63 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3902,882,u⟩,681932636815360,6581809445307⟩
abbrev bank64 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3903,854,u⟩,665461916958720,6424126719762⟩
abbrev bank65 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3903,882,u⟩,681932636815360,6587245977411⟩
abbrev bank66 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3905,854,u⟩,665461916958720,6434729640882⟩
abbrev bank67 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3905,882,u⟩,681932636815360,6598128215989⟩
abbrev bank68 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3906,834,u⟩,653560508579840,6322097677837⟩
abbrev bank69 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3906,854,u⟩,665461916958720,6440035562832⟩
abbrev bank70 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3906,882,u⟩,681932636815360,6603573924229⟩
abbrev bank71 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3907,834,u⟩,653560508579840,6327305614587⟩
abbrev bank72 (u : ℕ) : P1_7.Bank := ⟨⟨2800,3907,854,u⟩,665461916958720,6445344460182⟩
abbrev bank73 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4175,870,u⟩,787488727367680,8095188217725⟩
abbrev bank74 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4175,894,u⟩,804053213511680,8269353083383⟩
abbrev bank75 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4178,894,u⟩,804053213511680,8288484232853⟩
abbrev bank76 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4180,894,u⟩,804053213511680,8301255031708⟩
abbrev bank77 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4183,894,u⟩,804053213511680,8320436296703⟩
abbrev bank78 (u : ℕ) : P1_7.Bank := ⟨⟨3000,4184,894,u⟩,804053213511680,8326836739738⟩
end Research6969.TerminalAuxBanks
end Z6969Source0881

-- Source: Research6969.TerminalRanks0To3
section Z6969Source0882
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks0To3
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment1001_215 : P1_7_1.groupedPoleMoment 1001 215 ≤ 27567674131 :=
  _root_.PoleAffine6970.certified 1001 215 27567674131 (by decide) (by decide +kernel)

theorem moment1391_298 : P1_7_1.groupedPoleMoment 1391 298 ≤ 102347572200 :=
  _root_.PoleAffine6970.certified 1391 298 102347572200 (by decide) (by decide +kernel)

theorem moment1391_305 : P1_7_1.groupedPoleMoment 1391 305 ≤ 104212783664 :=
  _root_.PoleAffine6970.certified 1391 305 104212783664 (by decide) (by decide +kernel)

theorem moment1669_366 : P1_7_1.groupedPoleMoment 1669 366 ≤ 215795999824 :=
  _root_.PoleAffine6970.certified 1669 366 215795999824 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks0To3

namespace Research6969.PackedRanks.TerminalRanks0To3
open Research6969.TerminalAuxBanks
theorem rank0 (u:ℕ) : P3_7_1.BankOK (bank0 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank0 u).shape (by change 2*215≤720;decide) (by change 720+215≤1001+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (720-2*215) 215=6*11188961280000:=by decide
  change 6*P1_7_1.nodeRows (bank0 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank0 u).shape=262144*P1_7_1_2.sixPerNode (720-2*215) 215 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank0 u).shape=11188961280000; omega, moment1001_215,by change 1001<K1.p;decide⟩
theorem rank1 (u:ℕ) : P3_7_1.BankOK (bank1 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank1 u).shape (by change 2*298≤1000;decide) (by change 1000+298≤1391+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (1000-2*298) 298=6*29875017875456:=by decide
  change 6*P1_7_1.nodeRows (bank1 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank1 u).shape=262144*P1_7_1_2.sixPerNode (1000-2*298) 298 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank1 u).shape=29875017875456; omega, moment1391_298,by change 1391<K1.p;decide⟩
theorem rank2 (u:ℕ) : P3_7_1.BankOK (bank2 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank2 u).shape (by change 2*305≤1000;decide) (by change 1000+305≤1391+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (1000-2*305) 305=6*30406634373120:=by decide
  change 6*P1_7_1.nodeRows (bank2 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank2 u).shape=262144*P1_7_1_2.sixPerNode (1000-2*305) 305 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank2 u).shape=30406634373120; omega, moment1391_305,by change 1391<K1.p;decide⟩
theorem rank3 (u:ℕ) : P3_7_1.BankOK (bank3 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank3 u).shape (by change 2*366≤1200;decide) (by change 1200+366≤1669+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (1200-2*366) 366=6*52501327642624:=by decide
  change 6*P1_7_1.nodeRows (bank3 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank3 u).shape=262144*P1_7_1_2.sixPerNode (1200-2*366) 366 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank3 u).shape=52501327642624; omega, moment1669_366,by change 1669<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks0To3
end Z6969Source0882

-- Source: Research6969.TerminalRanks16To19
section Z6969Source0883
set_option autoImplicit true
namespace Research6969.PackedRanks.TerminalRanks16To19
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment2784_610 : P1_7_1.groupedPoleMoment 2784 610 ≤ 1666247886835 :=
  _root_.PoleAffine6970.certified 2784 610 1666247886835 (by decide) (by decide +kernel)

theorem moment2787_610 : P1_7_1.groupedPoleMoment 2787 610 ≤ 1672034111214 :=
  _root_.PoleAffine6970.certified 2787 610 1672034111214 (by decide) (by decide +kernel)

theorem moment2787_630 : P1_7_1.groupedPoleMoment 2787 630 ≤ 1714466862180 :=
  _root_.PoleAffine6970.certified 2787 630 1714466862180 (by decide) (by decide +kernel)

theorem moment2788_630 : P1_7_1.groupedPoleMoment 2788 630 ≤ 1716449496361 :=
  _root_.PoleAffine6970.certified 2788 630 1716449496361 (by decide) (by decide +kernel)

end Research6969.PackedRanks.TerminalRanks16To19

namespace Research6969.PackedRanks.TerminalRanks16To19
open Research6969.TerminalAuxBanks
theorem rank16 (u:ℕ) : P3_7_1.BankOK (bank16 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank16 u).shape (by change 2*610≤2000;decide) (by change 2000+610≤2784+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*610) 610=6*242679148707840:=by decide
  change 6*P1_7_1.nodeRows (bank16 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank16 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*610) 610 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank16 u).shape=242679148707840; omega, moment2784_610,by change 2784<K1.p;decide⟩
theorem rank17 (u:ℕ) : P3_7_1.BankOK (bank17 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank17 u).shape (by change 2*610≤2000;decide) (by change 2000+610≤2787+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*610) 610=6*242679148707840:=by decide
  change 6*P1_7_1.nodeRows (bank17 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank17 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*610) 610 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank17 u).shape=242679148707840; omega, moment2787_610,by change 2787<K1.p;decide⟩
theorem rank18 (u:ℕ) : P3_7_1.BankOK (bank18 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank18 u).shape (by change 2*630≤2000;decide) (by change 2000+630≤2787+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*630) 630=6*248682526801920:=by decide
  change 6*P1_7_1.nodeRows (bank18 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank18 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*630) 630 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank18 u).shape=248682526801920; omega, moment2787_630,by change 2787<K1.p;decide⟩
theorem rank19 (u:ℕ) : P3_7_1.BankOK (bank19 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank19 u).shape (by change 2*630≤2000;decide) (by change 2000+630≤2788+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (2000-2*630) 630=6*248682526801920:=by decide
  change 6*P1_7_1.nodeRows (bank19 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank19 u).shape=262144*P1_7_1_2.sixPerNode (2000-2*630) 630 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank19 u).shape=248682526801920; omega, moment2788_630,by change 2788<K1.p;decide⟩
end Research6969.PackedRanks.TerminalRanks16To19
end Z6969Source0883

end Merged_Z6969Pack0642

end

-- merged module: Z6969PoleFast
section
set_option Elab.async true
set_option autoImplicit false

/-! Kernel-fast evaluation of the `PoleAffine6970.budget` tail sum (explicit `Nat.*` constants). -/

namespace ZPoleFast
open PoleAffine6970
open Research6969.PhysicalWindow.Fast (mn mn_eq lp nat_div_eq)

def tailTermF (B J e : ℕ) : ℕ :=
  Nat.div
    (Nat.sub
      (Nat.add (Nat.mul (Nat.mul 2 (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))))
          (Nat.sub B (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1)
            (mn (Nat.add J 1) e))))
        (Nat.mul (Nat.mul (mn (Nat.add J 1) e)
            (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1) (mn (Nat.add J 1) e)))
          (Nat.add (Nat.div (Nat.sub (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) 1) (mn (Nat.add J 1) e)) 1)))
      (Nat.mul (Nat.mul (Nat.div (Nat.add e 1) 2) (Nat.sub (Nat.add e 1) (Nat.div (Nat.add e 1) 2))) (Nat.sub e 1)))
    2

theorem tailTermF_eq (B J e : ℕ) : tailTermF B J e = tailTerm B J e := by
  unfold tailTermF tailTerm
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq]

def tailSumF (B J n : ℕ) : ℕ := lp (fun i => tailTermF B J (Nat.add i 1)) n

theorem tailSumF_eq (B J n : ℕ) : tailSumF B J n = tailSum B J n := by
  unfold tailSumF
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (lp _ n) _ = tailSum B J n + tailTerm B J (n+1)
    rw [ih, ← tailTermF_eq]; rfl

theorem certified_of_fast (B J total : ℕ) (shape : 2*J ≤ B)
    (h : Nat.ble (Nat.add (chargePrefix (B+1) (J+1) (B-J+1)) (tailSumF B J (Nat.mul 2 J))) total = true) :
    P1_7_1.groupedPoleMoment B J ≤ total := by
  apply PoleAffine6970.certified B J total shape
  unfold budget
  have := Nat.ble_eq.mp h
  rwa [tailSumF_eq, Nat.mul_eq] at this

end ZPoleFast

end

-- merged module: Z6969CoverFast
section
set_option Elab.async true
set_option autoImplicit false
set_option maxRecDepth 30000

namespace ZCover
open Research6969.PhysicalWindow.Fast

/-- the two stage-independent parts of `volA` for stop ≥ 1, in factored form -/
def lastF (stop B w : ℕ) : ℕ := mnA B (Nat.div (Nat.sub stop 1) w)

theorem mnA_eq' (x y : ℕ) : mnA x y = min x y := (mnA_eq x y).trans (mn_eq x y)

theorem lastF_eq (stop B w : ℕ) : lastF stop B w = min B ((stop - 1) / w) := by
  unfold lastF; simp only [mnA_eq', Nat.sub_eq, nat_div_eq]

/-- factor identity: truncated difference distributes over a common factor -/
theorem mul_sub_fac (a x y u v : ℕ) (h1 : a * x = u) (h2 : a * y = v) : a * (x - y) = u - v := by
  subst h1 h2; exact Nat.mul_sub_left_distrib a x y

theorem T1_fac (s n w : ℕ) :
    (3 * s * (n + 1) * (n + 2) + n * (n + 1) * (n + 2)) - 2 * w * (n * (n + 1) * (n + 2)) =
      (n + 1) * (n + 2) * ((3 * s + n) - 2 * w * n) := by
  symm
  apply mul_sub_fac <;> ring

theorem T2_fac (s J r w l n : ℕ) :
    r * (2 * s * (J + 1) + J * (J + 1)) - w * (J + 1) * (l + n + 1) * r =
      (r * (J + 1)) * ((2 * s + J) - w * (l + n + 1)) := by
  symm
  apply mul_sub_fac <;> ring


def lenF (stop J w last : ℕ) : ℕ := Nat.sub (mnA (Nat.add last 1) J) (Nat.sub (Nat.mul w (Nat.add last 1)) stop)

def t3F (stop B J w last : ℕ) : ℕ :=
  Nat.mul (Nat.sub 1 (Nat.sub (Nat.add last 1) B))
    (Nat.div (Nat.mul (lenF stop J w last) (Nat.add (lenF stop J w last) 1)) 2)

theorem volA_parts (s B J w : ℕ) (hs : 1 ≤ s) :
    volA s B J w =
      ((min (lastF s B w) J + 1) * (min (lastF s B w) J + 2) *
          ((3 * s + min (lastF s B w) J) - 2 * w * min (lastF s B w) J)) / 6 +
      (((lastF s B w - min (lastF s B w) J) * (J + 1)) *
          ((2 * s + J) - w * (lastF s B w + min (lastF s B w) J + 1))) / 2 +
      t3F s B J w (lastF s B w) := by
  unfold volA t3F lenF
  have h1 : Nat.sub 1 (Nat.sub 1 s) = 1 := by simp only [Nat.sub_eq]; omega
  show Nat.mul (Nat.sub 1 (Nat.sub 1 s)) _ = _
  rw [h1]
  simp only [lastF, mnA_eq', Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.one_mul]
  generalize min B ((s - 1) / w) = L
  rw [T1_fac s (min L J) w, T2_fac s J (L - min L J) w L (min L J)]


def closedD (stop d B J w L : ℕ) : ℕ :=
  Nat.sub
    (Nat.add
      (Nat.add (Nat.mul d (Nat.div (Nat.mul (Nat.add (mnA L J) 1) (Nat.add (mnA L J) 2)) 2))
        (Nat.mul (Nat.mul (Nat.sub L (mnA L J)) (Nat.add J 1)) d))
      (t3F stop B J w L))
    (t3F (Nat.sub stop d) B J w L)

theorem lastF_mul_le (s B w : ℕ) (hw : 0 < w) : w * lastF s B w ≤ s - 1 := by
  rw [lastF_eq]
  have h1 : min B ((s - 1) / w) ≤ (s - 1) / w := Nat.min_le_right _ _
  have h2 : w * ((s - 1) / w) ≤ s - 1 := Nat.mul_div_le (s - 1) w
  exact (Nat.mul_le_mul_left w h1).trans h2

theorem closedD_eq (s d B J w L : ℕ) (hw : 0 < w) (hd : d < s) (hL : lastF s B w = L)
    (hL2 : lastF (s - d) B w = L) :
    closedD s d B J w L = volA s B J w - volA (s - d) B J w := by
  have pa := volA_parts s B J w (by omega)
  have pb := volA_parts (s - d) B J w (by omega)
  rw [hL] at pa
  rw [hL2] at pb
  have hwL : w * L ≤ s - d - 1 := by rw [← hL2]; exact lastF_mul_le _ _ _ hw
  have hn : min L J ≤ L := Nat.min_le_left _ _
  have hwn : w * min L J ≤ w * L := Nat.mul_le_mul_left w hn
  -- t = triangular number
  obtain ⟨t, ht⟩ : ∃ t, (min L J + 1) * (min L J + 2) = 2 * t := by
    have : Even ((min L J + 1) * (min L J + 1 + 1)) := Nat.even_mul_succ_self _
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by rw [show min L J + 2 = min L J + 1 + 1 by omega]; omega⟩
  unfold closedD
  rw [pa, pb]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mnA_eq']
  have hs : s = (s - d) + d := by omega
  have hdiv : (2 * t) / 2 = t := by omega
  have hmul_assoc : 2 * w * min L J = 2 * (w * min L J) := Nat.mul_assoc 2 w _
  have H1 : 2 * w * min L J ≤ 3 * (s - d) + min L J := by rw [hmul_assoc]; omega
  have hX : 3 * s + min L J - 2 * w * min L J = (3 * (s - d) + min L J - 2 * w * min L J) + 3 * d := by omega
  have key1 : (min L J + 1) * (min L J + 2) * (3 * s + min L J - 2 * w * min L J) / 6 =
      (min L J + 1) * (min L J + 2) * (3 * (s - d) + min L J - 2 * w * min L J) / 6 + d * t := by
    rw [hX, ht]
    have : 2 * t * ((3 * (s - d) + min L J - 2 * w * min L J) + 3 * d) =
        2 * t * (3 * (s - d) + min L J - 2 * w * min L J) + 6 * (t * d) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 6)]
    rw [Nat.mul_comm d t]
  have key2 : (L - min L J) * (J + 1) * (2 * s + J - w * (L + min L J + 1)) / 2 =
      (L - min L J) * (J + 1) * (2 * (s - d) + J - w * (L + min L J + 1)) / 2 + (L - min L J) * (J + 1) * d := by
    by_cases hr : L - min L J = 0
    · rw [hr]; simp
    · have hJL : J < L := by
        by_contra hcon
        have : min L J = L := Nat.min_eq_left (by omega)
        omega
      have hmin : min L J = J := Nat.min_eq_right (by omega)
      have hw1 : w * (J + 1) ≤ w * L := Nat.mul_le_mul_left w (by omega)
      have hexp : w * (L + J + 1) = w * L + w * (J + 1) := by ring
      have H2 : w * (L + min L J + 1) ≤ 2 * (s - d) + J := by
        rw [hmin, hexp]; omega
      have hZ : 2 * s + J - w * (L + min L J + 1) = (2 * (s - d) + J - w * (L + min L J + 1)) + 2 * d := by omega
      rw [hZ]
      have : (L - min L J) * (J + 1) * ((2 * (s - d) + J - w * (L + min L J + 1)) + 2 * d) =
          (L - min L J) * (J + 1) * (2 * (s - d) + J - w * (L + min L J + 1)) + 2 * ((L - min L J) * (J + 1) * d) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  rw [ht] at key1 ⊢
  rw [hdiv]
  omega


def dvF (stop d B J w : ℕ) : ℕ :=
  cond (Nat.blt d stop)
    (cond (Nat.beq (lastF stop B w) (lastF (Nat.sub stop d) B w))
      (closedD stop d B J w (lastF stop B w))
      (Nat.sub (volA stop B J w) (volA (Nat.sub stop d) B J w)))
    (Nat.sub (volA stop B J w) (volA (Nat.sub stop d) B J w))

theorem dvF_eq (stop d B J w : ℕ) (hw : 0 < w) :
    dvF stop d B J w = Nat.sub (volA stop B J w) (volA (Nat.sub stop d) B J w) := by
  unfold dvF
  by_cases h1 : d < stop
  · have e1 : Nat.blt d stop = true := Nat.blt_eq.mpr h1
    rw [e1]
    by_cases h2 : lastF stop B w = lastF (Nat.sub stop d) B w
    · have e2 : Nat.beq (lastF stop B w) (lastF (Nat.sub stop d) B w) = true := Nat.beq_eq.mpr h2 |> fun h => by simpa using h
      rw [e2]
      exact closedD_eq stop d B J w _ hw h1 rfl (by simpa [Nat.sub_eq] using h2.symm)
    · have e2 : Nat.beq (lastF stop B w) (lastF (Nat.sub stop d) B w) = false := by
        simpa [Bool.eq_false_iff, Nat.beq_eq] using h2
      rw [e2]; rfl
  · have e1 : Nat.blt d stop = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h1
    rw [e1]; rfl

def termD (U seed B J lo hi a b wt c w k : ℕ) : ℕ :=
  Nat.mul
    (dvF (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt)) (Nat.mul 2 hi)
      (Nat.sub B (Nat.mul (Nat.add k 1) a)) (Nat.sub J (Nat.mul (Nat.add k 1) b)) w)
    (triF (Nat.sub U (Nat.mul (Nat.add k 1) seed)))

theorem termD_eq (U seed B J lo hi a b wt c w k : ℕ) (hw : 0 < w) :
    termD U seed B J lo hi a b wt c w k = termB U seed B J lo hi a b wt c w k := by
  unfold termD termB
  simp only [dvF_eq _ _ _ _ _ hw]

def TFD (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (lp (termD U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope)))
    (Nat.mul (triF U)
      (volA (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

theorem TFD_eq (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) (hw : hi < 131071) :
    TFD m B J U rows pole reserve jet slope weight seed lo hi =
      TFB m B J U rows pole reserve jet slope weight seed lo hi := by
  unfold TFD TFB
  have : termD U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi) =
      termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m 179662) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi) :=
    funext fun k => termD_eq _ _ _ _ _ _ _ _ _ _ _ k (by simp only [Nat.sub_eq]; omega)
  rw [this]


open Research6969.PhysicalWindow in
theorem triangular_of_fastD (b : Request) (lo hi : ℕ) (hh : hi < 131071)
    (h : TFD b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Triangular b lo hi := by
  rw [TFD_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hh] at h
  exact triangular_of_fast b lo hi h

open Research6969.PhysicalWindow in
def triCheckD (b : Request) (lo hi : ℕ) : Bool :=
  TFD b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

open Research6969.PhysicalWindow in
theorem check_congr (t1 t2 : ℕ → ℕ → Bool) (last : ℕ) (h : ∀ lo hi, hi ≤ last → t1 lo hi = t2 lo hi)
    (ends : List ℕ) : ∀ first, Compact.check t1 last first ends = Compact.check t2 last first ends := by
  induction ends with
  | nil => intro first; rfl
  | cons hi ends ih =>
    intro first
    simp only [Compact.check]
    by_cases hc : first ≤ hi ∧ hi ≤ last
    · rw [h first hi hc.2, ih]
    · simp [hc]

open Research6969.PhysicalWindow in
theorem triangleCover2 {b : Request} {last first : ℕ} {ends : List ℕ} (hl : last < 131071)
    (h : Compact.check (triCheckD b) last first ends = true) : Cover (Triangular b) last first ends := by
  have e := check_congr (triCheckD b) (Compact.triCheck b) last (fun lo hi hh => by
    unfold triCheckD Compact.triCheck
    exact TFD_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)) ends first
  rw [e] at h
  exact Compact.triangleCover h

end ZCover

end
