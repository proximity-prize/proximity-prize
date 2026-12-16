import ProximityPrize.SubmissionLower.Oct86Cover
/- Adapted from gunjoh001 submission 8991a39f, Apache-2.0,
Oct86Base, Oct86Cover and Z6969Pack0642 for 179526 179526. -/
namespace Gate6990
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open Oct86 Research6969.PhysicalWindow Research6969.PhysicalWindow.Fast
open Research6966.HelperWindowIntervals Research6966.HelperWindowPrefix
def boundG90 (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m 179526) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit
theorem boundG90_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    boundG90 sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s 179526 reserve lo hi a b wt limit slots := by
  unfold boundG90 Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq]
def Check90 (b:Request) (x y lo hi:ℕ) : Prop :=
  area3 b.shape.U x y * b.bank.nodeRows + hi*(x+y+2)*b.bank.poleMoment +
    bound b.shape 179526 b.reserve lo hi b.jet b.slope b.weight (b.limit b.shape.U)
      (short b.shape.U x y b.seed) <
  area3 b.shape.U x y * volume (cutoff b.shape 179526 hi b.reserve) b.shape.B b.shape.J (131071-lo)
def evalF90 (r:Request) (x y lo hi:ℕ) : Bool :=
  let u := r.shape.U
  let s := areaF u x y
  Nat.blt
    (Nat.add (Nat.add (Nat.mul s r.bank.nodeRows) (Nat.mul (Nat.mul hi (Nat.add (Nat.add x y) 2)) r.bank.poleMoment))
       (boundG90 (shortF u x y r.seed) r.shape.m r.shape.B r.shape.J r.reserve lo hi r.jet r.slope r.weight
         (limF r.shape.J u r.seed)))
    (Nat.mul s (volF (Nat.sub (Nat.mul r.shape.m 179526) (Nat.mul (Nat.mul 2 hi) r.reserve))
         r.shape.B r.shape.J (Nat.sub 131071 lo)))

def test90 (r:Request) (x y last:ℕ) : ℕ → List ℕ → Bool
  | lo, [] => Nat.beq lo (Nat.add last 1)
  | lo, hi::ends => Nat.ble lo hi && Nat.ble hi last && evalF90 r x y lo hi &&
      test90 r x y last (Nat.add hi 1) ends

theorem eval_ok90 (r:Request) (x y lo hi:ℕ) (h:evalF90 r x y lo hi = true) : Check90 r x y lo hi := by
  unfold evalF90 at h
  dsimp only at h
  rw [Nat.blt_eq, Nat.add_eq, Nat.mul_eq, limF_eq r.shape,
    boundG90_eq r.shape _ _ (fun j => short_eq _ _ _ _ (j+1)), volF_eq] at h
  exact h

theorem cover90 {r:Request} {x y last first:ℕ} {ends:List ℕ}
    (h:test90 r x y last first ends = true) : Cover (Check90 r x y) last first ends := by
  induction ends generalizing first with
  | nil => simpa [test90,Nat.beq_eq,Cover] using h
  | cons hi ends ih =>
    simp only [test90,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,eval_ok90 r x y first hi h.1.2,ih h.2⟩

def ask (U a b d : ℕ) : Request :=
  ⟨⟨⟨455,632,139,U⟩,2883935272960,4483689134⟩,0,a,b,128451*a,d⟩
theorem cert0 : Cover (Check90 (ask 13776 1 1 130) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2414,2450,2454,2494,2544,2570,2584,2619] := cover90 (by decide +kernel)
theorem cert1 : Cover (Check90 (ask 13776 7 1 80) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] := cover90 (by decide +kernel)
theorem cert2 : Cover (Check90 (ask 13776 8 1 1) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2410,2450,2513,2570,2619] := cover90 (by decide +kernel)
theorem cert3 : Cover (Check90 (ask 13776 2 2 30) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2410,2450,2513,2570,2619] := cover90 (by decide +kernel)
theorem cert4 : Cover (Check90 (ask 13776 4 2 1) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2424,2450,2570,2593,2619] := cover90 (by decide +kernel)
theorem cert5 : Cover (Check90 (ask 13776 3 3 1) 9741 9741) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] := cover90 (by decide +kernel)

theorem split_caps (a b d : ℕ) (ba : b ≤ a) (bp : 1 ≤ b) (dp : 1 ≤ d) :
    (1 ≤ a ∧ 1 ≤ b ∧ 130 ≤ d) ∨ (7 ≤ a ∧ 1 ≤ b ∧ 80 ≤ d) ∨
    (8 ≤ a ∧ 1 ≤ b ∧ 1 ≤ d) ∨ (2 ≤ a ∧ 2 ≤ b ∧ 30 ≤ d) ∨
    (4 ≤ a ∧ 2 ≤ b ∧ 1 ≤ d) ∨ (3 ≤ a ∧ 3 ≤ b ∧ 1 ≤ d) ∨
    (139*a+493*b ≤ 1466 ∧ 139*d+20734*b ≤ 45499 ∧ 632*d+20734*a ≤ 205932) := by
  omega
end Gate6990
