import ProximityPrize.SubmissionLower.Band2351_ZPack0642

set_option Elab.async false

namespace B2351

set_option Elab.async false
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

end B2351
