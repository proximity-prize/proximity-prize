import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-!
Pure-`Nat` piecewise degree-5 Faulhaber exact evaluator for `compressedPhase`
(`Lower6960.RescueSource.fastPhase` and `Research6966.FarSourceArithmetic.fastPhase`).
Replaces O(J) `Int`-based `layerWidth` / `volume` loops with O(#pieces) exact degree-5
polynomial sums in `ZNat := ℕ × ℕ` (pure `Nat` arithmetic only), with a pure-`Nat`
`volN` single-point fallback for boundary points (`T < H` or `U < H`).
-/

namespace Opt6972MidPhase

open Finset
open K1_14 (Shape slots)
open Lower6960.HelperSource (phaseLayer compressedPhase)

/-! ### 1. Pure-`Nat` Signed Integer Pairs (`ZNat`) and Polynomials -/

abbrev ZNat := ℕ × ℕ

def zVal (x : ZNat) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)

def zNat (n : ℕ) : ZNat := (n, 0)
def zNeg (x : ZNat) : ZNat := (x.2, x.1)
def zAdd (a b : ZNat) : ZNat := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def zSub (a b : ZNat) : ZNat := (Nat.add a.1 b.2, Nat.add a.2 b.1)
def zMul (a b : ZNat) : ZNat :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
def zScale (k : ℕ) (a : ZNat) : ZNat := (Nat.mul k a.1, Nat.mul k a.2)

private theorem zNat_val (n : ℕ) : zVal (zNat n) = (n : ℤ) := by
  unfold zVal zNat; simp
private theorem zNeg_val (x : ZNat) : zVal (zNeg x) = -zVal x := by
  unfold zVal zNeg; ring
private theorem zAdd_val (a b : ZNat) : zVal (zAdd a b) = zVal a + zVal b := by
  unfold zVal zAdd; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem zSub_val (a b : ZNat) : zVal (zSub a b) = zVal a - zVal b := by
  unfold zVal zSub; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem zMul_val (a b : ZNat) : zVal (zMul a b) = zVal a * zVal b := by
  unfold zVal zMul; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
private theorem zScale_val (k : ℕ) (a : ZNat) : zVal (zScale k a) = (k : ℤ) * zVal a := by
  unfold zVal zScale; simp only [Nat.mul_eq, Nat.cast_mul]; ring

/-- Pure-`Nat` Faulhaber prefix sums `(∑ k^0, ..., ∑ k^5)` for `k ∈ [0, N)`. -/
def faulhaber6 (N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  cond (Nat.beq N 0) (0, 0, 0, 0, 0, 0)
    (let m := Nat.sub N 1
     let mn := Nat.mul m N
     let m21 := Nat.add (Nat.mul 2 m) 1
     let s1 := Nat.div mn 2
     let s2 := Nat.div (Nat.mul mn m21) 6
     let s3 := Nat.mul s1 s1
     let m2 := Nat.mul m m
     let s4 := Nat.div (Nat.mul (Nat.mul mn m21) (Nat.sub (Nat.add (Nat.mul 3 m2) (Nat.mul 3 m)) 1)) 30
     let s5 := Nat.div (Nat.mul (Nat.mul mn mn) (Nat.sub (Nat.add (Nat.mul 2 m2) (Nat.mul 2 m)) 1)) 12
     (N, s1, s2, s3, s4, s5))

private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem faulhaber6_eq (N : ℕ) :
    let f := faulhaber6 N
    f.1 = ∑ k ∈ range N, 1 ∧
    f.2.1 = ∑ k ∈ range N, k ∧
    f.2.2.1 = ∑ k ∈ range N, k ^ 2 ∧
    f.2.2.2.1 = ∑ k ∈ range N, k ^ 3 ∧
    f.2.2.2.2.1 = ∑ k ∈ range N, k ^ 4 ∧
    f.2.2.2.2.2 = ∑ k ∈ range N, k ^ 5 := by
  induction N with
  | zero => simp [faulhaber6]
  | succ n ih =>
    cases n with
    | zero =>
      simp [faulhaber6]
      decide
    | succ m =>
      have hf : faulhaber6 (m + 2) =
          (m + 2,
           (m + 1) * (m + 2) / 2,
           (m + 1) * (m + 2) * (2 * (m + 1) + 1) / 6,
           ((m + 1) * (m + 2) / 2) * ((m + 1) * (m + 2) / 2),
           (m + 1) * (m + 2) * (2 * (m + 1) + 1) * (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) / 30,
           ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) * (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) / 12) := by
        unfold faulhaber6
        simp [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      have hfm : faulhaber6 (m + 1) =
          (m + 1,
           m * (m + 1) / 2,
           m * (m + 1) * (2 * m + 1) / 6,
           (m * (m + 1) / 2) * (m * (m + 1) / 2),
           m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) / 30,
           (m * (m + 1)) * (m * (m + 1)) * (2 * (m * m) + 2 * m - 1) / 12) := by
        unfold faulhaber6
        simp [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      rw [hfm] at ih
      rw [hf]
      dsimp only at ih ⊢
      rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
      have hd2 : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
      have hd2' : 2 ∣ (m + 1) * (m + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1))
      have hd6 : 6 ∣ m * (m + 1) * (2 * m + 1) := by
        have hmod : m * (m + 1) * (2 * m + 1) % 6 = 0 := by
          have : m % 6 < 6 := Nat.mod_lt m (by decide)
          have h1' : (m * (m + 1) * (2 * m + 1)) % 6 =
              ((m % 6) * ((m % 6) + 1) * (2 * (m % 6) + 1)) % 6 := by
            simp [Nat.mul_mod, Nat.add_mod]
          rw [h1']; revert this; generalize m % 6 = r; intro hr; interval_cases r <;> decide
        exact Nat.dvd_of_mod_eq_zero hmod
      have hd6' : 6 ∣ (m + 1) * (m + 2) * (2 * (m + 1) + 1) := by
        have hmod : (m + 1) * (m + 2) * (2 * (m + 1) + 1) % 6 = 0 := by
          have : (m + 1) % 6 < 6 := Nat.mod_lt (m + 1) (by decide)
          have h1' : ((m + 1) * (m + 2) * (2 * (m + 1) + 1)) % 6 =
              (((m + 1) % 6) * (((m + 1) % 6) + 1) * (2 * ((m + 1) % 6) + 1)) % 6 := by
            simp [Nat.mul_mod, Nat.add_mod, show m + 2 = (m + 1) + 1 by omega]
          rw [h1']; revert this; generalize (m + 1) % 6 = r; intro hr; interval_cases r <;> decide
        exact Nat.dvd_of_mod_eq_zero hmod
      have hd30 : 30 ∣ m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hpos : 1 ≤ 3 * ((k + 1) * (k + 1)) + 3 * (k + 1) := by nlinarith
          have hz : (30 : ℤ) ∣ (k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
              (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1) := by
            have hmod : ((k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
                (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1)) % 30 = 0 := by
              have hrem : ((k + 1 : ℤ) % 30) ∈ Finset.Ico (0 : ℤ) 30 := by
                simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
              have heq : ((k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
                  (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1)) % 30 =
                (((k + 1 : ℤ) % 30) * (((k + 1 : ℤ) % 30) + 1) * (2 * ((k + 1 : ℤ) % 30) + 1) *
                  (3 * (((k + 1 : ℤ) % 30) * ((k + 1 : ℤ) % 30)) + 3 * ((k + 1 : ℤ) % 30) - 1)) % 30 := by
                have h2eq : (k + 2 : ℤ) = (k + 1 : ℤ) + 1 := by ring
                rw [h2eq]
                simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
              rw [heq]
              revert hrem; generalize (k + 1 : ℤ) % 30 = r; intro hr
              simp only [Finset.mem_Ico] at hr
              obtain ⟨hr0, hr1⟩ := hr
              interval_cases r <;> decide
            exact Int.dvd_of_emod_eq_zero hmod
          exact Int.ofNat_dvd.mp (by
            convert hz using 1
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
            push_cast; ring)
      have hd30' : 30 ∣ (m + 1) * (m + 2) * (2 * (m + 1) + 1) *
          (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) := by
        have hpos : 1 ≤ 3 * ((m + 1) * (m + 1)) + 3 * (m + 1) := by nlinarith
        have hz : (30 : ℤ) ∣ (m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
            (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) := by
          have hmod : ((m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
              (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1)) % 30 = 0 := by
            have hrem : ((m + 1 : ℤ) % 30) ∈ Finset.Ico (0 : ℤ) 30 := by
              simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
            have heq : ((m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
                (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1)) % 30 =
              (((m + 1 : ℤ) % 30) * (((m + 1 : ℤ) % 30) + 1) * (2 * ((m + 1 : ℤ) % 30) + 1) *
                (3 * (((m + 1 : ℤ) % 30) * ((m + 1 : ℤ) % 30)) + 3 * ((m + 1 : ℤ) % 30) - 1)) % 30 := by
              have h2eq : (m + 2 : ℤ) = (m + 1 : ℤ) + 1 := by ring
              rw [h2eq]
              simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
            rw [heq]
            revert hrem; generalize (m + 1 : ℤ) % 30 = r; intro hr
            simp only [Finset.mem_Ico] at hr
            obtain ⟨hr0, hr1⟩ := hr
            interval_cases r <;> decide
          exact Int.dvd_of_emod_eq_zero hmod
        exact Int.ofNat_dvd.mp (by
          convert hz using 1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
          push_cast; ring)
      have hd12 : 12 ∣ m * (m + 1) * (m * (m + 1)) * (2 * (m * m) + 2 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hpos : 1 ≤ 2 * ((k + 1) * (k + 1)) + 2 * (k + 1) := by nlinarith
          have hz : (12 : ℤ) ∣ (k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
              (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1) := by
            have hmod : ((k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
                (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1)) % 12 = 0 := by
              have hrem : ((k + 1 : ℤ) % 12) ∈ Finset.Ico (0 : ℤ) 12 := by
                simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
              have heq : ((k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
                  (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1)) % 12 =
                (((k + 1 : ℤ) % 12) * (((k + 1 : ℤ) % 12) + 1) * (((k + 1 : ℤ) % 12) * (((k + 1 : ℤ) % 12) + 1)) *
                  (2 * (((k + 1 : ℤ) % 12) * ((k + 1 : ℤ) % 12)) + 2 * ((k + 1 : ℤ) % 12) - 1)) % 12 := by
                have h2eq : (k + 2 : ℤ) = (k + 1 : ℤ) + 1 := by ring
                rw [h2eq]
                simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
              rw [heq]
              revert hrem; generalize (k + 1 : ℤ) % 12 = r; intro hr
              simp only [Finset.mem_Ico] at hr
              obtain ⟨hr0, hr1⟩ := hr
              interval_cases r <;> decide
            exact Int.dvd_of_emod_eq_zero hmod
          exact Int.ofNat_dvd.mp (by
            convert hz using 1
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
            push_cast; ring)
      have hd12' : 12 ∣ (m + 1) * (m + 2) * ((m + 1) * (m + 2)) *
          (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) := by
        have hpos : 1 ≤ 2 * ((m + 1) * (m + 1)) + 2 * (m + 1) := by nlinarith
        have hz : (12 : ℤ) ∣ (m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
            (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) := by
          have hmod : ((m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
              (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1)) % 12 = 0 := by
            have hrem : ((m + 1 : ℤ) % 12) ∈ Finset.Ico (0 : ℤ) 12 := by
              simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
            have heq : ((m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
                (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1)) % 12 =
              (((m + 1 : ℤ) % 12) * (((m + 1 : ℤ) % 12) + 1) * (((m + 1 : ℤ) % 12) * (((m + 1 : ℤ) % 12) + 1)) *
                (2 * (((m + 1 : ℤ) % 12) * ((m + 1 : ℤ) % 12)) + 2 * ((m + 1 : ℤ) % 12) - 1)) % 12 := by
              have h2eq : (m + 2 : ℤ) = (m + 1 : ℤ) + 1 := by ring
              rw [h2eq]
              simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
            rw [heq]
            revert hrem; generalize (m + 1 : ℤ) % 12 = r; intro hr
            simp only [Finset.mem_Ico] at hr
            obtain ⟨hr0, hr1⟩ := hr
            interval_cases r <;> decide
          exact Int.dvd_of_emod_eq_zero hmod
        exact Int.ofNat_dvd.mp (by
          convert hz using 1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
          push_cast; ring)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · rw [sum_range_succ, ← h1]
        have hmul := Nat.div_mul_cancel hd2
        have hmul' := Nat.div_mul_cancel hd2'
        nlinarith
      · rw [sum_range_succ, ← h2]
        have hmul := Nat.div_mul_cancel hd6
        have hmul' := Nat.div_mul_cancel hd6'
        nlinarith
      · rw [sum_range_succ, ← h3]
        have hmul := Nat.div_mul_cancel hd2
        have hmul' := Nat.div_mul_cancel hd2'
        have h1' : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by nlinarith
        rw [h1']
        nlinarith
      · rw [sum_range_succ, ← h4]
        have hmul := Nat.div_mul_cancel hd30
        have hmul' := Nat.div_mul_cancel hd30'
        cases m with
        | zero => decide
        | succ k =>
          have hp1 : 1 ≤ 3 * ((k + 1) * (k + 1)) + 3 * (k + 1) := by nlinarith
          have hp2 : 1 ≤ 3 * ((k + 2) * (k + 2)) + 3 * (k + 2) := by nlinarith
          zify [hp1, hp2] at hmul hmul' ⊢
          nlinarith
      · rw [sum_range_succ, ← h5]
        have hmul := Nat.div_mul_cancel hd12
        have hmul' := Nat.div_mul_cancel hd12'
        cases m with
        | zero => decide
        | succ k =>
          have hp1 : 1 ≤ 2 * ((k + 1) * (k + 1)) + 2 * (k + 1) := by nlinarith
          have hp2 : 1 ≤ 2 * ((k + 2) * (k + 2)) + 2 * (k + 2) := by nlinarith
          zify [hp1, hp2] at hmul hmul' ⊢
          nlinarith

/-! ### 2. Exact Degree-5 Polynomial Evaluation on `[k0, k1)` -/

structure Poly1 where
  c0 : ZNat
  c1 : ZNat

structure Poly2 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat

structure Poly3 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat
  c3 : ZNat

structure Poly5 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat
  c3 : ZNat
  c4 : ZNat
  c5 : ZNat

def p1Eval (p : Poly1) (x : ℤ) : ℤ := zVal p.c0 + zVal p.c1 * x
def p2Eval (p : Poly2) (x : ℤ) : ℤ := zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2
def p3Eval (p : Poly3) (x : ℤ) : ℤ :=
  zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2 + zVal p.c3 * x ^ 3
def p5Eval (p : Poly5) (x : ℤ) : ℤ :=
  zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2 + zVal p.c3 * x ^ 3 +
    zVal p.c4 * x ^ 4 + zVal p.c5 * x ^ 5

def p1Add (a b : Poly1) : Poly1 := ⟨zAdd a.c0 b.c0, zAdd a.c1 b.c1⟩
def p1Sub (a b : Poly1) : Poly1 := ⟨zSub a.c0 b.c0, zSub a.c1 b.c1⟩
def p1Scale (k : ZNat) (a : Poly1) : Poly1 := ⟨zMul k a.c0, zMul k a.c1⟩
def p1Mul (a b : Poly1) : Poly2 :=
  ⟨zMul a.c0 b.c0, zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0), zMul a.c1 b.c1⟩
def p2Mul1 (a : Poly2) (b : Poly1) : Poly3 :=
  ⟨zMul a.c0 b.c0,
   zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0),
   zAdd (zMul a.c1 b.c1) (zMul a.c2 b.c0),
   zMul a.c2 b.c1⟩
def p3Add (a b : Poly3) : Poly3 :=
  ⟨zAdd a.c0 b.c0, zAdd a.c1 b.c1, zAdd a.c2 b.c2, zAdd a.c3 b.c3⟩
def p3ScaleN (k : ℕ) (a : Poly3) : Poly3 :=
  ⟨zScale k a.c0, zScale k a.c1, zScale k a.c2, zScale k a.c3⟩
def p3ScaleZ (k : ZNat) (a : Poly3) : Poly3 :=
  ⟨zMul k a.c0, zMul k a.c1, zMul k a.c2, zMul k a.c3⟩
def p3SubConst (Hcub : ℕ) (a : Poly3) : Poly3 :=
  ⟨zSub (zNat Hcub) a.c0, zNeg a.c1, zNeg a.c2, zNeg a.c3⟩
def p2Mul3 (a : Poly2) (b : Poly3) : Poly5 :=
  ⟨zMul a.c0 b.c0,
   zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0),
   zAdd (zAdd (zMul a.c0 b.c2) (zMul a.c1 b.c1)) (zMul a.c2 b.c0),
   zAdd (zAdd (zMul a.c0 b.c3) (zMul a.c1 b.c2)) (zMul a.c2 b.c1),
   zAdd (zMul a.c1 b.c3) (zMul a.c2 b.c2),
   zMul a.c2 b.c3⟩

private theorem p1Add_eval (a b : Poly1) (x : ℤ) : p1Eval (p1Add a b) x = p1Eval a x + p1Eval b x := by
  simp only [p1Eval, p1Add, zAdd_val]; ring
private theorem p1Sub_eval (a b : Poly1) (x : ℤ) : p1Eval (p1Sub a b) x = p1Eval a x - p1Eval b x := by
  simp only [p1Eval, p1Sub, zSub_val]; ring
private theorem p1Scale_eval (k : ZNat) (a : Poly1) (x : ℤ) :
    p1Eval (p1Scale k a) x = zVal k * p1Eval a x := by
  simp only [p1Eval, p1Scale, zMul_val]; ring
private theorem p1Mul_eval (a b : Poly1) (x : ℤ) : p2Eval (p1Mul a b) x = p1Eval a x * p1Eval b x := by
  simp only [p2Eval, p1Eval, p1Mul, zAdd_val, zMul_val]; ring
private theorem p2Mul1_eval (a : Poly2) (b : Poly1) (x : ℤ) :
    p3Eval (p2Mul1 a b) x = p2Eval a x * p1Eval b x := by
  simp only [p3Eval, p2Eval, p1Eval, p2Mul1, zAdd_val, zMul_val]; ring
private theorem p3Add_eval (a b : Poly3) (x : ℤ) : p3Eval (p3Add a b) x = p3Eval a x + p3Eval b x := by
  simp only [p3Eval, p3Add, zAdd_val]; ring
private theorem p3ScaleN_eval (k : ℕ) (a : Poly3) (x : ℤ) :
    p3Eval (p3ScaleN k a) x = (k : ℤ) * p3Eval a x := by
  simp only [p3Eval, p3ScaleN, zScale_val]; ring
private theorem p3ScaleZ_eval (k : ZNat) (a : Poly3) (x : ℤ) :
    p3Eval (p3ScaleZ k a) x = zVal k * p3Eval a x := by
  simp only [p3Eval, p3ScaleZ, zMul_val]; ring
private theorem p3SubConst_eval (Hcub : ℕ) (a : Poly3) (x : ℤ) :
    p3Eval (p3SubConst Hcub a) x = (Hcub : ℤ) - p3Eval a x := by
  simp only [p3Eval, p3SubConst, zSub_val, zNat_val, zNeg_val]; ring
private theorem p2Mul3_eval (a : Poly2) (b : Poly3) (x : ℤ) :
    p5Eval (p2Mul3 a b) x = p2Eval a x * p3Eval b x := by
  simp only [p5Eval, p2Eval, p3Eval, p2Mul3, zAdd_val, zMul_val]; ring

/-- Pure-`Nat` sum `∑_{k ∈ [k0, k1)} p(k)` divided by `24`. -/
def sumPoly5Div24 (k0 k1 : ℕ) (p : Poly5) : ℕ :=
  let a := faulhaber6 k1
  let b := faulhaber6 k0
  let d0 := Nat.sub a.1 b.1
  let d1 := Nat.sub a.2.1 b.2.1
  let d2 := Nat.sub a.2.2.1 b.2.2.1
  let d3 := Nat.sub a.2.2.2.1 b.2.2.2.1
  let d4 := Nat.sub a.2.2.2.2.1 b.2.2.2.2.1
  let d5 := Nat.sub a.2.2.2.2.2 b.2.2.2.2.2
  let tot :=
    zAdd (zScale d0 p.c0)
      (zAdd (zScale d1 p.c1)
        (zAdd (zScale d2 p.c2)
          (zAdd (zScale d3 p.c3)
            (zAdd (zScale d4 p.c4) (zScale d5 p.c5)))))
  Nat.div (Nat.sub tot.1 tot.2) 24

private theorem sum_Ico_pow_sub (k0 k1 e : ℕ) (hle : k0 ≤ k1) :
    (∑ k ∈ range k1, k ^ e) - (∑ k ∈ range k0, k ^ e) = ∑ k ∈ Ico k0 k1, k ^ e := by
  rw [← sum_range_add_sum_Ico (fun k => k ^ e) hle, Nat.add_sub_cancel_left]

private theorem sumPoly5Div24_eq (k0 k1 : ℕ) (hle : k0 ≤ k1) (p : Poly5) (S : ℕ)
    (hS : (24 * S : ℤ) = ∑ k ∈ Ico k0 k1, p5Eval p (k : ℤ)) :
    sumPoly5Div24 k0 k1 p = S := by
  have ha := faulhaber6_eq k1
  have hb := faulhaber6_eq k0
  have hsub0 : (faulhaber6 k1).1 - (faulhaber6 k0).1 = ∑ k ∈ Ico k0 k1, (1 : ℕ) := by
    rw [ha.1, hb.1, ← sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]
  have hsub1 : (faulhaber6 k1).2.1 - (faulhaber6 k0).2.1 = ∑ k ∈ Ico k0 k1, k := by
    rw [ha.2.1, hb.2.1, ← sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]
  have hsub2 : (faulhaber6 k1).2.2.1 - (faulhaber6 k0).2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 2 := by
    rw [ha.2.2.1, hb.2.2.1, sum_Ico_pow_sub k0 k1 2 hle]
  have hsub3 : (faulhaber6 k1).2.2.2.1 - (faulhaber6 k0).2.2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 3 := by
    rw [ha.2.2.2.1, hb.2.2.2.1, sum_Ico_pow_sub k0 k1 3 hle]
  have hsub4 : (faulhaber6 k1).2.2.2.2.1 - (faulhaber6 k0).2.2.2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 4 := by
    rw [ha.2.2.2.2.1, hb.2.2.2.2.1, sum_Ico_pow_sub k0 k1 4 hle]
  have hsub5 : (faulhaber6 k1).2.2.2.2.2 - (faulhaber6 k0).2.2.2.2.2 = ∑ k ∈ Ico k0 k1, k ^ 5 := by
    rw [ha.2.2.2.2.2, hb.2.2.2.2.2, sum_Ico_pow_sub k0 k1 5 hle]
  unfold sumPoly5Div24
  dsimp only
  set tot := zAdd (zScale (Nat.sub (faulhaber6 k1).1 (faulhaber6 k0).1) p.c0)
    (zAdd (zScale (Nat.sub (faulhaber6 k1).2.1 (faulhaber6 k0).2.1) p.c1)
      (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.1 (faulhaber6 k0).2.2.1) p.c2)
        (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.2.1 (faulhaber6 k0).2.2.2.1) p.c3)
          (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.2.2.1 (faulhaber6 k0).2.2.2.2.1) p.c4)
            (zScale (Nat.sub (faulhaber6 k1).2.2.2.2.2 (faulhaber6 k0).2.2.2.2.2) p.c5)))))
  have htot : zVal tot = (24 * S : ℤ) := by
    rw [hS]
    simp only [tot, zAdd_val, zScale_val, Nat.sub_eq, hsub0, hsub1, hsub2, hsub3, hsub4, hsub5,
      p5Eval, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_one, sum_const, smul_eq_mul, mul_one]
    ring
  unfold zVal at htot
  have hge : tot.2 ≤ tot.1 := by omega
  have hdiff : tot.1 - tot.2 = 24 * S := by omega
  simp only [Nat.sub_eq, nat_div_eq, hdiff]
  omega

/-- Build the degree-5 polynomial for `24 * fastLayer(i)` on a piece with `U(i) = U0 - uc*i`. -/
def layerPoly5 (u0 v C0 h D L0 d H U0 uc : ℕ) : Poly5 :=
  let S : Poly2 := p1Mul ⟨zNat (Nat.add u0 1), (0, v)⟩ ⟨zNat (Nat.add u0 2), (0, v)⟩
  let C : Poly1 := ⟨zNat C0, (0, Nat.mul 2 h)⟩
  let L : Poly1 := ⟨zNat L0, zNat d⟩
  let U : Poly1 := ⟨zNat U0, (0, uc)⟩
  let z : Poly1 := p1Sub (p1Scale (zNat 2) C) (p1Scale (zNat D) (p1Sub U ⟨zNat 1, zNat 0⟩))
  let w : ZNat := (2, D)
  let p0 : Poly2 := p1Mul U z
  let p1 : Poly1 := p1Sub (p1Scale w U) z
  let p2 : ZNat := (D, 2)
  let s0 : Poly1 := p1Sub ⟨zNat H, zNat 0⟩ L
  let s1_2 : Poly2 := p1Mul s0 (p1Add ⟨(H, 1), zNat 0⟩ L)
  let L_m1 : Poly1 := p1Sub L ⟨zNat 1, zNat 0⟩
  let L2_m1 : Poly1 := p1Sub (p1Scale (zNat 2) L) ⟨zNat 1, zNat 0⟩
  let Lcub : Poly3 := p2Mul1 (p1Mul L L_m1) L2_m1
  let Hcub : ℕ := Nat.mul (Nat.mul H (Nat.sub H 1)) (Nat.sub (Nat.mul 2 H) 1)
  let s2_6 : Poly3 := p3SubConst Hcub Lcub
  let W12 : Poly3 :=
    p3Add (p3Add (p3ScaleN 6 (p2Mul1 p0 s0)) (p3ScaleN 3 (p2Mul1 s1_2 p1))) (p3ScaleZ p2 s2_6)
  p2Mul3 S W12

private theorem sum_range_sq_6 (n : ℕ) :
    6 * (∑ k ∈ range n, (k : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem sum_range_id_2 (n : ℕ) :
    2 * (∑ k ∈ range n, (k : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem W12_eval_eq (C D L H U : ℕ) (hLH : L ≤ H) (hHU : H ≤ U) (hHpos : 1 ≤ H) :
    12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + (j : ℤ) - (D : ℤ) * (q : ℤ))) =
      let z : ℤ := 2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1)
      let w : ℤ := 2 - (D : ℤ)
      6 * ((U : ℤ) * z) * ((H : ℤ) - L) +
      3 * ((U : ℤ) * w - z) * (((H : ℤ) - L) * ((H : ℤ) + L - 1)) +
      ((D : ℤ) - 2) * (((H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1)) -
        ((L : ℤ) * ((L : ℤ) - 1) * (2 * (L : ℤ) - 1))) := by
  have hinner (j : ℕ) (hj : j ∈ Ico L H) :
      2 * (∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q)) =
        ((U : ℤ) - j) * (2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1) + (2 - (D : ℤ)) * j) := by
    have hjU : j ≤ U := (mem_Ico.mp hj).2.le.trans hHU
    have hsplit : ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q) =
        ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * (∑ q ∈ Ico j U, (q : ℤ)) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjU, ← mul_sum]
    have hq : 2 * (∑ q ∈ Ico j U, (q : ℤ)) = (U : ℤ) * ((U : ℤ) - 1) - (j : ℤ) * ((j : ℤ) - 1) := by
      have hr := sum_range_add_sum_Ico (fun q => (q : ℤ)) hjU
      have h1 := sum_range_id_2 U
      have h2 := sum_range_id_2 j
      linarith
    calc 2 * (∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q))
        = 2 * ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * (2 * (∑ q ∈ Ico j U, (q : ℤ))) := by
          rw [hsplit]; ring
      _ = 2 * ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * ((U : ℤ) * ((U : ℤ) - 1) - (j : ℤ) * ((j : ℤ) - 1)) := by
          rw [hq]
      _ = ((U : ℤ) - j) * (2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1) + (2 - (D : ℤ)) * j) := by ring
  have hS0 : (∑ j ∈ Ico L H, (1 : ℤ)) = (H : ℤ) - L := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hLH]
  have hS1 : 2 * (∑ j ∈ Ico L H, (j : ℤ)) = ((H : ℤ) - L) * ((H : ℤ) + L - 1) := by
    have hr := sum_range_add_sum_Ico (fun j => (j : ℤ)) hLH
    have h1 := sum_range_id_2 H
    have h2 := sum_range_id_2 L
    linarith
  have hS2 : 6 * (∑ j ∈ Ico L H, (j : ℤ) ^ 2) =
      (H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1) - (L : ℤ) * ((L : ℤ) - 1) * (2 * (L : ℤ) - 1) := by
    have hr := sum_range_add_sum_Ico (fun j => (j : ℤ) ^ 2) hLH
    have h1 := sum_range_sq_6 H
    have h2 := sum_range_sq_6 L
    linarith
  set z : ℤ := 2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1)
  set w : ℤ := 2 - (D : ℤ)
  have hrewrite :
      12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q)) =
      6 * (∑ j ∈ Ico L H, (((U : ℤ) * z) * 1 + ((U : ℤ) * w - z) * j + ((D : ℤ) - 2) * j ^ 2)) := by
    rw [show (12 : ℤ) = 6 * 2 by norm_num, mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hinner j hj]
    dsimp only [z, w]
    ring
  rw [hrewrite, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linear_combination 6 * ((U : ℤ) * z) * hS0 + 3 * ((U : ℤ) * w - z) * hS1 + ((D : ℤ) - 2) * hS2

private theorem layerPoly5_eval_eq (s : Shape) (A h r d c v δ U0 uc i : ℕ)
    (hu0 : δ * v ≤ s.U) (huv : (i + δ) * v ≤ s.U)
    (hC0 : 2 * h * r ≤ s.m * A) (hCi : 2 * h * (r + i) < s.m * A)
    (hJ : s.J < 131071 - h)
    (hLH : (i + δ) * d ≤ s.J + 1)
    (hUi : uc * i ≤ U0) (hHU : s.J + 1 ≤ U0 - uc * i)
    (hUmatch : ∀ j ∈ Ico ((i + δ) * d) (s.J + 1),
      min (s.B + 1 - (i + δ) * c) ((s.m * A - 2 * h * (r + i) - 1 + j) / (131071 - h) + 1) = U0 - uc * i) :
    p5Eval (layerPoly5 (s.U - δ * v) v (s.m * A - 2 * h * r) h (131071 - h) (δ * d) d (s.J + 1) U0 uc) (i : ℤ) =
      (24 * phaseLayer s A h r d c v δ i : ℤ) := by
  have hDpos : 0 < 131071 - h := by omega
  have hCpos : 0 < s.m * A - 2 * h * (r + i) := by omega
  set C := s.m * A - 2 * h * (r + i)
  set D := 131071 - h
  set L := (i + δ) * d
  set H := s.J + 1
  set R := s.B + 1 - (i + δ) * c
  set U := U0 - uc * i
  -- Rewrite phaseLayer as slots * double sum
  have hphase : (phaseLayer s A h r d c v δ i : ℤ) =
      (slots s.U ((i + δ) * v) : ℤ) *
        (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + (j : ℤ) - (D : ℤ) * (q : ℤ))) := by
    unfold phaseLayer
    rw [P1_7_1_3.evaluate_eq]
    have hsum_nat : (∑ a ∈ range (s.J + 1 - L), Lower6960.HelperSource.column s A h r c i δ (L + a)) =
        ∑ j ∈ Ico L H, ∑ q ∈ Ico j R, (C + j - q * D) := by
      rw [← sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rw [Lower6960.HelperSource.column_eq]
      apply sum_congr rfl
      intro q _
      dsimp only [C, D]; omega
    change ((slots s.U ((i + δ) * v) * ∑ a ∈ range (s.J + 1 - L), Lower6960.HelperSource.column s A h r c i δ (L + a) : ℕ) : ℤ) = _
    rw [hsum_nat, Nat.cast_mul, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hclip : ((∑ q ∈ Ico j R, (C + j - q * D) : ℕ) : ℤ) =
        ∑ q ∈ Ico j (min R ((C - 1 + j) / D + 1)), ((C : ℤ) + j - (D : ℤ) * q) := by
      have hs : Ico j (min R ((C - 1 + j) / D + 1)) ⊆ Ico j R := fun q hq =>
        mem_Ico.mpr ⟨(mem_Ico.mp hq).1, (mem_Ico.mp hq).2.trans_le (min_le_left _ _)⟩
      have hw (q : ℕ) : q < (C - 1 + j) / D + 1 ↔ q * D < C + j := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hDpos]; omega
      rw [← sum_subset hs (f := fun q => C + j - q * D) (by
        intro q hq hn
        have hless : ¬ q < (C - 1 + j) / D + 1 := fun h =>
          hn (mem_Ico.mpr ⟨(mem_Ico.mp hq).1, lt_min (mem_Ico.mp hq).2 h⟩)
        exact Nat.sub_eq_zero_of_le (by have := mt (hw q).mpr hless; omega))]
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro q hq
      have hq' := (hw q).1 ((mem_Ico.mp hq).2.trans_le (min_le_right _ _))
      rw [Nat.cast_sub hq'.le]; push_cast; ring
    rw [hclip, hUmatch j hj]
  have hslots : 2 * (slots s.U ((i + δ) * v) : ℤ) =
      (((s.U - δ * v : ℕ) : ℤ) + 1 - (v : ℤ) * i) * (((s.U - δ * v : ℕ) : ℤ) + 2 - (v : ℤ) * i) := by
    rw [slots, ite_eq_left huv]
    unfold K1_14.triangle
    have heven : 2 ∣ (s.U - (i + δ) * v + 1) * (s.U - (i + δ) * v + 2) := by
      have h := even_iff_two_dvd.mp (Nat.even_mul_succ_self (s.U - (i + δ) * v + 1))
      simpa [Nat.add_assoc] using h
    have hmul := Nat.mul_div_cancel' heven
    have hz := congrArg (fun x : ℕ => (x : ℤ)) hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
    have hsub : ((s.U - (i + δ) * v : ℕ) : ℤ) = ((s.U - δ * v : ℕ) : ℤ) - (v : ℤ) * i := by
      rw [Nat.cast_sub huv, Nat.cast_sub hu0]; push_cast; ring
    rw [hz]; push_cast; rw [hsub]; ring
  have hW12 := W12_eval_eq C D L H U hLH hHU (by omega)
  have h24 : (24 * phaseLayer s A h r d c v δ i : ℤ) =
      (2 * (slots s.U ((i + δ) * v) : ℤ)) *
        (12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q))) := by
    rw [hphase]; ring
  rw [h24, hslots, hW12]
  have hCeq : (C : ℤ) = ((s.m * A - 2 * h * r : ℕ) : ℤ) - 2 * (h : ℤ) * i := by
    dsimp only [C]
    rw [Nat.cast_sub hCi.le, Nat.cast_sub hC0]; push_cast; ring
  have hLeq : (L : ℤ) = ((δ * d : ℕ) : ℤ) + (d : ℤ) * i := by
    dsimp only [L]; push_cast; ring
  have hUeq : (U : ℤ) = (U0 : ℤ) - (uc : ℤ) * i := by
    dsimp only [U]; rw [Nat.cast_sub hUi]; push_cast; ring
  have hHcub : ((H * (H - 1) * (2 * H - 1) : ℕ) : ℤ) = (H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1) := by
    have h1 : 1 ≤ H := by omega
    have h2 : 1 ≤ 2 * H := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]; push_cast; ring
  change p5Eval (layerPoly5 (s.U - δ * v) v (s.m * A - 2 * h * r) h D (δ * d) d H U0 uc) (i : ℤ) = _
  unfold layerPoly5
  simp only [p2Mul3_eval, p3Add_eval, p3ScaleN_eval, p3ScaleZ_eval, p3SubConst_eval,
    p2Mul1_eval, p1Mul_eval, p1Add_eval, p1Sub_eval, p1Scale_eval]
  simp only [p1Eval, zNat_val, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  rw [hHcub, hCeq, hLeq, hUeq]
  simp only [zVal, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-! ### 3. Pure-`Nat` Single-Point Fallback (`volN` / `layerN`) -/

def mnA (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)

private theorem mnA_eq (x y : ℕ) : mnA x y = min x y := by
  unfold mnA; simp only [Nat.sub_eq]; omega

def volN (stop B J w : ℕ) : ℕ :=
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

private theorem volN_eq (stop B J w : ℕ) :
    volN stop B J w = Research6966.HelperWindowPrefix.volume stop B J w := by
  unfold volN Research6966.HelperWindowPrefix.volume
  simp only [mnA_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h0 : stop = 0
  · subst h0; simp
  · have h1 : 1 - (1 - stop) = 1 := by omega
    rw [h1, if_neg h0, one_mul]
    generalize min B ((stop - 1) / w) = L
    by_cases hl : L < B
    · have h2 : 1 - (L + 1 - B) = 1 := by omega
      rw [h2, if_pos hl, one_mul]; rfl
    · have h2 : 1 - (L + 1 - B) = 0 := by omega
      rw [h2, if_neg hl, zero_mul]; rfl

def slotsN (U spent : ℕ) : ℕ :=
  cond (Nat.ble spent U)
    (let m := Nat.sub U spent
     Nat.div (Nat.mul (Nat.add m 1) (Nat.add m 2)) 2)
    0

private theorem slotsN_eq (U spent : ℕ) : slotsN U spent = slots U spent := by
  unfold slotsN slots K1_14.triangle
  by_cases h : spent ≤ U
  · simp [Nat.ble_eq_true_of_le h, h, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  · have hf : Nat.ble spent U = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [hf, h]

def layerN (m B J U A h r d c v δ i : ℕ) : ℕ :=
  let id := Nat.add i δ
  let j := Nat.mul id d
  let used := Nat.mul id c
  let step := Nat.sub 131071 h
  cond (Nat.ble j J && Nat.ble (Nat.add used j) B)
    (Nat.mul (slotsN U (Nat.mul id v))
      (volN (Nat.sub (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 h) (Nat.add r i)))
        (Nat.mul (Nat.sub step 1) j)) (Nat.sub (Nat.sub B used) j) (Nat.sub J j) step))
    0

private theorem layerN_eq (s : Shape) (A h r d c v δ i : ℕ) :
    layerN s.m s.B s.J s.U A h r d c v δ i =
      Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ i := by
  unfold layerN Research6966.FarSourceArithmetic.fastLayer
  simp only [volN_eq, slotsN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  by_cases h1 : (i + δ) * d ≤ s.J ∧ (i + δ) * c + (i + δ) * d ≤ s.B
  · have hb : (Nat.ble ((i + δ) * d) s.J && Nat.ble ((i + δ) * c + (i + δ) * d) s.B) = true := by
      simp [Nat.ble_eq, h1.1, h1.2]
    rw [hb, ite_eq_left h1]; rfl
  · have hb : (Nat.ble ((i + δ) * d) s.J && Nat.ble ((i + δ) * c + (i + δ) * d) s.B) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1a : (i + δ) * d ≤ s.J
      · right; have h1b : ¬ ((i + δ) * c + (i + δ) * d ≤ s.B) := fun x => h1 ⟨h1a, x⟩
        simpa [Bool.eq_false_iff, Nat.ble_eq] using h1b
      · left; simpa [Bool.eq_false_iff, Nat.ble_eq] using h1a
    rw [hb, ite_eq_right h1]; rfl

/-! ### 4. O(#pieces) Piecewise Stepper `sumFast` -/

def checkBasicEnd (m _B J U A h r d _c v δ kLast : ℕ) : Bool :=
  let id := Nat.add kLast δ
  Nat.ble (Nat.mul δ v) U &&
  Nat.ble (Nat.mul id v) U &&
  Nat.ble (Nat.mul id d) J &&
  Nat.blt (Nat.mul (Nat.mul 2 h) (Nat.add r kLast)) (Nat.mul m A)

def sumFast (m B J U A h r d c v δ k1 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, i =>
    cond (Nat.ble k1 i) 0
      (let D := Nat.sub 131071 h
       let H := Nat.add J 1
       let mA := Nat.mul m A
       let h2 := Nat.mul 2 h
       let C0 := Nat.sub mA (Nat.mul h2 r)
       let Ci := Nat.sub mA (Nat.mul h2 (Nat.add r i))
       let Ri := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add i δ) c)
       let a := Nat.add (Nat.div (Nat.sub Ci 1) D) 1
       let rem := Nat.mod (Nat.sub Ci 1) D
       let Ti := Nat.sub D rem
       let R0 := Nat.sub (Nat.add B 1) (Nat.mul δ c)
       -- Case 1: R(t) <= a(t) and H <= R(t) on [i, kEnd)
       let kEnd1 :=
         cond (Nat.beq c 0)
           (cond (Nat.blt (Nat.mul B D) Ci)
             (mnA k1 (Nat.add i (Nat.add (Nat.div (Nat.sub (Nat.sub Ci (Nat.mul B D)) 1) h2) 1)))
             i)
           (cond (Nat.ble H R0)
             (mnA k1 (Nat.add (Nat.div (Nat.sub R0 H) c) 1))
             i)
       let kLast1 := Nat.sub kEnd1 1
       let RLast1 := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add kLast1 δ) c)
       let CLast1 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast1))
       let ok1 :=
         Nat.blt i kEnd1 &&
         checkBasicEnd m B J U A h r d c v δ kLast1 &&
         Nat.ble (Nat.mul δ c) (Nat.add B 1) &&
         Nat.ble (Nat.mul c kLast1) R0 &&
         Nat.ble H RLast1 &&
         Nat.blt (Nat.mul (Nat.sub Ri 1) D) Ci &&
         Nat.blt (Nat.mul (Nat.sub RLast1 1) D) CLast1
       cond ok1
         (Nat.add
           (sumPoly5Div24 i kEnd1 (layerPoly5 (Nat.sub U (Nat.mul δ v)) v C0 h D (Nat.mul δ d) d H R0 c))
           (sumFast m B J U A h r d c v δ k1 fuel kEnd1))
         (-- Case 2: a(t) = a constant, a <= R(t), H <= a, H <= T(t) on [i, kEnd)
          let jumpA := Nat.add (Nat.div rem h2) 1
          let jumpR := cond (Nat.beq c 0) k1 (Nat.add (Nat.div (Nat.sub Ri a) c) 1)
          let kEnd2 := mnA k1 (Nat.add i (mnA jumpA jumpR))
          let kLast2 := Nat.sub kEnd2 1
          let RLast2 := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add kLast2 δ) c)
          let CLast2 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast2))
          let ok2 :=
            Nat.blt i kEnd2 &&
            checkBasicEnd m B J U A h r d c v δ kLast2 &&
            Nat.blt 0 Ci &&
            Nat.ble H a &&
            Nat.ble a RLast2 &&
            Nat.ble H Ti &&
            Nat.ble (Nat.mul (Nat.sub a 1) D) (Nat.sub CLast2 1)
          cond ok2
            (Nat.add
              (sumPoly5Div24 i kEnd2 (layerPoly5 (Nat.sub U (Nat.mul δ v)) v C0 h D (Nat.mul δ d) d H a 0))
              (sumFast m B J U A h r d c v δ k1 fuel kEnd2))
            (Nat.add (layerN m B J U A h r d c v δ i)
              (sumFast m B J U A h r d c v δ k1 fuel (Nat.add i 1)))))

private theorem phaseLayer_eq_far (s : Shape) (A h r d c v δ i : ℕ) (hJ : s.J < 131071 - h) :
    phaseLayer s A h r d c v δ i = Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ i :=
  (Research6966.FarSourceArithmetic.fastLayer_eq s A h r d c v δ i hJ).symm

private theorem sumFast_eq (s : Shape) (A h r d c v δ k1 : ℕ)
    (hJ : s.J < 131071 - h) :
    ∀ fuel i, k1 - i ≤ fuel →
      sumFast s.m s.B s.J s.U A h r d c v δ k1 fuel i =
        ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hle
    have hki : k1 ≤ i := by omega
    simp [sumFast, Ico_eq_empty_of_le hki]
  | succ fuel ih =>
    intro i hle
    unfold sumFast
    by_cases hki : k1 ≤ i
    · have hb : Nat.ble k1 i = true := Nat.ble_eq_true_of_le hki
      simp only [hb, Bool.cond_true, Ico_eq_empty_of_le hki, sum_empty]
    · have hb : Nat.ble k1 i = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using hki
      simp only [hb, Bool.cond_false]
      set D := Nat.sub 131071 h
      set H := Nat.add s.J 1
      set mA := Nat.mul s.m A
      set h2 := Nat.mul 2 h
      set C0 := Nat.sub mA (Nat.mul h2 r)
      set Ci := Nat.sub mA (Nat.mul h2 (Nat.add r i))
      set Ri := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add i δ) c)
      set a := Nat.add (Nat.div (Nat.sub Ci 1) D) 1
      set rem := Nat.mod (Nat.sub Ci 1) D
      set Ti := Nat.sub D rem
      set R0 := Nat.sub (Nat.add s.B 1) (Nat.mul δ c)
      set kEnd1 := cond (Nat.beq c 0)
        (cond (Nat.blt (Nat.mul s.B D) Ci)
          (mnA k1 (Nat.add i (Nat.add (Nat.div (Nat.sub (Nat.sub Ci (Nat.mul s.B D)) 1) h2) 1)))
          i)
        (cond (Nat.ble H R0) (mnA k1 (Nat.add (Nat.div (Nat.sub R0 H) c) 1)) i)
      set kLast1 := Nat.sub kEnd1 1
      set RLast1 := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add kLast1 δ) c)
      set CLast1 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast1))
      set ok1 :=
        Nat.blt i kEnd1 &&
        checkBasicEnd s.m s.B s.J s.U A h r d c v δ kLast1 &&
        Nat.ble (Nat.mul δ c) (Nat.add s.B 1) &&
        Nat.ble (Nat.mul c kLast1) R0 &&
        Nat.ble H RLast1 &&
        Nat.blt (Nat.mul (Nat.sub Ri 1) D) Ci &&
        Nat.blt (Nat.mul (Nat.sub RLast1 1) D) CLast1
      have hDpos : 0 < 131071 - h := by omega
      by_cases hok1 : ok1 = true
      · rw [hok1]; simp only [Bool.cond_true]
        have hk1_le : kEnd1 ≤ k1 := by
          dsimp only [kEnd1]
          cases Nat.beq c 0 <;> simp only [Bool.cond_true, Bool.cond_false]
          · cases Nat.ble H R0 <;> simp only [Bool.cond_true, Bool.cond_false, mnA_eq]
            · omega
            · exact min_le_left _ _
          · cases Nat.blt (Nat.mul s.B D) Ci <;> simp only [Bool.cond_true, Bool.cond_false, mnA_eq]
            · omega
            · exact min_le_left _ _
        simp only [ok1, checkBasicEnd, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
          Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hok1
        obtain ⟨⟨⟨⟨⟨⟨hik, ⟨⟨⟨hdu, huv⟩, hjd⟩, hCiL⟩⟩, hdcB⟩, hckR⟩, hHRL⟩, hRiC⟩, hRLC⟩ := hok1
        have hstep : k1 - kEnd1 ≤ fuel := by omega
        rw [Nat.add_eq, ih kEnd1 hstep]
        have hsplit : ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t =
            (∑ t ∈ Ico i kEnd1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) +
            (∑ t ∈ Ico kEnd1 k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) := by
          rw [sum_Ico_consecutive _ hik.le hk1_le]
        rw [hsplit]; congr 1
        apply sumPoly5Div24_eq i kEnd1 hik.le
        rw [Nat.cast_sum, mul_sum]
        apply sum_congr rfl
        intro t ht
        have hkLast1 : kLast1 = kEnd1 - 1 := rfl
        have hHdef : H = s.J + 1 := rfl
        have hti : i ≤ t := (mem_Ico.mp ht).1
        have htL : t ≤ kLast1 := by have := (mem_Ico.mp ht).2; omega
        rw [← phaseLayer_eq_far s A h r d c v δ t hJ]
        have hRt : s.B + 1 - (t + δ) * c = R0 - c * t := by
          have : (t + δ) * c = δ * c + c * t := by ring
          simp only [R0, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]; omega
        have hctR : c * t ≤ R0 := (Nat.mul_le_mul_left c htL).trans hckR
        have hHRt : s.J + 1 ≤ R0 - c * t := by
          have h1 : RLast1 = R0 - c * kLast1 := by
            dsimp only [RLast1, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (kLast1 + δ) * c = δ * c + c * kLast1 := by ring
            omega
          rw [h1] at hHRL
          have : c * t ≤ c * kLast1 := Nat.mul_le_mul_left c htL
          omega
        have hCt : 2 * h * (r + t) < s.m * A := by
          have : 2 * h * (r + t) ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
          exact lt_of_le_of_lt this hCiL
        have hC0 : 2 * h * r ≤ s.m * A := by
          have : 2 * h * r ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
          omega
        have huvt : (t + δ) * v ≤ s.U :=
          (Nat.mul_le_mul_right v (by omega : t + δ ≤ kLast1 + δ)).trans huv
        have hLHt : (t + δ) * d ≤ s.J + 1 :=
          ((Nat.mul_le_mul_right d (by omega : t + δ ≤ kLast1 + δ)).trans hjd).trans (Nat.le_succ _)
        have hRltC : (s.B + 1 - (t + δ) * c - 1) * (131071 - h) < s.m * A - 2 * h * (r + t) := by
          -- Linear interpolation between i and kLast1!
          have h1 : 1 ≤ s.B + 1 - (t + δ) * c := by rw [hRt]; omega
          have h2 : 1 ≤ Ri := by
            have : Ri = R0 - c * i := by
              dsimp only [Ri, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
              have : (i + δ) * c = δ * c + c * i := by ring
              omega
            rw [this]; have : c * i ≤ c * t := Nat.mul_le_mul_left c hti; omega
          have h3 : 1 ≤ RLast1 := by omega
          have hRi_eq : Ri = R0 - c * i := by
            dsimp only [Ri, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (i + δ) * c = δ * c + c * i := by ring
            omega
          have hRL_eq : RLast1 = R0 - c * kLast1 := by
            dsimp only [RLast1, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (kLast1 + δ) * c = δ * c + c * kLast1 := by ring
            omega
          have hCi_le : 2 * h * (r + i) ≤ s.m * A := by
            have : 2 * h * (r + i) ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          -- (R0 - 1 - c*t)*D < mA - 2*h*(r+t) holds at i and kLast1, and i <= t <= kLast1!
          -- In Z, f(t) = (mA - 2*h*(r+t)) - (R0 - 1 - c*t)*D is affine in t, positive at i and kLast1!
          have hci : c * i ≤ R0 := (Nat.mul_le_mul_left c (hti.trans htL)).trans hckR
          have hR0pos : 1 ≤ R0 := by omega
          have hstep_i : (R0 - c * i - 1) * (131071 - h) < s.m * A - 2 * h * (r + i) := by
            rw [← hRi_eq]; exact hRiC
          have hstep_L : (R0 - c * kLast1 - 1) * (131071 - h) < s.m * A - 2 * h * (r + kLast1) := by
            rw [← hRL_eq]; exact hRLC
          rw [hRt]
          have hdi : 1 ≤ R0 - c * i := by rw [← hRi_eq]; exact h2
          have hdL : 1 ≤ R0 - c * kLast1 := by rw [← hRL_eq]; exact h3
          have hdt : 1 ≤ R0 - c * t := by rw [← hRt]; exact h1
          have hz1 : ((R0 - c * i - 1 : ℕ) : ℤ) * (131071 - h : ℕ) < (s.m * A - 2 * h * (r + i) : ℕ) := by
            exact_mod_cast hstep_i
          have hz2 : ((R0 - c * kLast1 - 1 : ℕ) : ℤ) * (131071 - h : ℕ) < (s.m * A - 2 * h * (r + kLast1) : ℕ) := by
            exact_mod_cast hstep_L
          have h1 : 1 ≤ ((131071 - h : ℕ) : ℤ) := by exact_mod_cast hDpos
          have hstep1 : 0 ≤ (t - i : ℤ) := by omega
          have hstep2 : 0 ≤ (kLast1 - t : ℤ) := by omega
          by_cases heq : kLast1 = i
          · have hti' : t = i := by omega
            subst hti'; exact hstep_i
          · have hpos : (0 : ℤ) < (kLast1 : ℤ) - (i : ℤ) := by omega
            zify [hdi, hdL, hdt, hci, hckR, hctR, hCi_le, hCiL.le, hCt.le] at hz1 hz2 ⊢
            have h1' : 0 < ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) := by linarith
            have h2' : 0 < ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) := by linarith
            have hcomb : 0 < ((kLast1 : ℤ) - t) * ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) +
                ((t : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) := by
              nlinarith
            have hid : ((kLast1 : ℤ) - t) * ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) +
                ((t : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) =
                ((kLast1 : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + t) - ((R0 : ℤ) - c * t - 1) * ((131071 - h : ℕ) : ℤ)) := by ring
            rw [hid] at hcomb
            nlinarith
        symm
        apply layerPoly5_eval_eq s A h r d c v δ R0 c t hdu huvt hC0 hCt hJ hLHt hctR hHRt
        intro j _
        rw [hRt]
        apply min_eq_left
        have hdiv : R0 - c * t - 1 ≤ (s.m * A - 2 * h * (r + t) - 1 + j) / (131071 - h) := by
          rw [Nat.le_div_iff_mul_le hDpos]
          rw [hRt] at hRltC
          omega
        omega
      · have hok1f : ok1 = false := Bool.eq_false_iff.mpr hok1
        rw [hok1f]; simp only [Bool.cond_false]
        set jumpA := Nat.add (Nat.div rem h2) 1
        set jumpR := cond (Nat.beq c 0) k1 (Nat.add (Nat.div (Nat.sub Ri a) c) 1)
        set kEnd2 := mnA k1 (Nat.add i (mnA jumpA jumpR))
        set kLast2 := Nat.sub kEnd2 1
        set RLast2 := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add kLast2 δ) c)
        set CLast2 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast2))
        set ok2 :=
          Nat.blt i kEnd2 &&
          checkBasicEnd s.m s.B s.J s.U A h r d c v δ kLast2 &&
          Nat.blt 0 Ci &&
          Nat.ble H a &&
          Nat.ble a RLast2 &&
          Nat.ble H Ti &&
          Nat.ble (Nat.mul (Nat.sub a 1) D) (Nat.sub CLast2 1)
        by_cases hok2 : ok2 = true
        · rw [hok2]; simp only [Bool.cond_true]
          have hk2_le : kEnd2 ≤ k1 := by dsimp only [kEnd2]; rw [mnA_eq]; exact min_le_left _ _
          simp only [ok2, checkBasicEnd, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
            Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hok2
          obtain ⟨⟨⟨⟨⟨⟨hik, ⟨⟨⟨hdu, huv⟩, hjd⟩, hCiL⟩⟩, hCipos⟩, hHa⟩, haRL⟩, hHTi⟩, haCL⟩ := hok2
          have hstep : k1 - kEnd2 ≤ fuel := by omega
          rw [Nat.add_eq, ih kEnd2 hstep]
          have hsplit : ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t =
              (∑ t ∈ Ico i kEnd2, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) +
              (∑ t ∈ Ico kEnd2 k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) := by
            rw [sum_Ico_consecutive _ hik.le hk2_le]
          rw [hsplit]; congr 1
          apply sumPoly5Div24_eq i kEnd2 hik.le
          rw [Nat.cast_sum, mul_sum]
          apply sum_congr rfl
          intro t ht
          have hkLast2 : kLast2 = kEnd2 - 1 := rfl
          have hHdef : H = s.J + 1 := rfl
          have hremdef : rem = (Ci - 1) % (131071 - h) := rfl
          have hadef : a = (Ci - 1) / (131071 - h) + 1 := rfl
          have hti : i ≤ t := (mem_Ico.mp ht).1
          have htL : t ≤ kLast2 := by have := (mem_Ico.mp ht).2; omega
          rw [← phaseLayer_eq_far s A h r d c v δ t hJ]
          have hCt : 2 * h * (r + t) < s.m * A := by
            have : 2 * h * (r + t) ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            exact lt_of_le_of_lt this hCiL
          have hC0 : 2 * h * r ≤ s.m * A := by
            have : 2 * h * r ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have huvt : (t + δ) * v ≤ s.U :=
            (Nat.mul_le_mul_right v (by omega : t + δ ≤ kLast2 + δ)).trans huv
          have hLHt : (t + δ) * d ≤ s.J + 1 :=
            ((Nat.mul_le_mul_right d (by omega : t + δ ≤ kLast2 + δ)).trans hjd).trans (Nat.le_succ _)
          symm
          apply layerPoly5_eval_eq s A h r d c v δ a 0 t hdu huvt hC0 hCt hJ hLHt (by simp) (by simp only [Nat.zero_mul, Nat.sub_zero]; omega)
          intro j hj
          simp only [Nat.zero_mul, Nat.sub_zero]
          have hjH : j < s.J + 1 := (mem_Ico.mp hj).2
          have hRt : a ≤ s.B + 1 - (t + δ) * c := by
            have : (t + δ) * c ≤ (kLast2 + δ) * c := Nat.mul_le_mul_right c (by omega)
            dsimp only [RLast2] at haRL; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at haRL
            omega
          -- Show (C(t) - 1 + j) / D + 1 = a!
          have hCmono1 : s.m * A - 2 * h * (r + t) ≤ Ci := by
            dsimp only [Ci, mA, h2]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : 2 * h * (r + i) ≤ 2 * h * (r + t) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have hCmono2 : CLast2 ≤ s.m * A - 2 * h * (r + t) := by
            dsimp only [CLast2, mA, h2]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : 2 * h * (r + t) ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have hdiv_eq : (s.m * A - 2 * h * (r + t) - 1 + j) / (131071 - h) = a - 1 := by
            have hlo : (a - 1) * (131071 - h) ≤ s.m * A - 2 * h * (r + t) - 1 + j := by
              have h1 : (a - 1) * (131071 - h) ≤ CLast2 - 1 := haCL
              omega
            have hhi : s.m * A - 2 * h * (r + t) - 1 + j < a * (131071 - h) := by
              have hmod : (Ci - 1) % (131071 - h) + (131071 - h) * ((Ci - 1) / (131071 - h)) = Ci - 1 :=
                Nat.mod_add_div (Ci - 1) (131071 - h)
              have hrem_lt : rem < 131071 - h := Nat.mod_lt _ hDpos
              have ha_eq : a = (Ci - 1) / (131071 - h) + 1 := rfl
              have hjTi : j < 131071 - h - rem := by
                dsimp only [Ti, D, H] at hHTi; simp only [Nat.add_eq, Nat.sub_eq] at hHTi; omega
              have hmul : a * (131071 - h) = (131071 - h) * ((Ci - 1) / (131071 - h)) + (131071 - h) := by
                rw [ha_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
              omega
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hDpos).2 (by
                have : (a - 1 + 1) * (131071 - h) = a * (131071 - h) := by
                  have : 1 ≤ a := by omega
                  rw [Nat.sub_add_cancel this]
                rw [this]; exact hhi))
            · exact (Nat.le_div_iff_mul_le hDpos).2 hlo
          rw [hdiv_eq]
          have hapos : 1 ≤ a := by omega
          rw [Nat.sub_add_cancel hapos]
          exact min_eq_right hRt
        · have hok2f : ok2 = false := Bool.eq_false_iff.mpr hok2
          rw [hok2f]; simp only [Bool.cond_false]
          have hstep : k1 - (i + 1) ≤ fuel := by omega
          rw [Nat.add_eq, Nat.add_eq, layerN_eq, ih (i + 1) hstep]
          have hlt : i < k1 := by omega
          rw [sum_eq_sum_Ico_succ_bot hlt]

def fastPhaseNat (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  let n := Nat.add (Nat.div s.J d) 1
  sumFast s.m s.B s.J s.U A h r d c v δ n n 0

theorem far_fastPhase_eq (s : Shape) (A h r d c v δ : ℕ) (hJ : s.J < 131071 - h) :
    Research6966.FarSourceArithmetic.fastPhase s A h r d c v δ = fastPhaseNat s A h r d c v δ := by
  unfold Research6966.FarSourceArithmetic.fastPhase fastPhaseNat
  rw [Research6966.HelperWindowGrouping.sumCount_eq]
  rw [sumFast_eq s A h r d c v δ (Nat.add (Nat.div s.J d) 1) hJ _ 0 (by simp)]
  simp [Nat.Ico_zero_eq_range, Nat.add_eq, nat_div_eq]

theorem rescue_fastPhase_eq (s : Shape) (A h r d c v δ : ℕ)
    (hJ : s.J < 131071 - h) (hC : 2 * h * (r + s.J / d) < s.m * A) :
    Lower6960.RescueSource.fastPhase s A h r d c v δ = fastPhaseNat s A h r d c v δ := by
  rw [Lower6960.RescueSource.fastPhase_eq s A h r d c v δ hJ hC,
    ← Research6966.FarSourceArithmetic.fastPhase_eq s A h r d c v δ hJ,
    far_fastPhase_eq s A h r d c v δ hJ]

def fastValue (q : Research6966.FarSourceArithmetic.Request) (A h : ℕ) : ℤ :=
  ((fastPhaseNat q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
    fastPhaseNat q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) : ℤ) -
    (P1_7.debit h q.bank : ℤ)

theorem far_value_eq (q : Research6966.FarSourceArithmetic.Request) (A h : ℕ)
    (hJ : q.bank.shape.J < 131071 - h) :
    ((Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
      Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) : ℤ) -
      (P1_7.debit h q.bank : ℤ) = fastValue q A h := by
  unfold fastValue
  rw [far_fastPhase_eq _ _ _ _ _ _ _ 0 hJ, far_fastPhase_eq _ _ _ _ _ _ _ 1 hJ]

end Opt6972MidPhase
