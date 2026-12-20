import ProximityPrize.SubmissionLower.GradPrep

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Contact83Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
private theorem sum_fin_prod_suffix {M N K : ℕ} (hKM : K ≤ M)
    (f : Fin M × Fin N → ℕ) (g : ℕ → ℕ → ℕ) (cut : ℕ → ℕ) (hcut : ∀ q, K ≤ q → q < M → cut q ≤ N)
    (hmatch : ∀ (x : Fin M) (y : Fin N), K ≤ x.val → f (x, y) = g x.val y.val)
    (hzero : ∀ q, K ≤ q → q < M → ∀ a, cut q ≤ a → a < N → g q a = 0) :
    (∑ i : Fin M × Fin N, if K ≤ i.1.val then f i else 0) =
      ∑ q ∈ Ico K M, ∑ a ∈ range (cut q), g q a := by
  rw [Fintype.sum_prod_type]
  have hrow (x : Fin M) :
      (∑ y : Fin N, if K ≤ x.val then f (x, y) else 0) =
        if K ≤ x.val then ∑ a ∈ range (cut x.val), g x.val a else 0 := by
    by_cases hx : K ≤ x.val
    · simp only [hx, ite_true]
      have h1 : (∑ y : Fin N, f (x, y)) = ∑ y : Fin N, g x.val y.val :=
        sum_congr rfl fun y _ => hmatch x y hx
      rw [h1, Fin.sum_univ_eq_sum_range (g x.val) N, range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le (cut x.val)) (hcut x.val hx x.isLt)]
      have hz : ∑ a ∈ Ico (cut x.val) N, g x.val a = 0 :=
        sum_eq_zero fun a ha => hzero x.val hx x.isLt a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      rw [hz, add_zero, ← range_eq_Ico]
    · simp only [hx, ite_false, sum_const_zero]
  have houter : (∑ x : Fin M, ∑ y : Fin N, if K ≤ (x, y).1.val then f (x, y) else 0) =
      ∑ x : Fin M, if K ≤ x.val then ∑ a ∈ range (cut x.val), g x.val a else 0 :=
    sum_congr rfl fun x _ => hrow x
  rw [houter, Fin.sum_univ_eq_sum_range (fun q => if K ≤ q then ∑ a ∈ range (cut q), g q a else 0) M,
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le K) hKM]
  have hhead : ∑ q ∈ Ico 0 K, (if K ≤ q then ∑ a ∈ range (cut q), g q a else 0) = 0 :=
    sum_eq_zero fun q hq => ite_eq_right (by have := (mem_Ico.mp hq).2; omega)
  rw [hhead, zero_add]
  exact sum_congr rfl fun q hq => ite_eq_left (mem_Ico.mp hq).1
private def S1N (Q : ℕ) : ℕ := Nat.div (Nat.mul Q (Nat.sub Q 1)) 2
private def S2N (Q : ℕ) : ℕ := Nat.div (Nat.mul (Nat.mul Q (Nat.sub Q 1)) (Nat.sub (Nat.mul 2 Q) 1)) 6
private def S3N (Q : ℕ) : ℕ := let s := S1N Q; Nat.mul s s
private theorem S1N_eq (Q : ℕ) : (S1N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) := by
  unfold S1N
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have hd1 : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hd0 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have h1 : (Nat.div (Nat.mul (m + 1) (Nat.sub (m + 1) 1)) 2 : ℚ) * 2 = ((m + 1) * m : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hd1)
    have h0 : (Nat.div (Nat.mul m (Nat.sub m 1)) 2 : ℚ) * 2 = (m * (m - 1) : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hd0)
    rcases m with _ | m <;> push_cast at h1 h0 ⊢ <;> linarith
private theorem S2N_eq (Q : ℕ) : (S2N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) ^ 2 := by
  unfold S2N
  have hdvd : ∀ n : ℕ, 6 ∣ n * (n - 1) * (2 * n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      rcases k with _ | k
      · simp
      · refine ⟨t + (k + 1) * (k + 1), ?_⟩
        have h1 : k + 1 + 1 - 1 = k + 1 := rfl
        have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
        have h3 : k + 1 - 1 = k := rfl
        have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1, h2]
        rw [h3, h4] at ht
        linarith
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have h1 : (Nat.div (Nat.mul (Nat.mul (m + 1) (Nat.sub (m + 1) 1)) (Nat.sub (Nat.mul 2 (m + 1)) 1)) 6 : ℚ) * 6 =
        ((m + 1) * m * (2 * m + 1) : ℕ) := by
      have hm := Nat.mul_div_cancel' (hdvd (m + 1))
      have heq : (m + 1) * (m + 1 - 1) * (2 * (m + 1) - 1) = (m + 1) * m * (2 * m + 1) := by
        rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      rw [heq] at hm
      exact_mod_cast (by rw [Nat.mul_comm]; exact hm)
    have h0 : (Nat.div (Nat.mul (Nat.mul m (Nat.sub m 1)) (Nat.sub (Nat.mul 2 m) 1)) 6 : ℚ) * 6 =
        (m * (m - 1) * (2 * m - 1) : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (hdvd m))
    rcases m with _ | m
    · norm_num at h1 h0 ⊢
    · have hsub1 : ((2 * (m + 1) - 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 1 := by
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]; push_cast; ring
      push_cast at h1 h0 ⊢; rw [hsub1] at h0; linarith
private theorem S3N_eq (Q : ℕ) : (S3N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) ^ 3 := by
  unfold S3N; simp only [Nat.mul_eq, Nat.cast_mul]
  rw [S1N_eq]
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    have hlin : (∑ k ∈ range m, (k : ℚ)) = (m : ℚ) * (m - 1) / 2 := by
      clear ih; induction m with
      | zero => simp
      | succ k ihk => rw [sum_range_succ, ihk]; push_cast; ring
    rw [hlin]; ring
def sumDenProg6F (m0 step Q : ℕ) : ℕ :=
  cond (Nat.beq Q 0) 0 (
    let q0 := Nat.div m0 6; let r := Nat.mod m0 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q
    let sq1 := Nat.add (Nat.mul q0 Q) (Nat.mul step p1)
    let q02 := Nat.mul q0 q0; let st2 := Nat.mul step step
    let sq2 := Nat.add (Nat.add (Nat.mul q02 Q) (Nat.mul (Nat.mul (Nat.mul 2 q0) step) p1)) (Nat.mul st2 p2)
    let sq3 := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul q02 q0) Q)
                 (Nat.mul (Nat.mul (Nat.mul 3 q02) step) p1))
                 (Nat.mul (Nat.mul (Nat.mul 3 q0) st2) p2)) (Nat.mul (Nat.mul st2 step) p3)
    let c0 := Nat.add 2 (Nat.mul r (Nat.add r 1))
    let c1 := Nat.add (Nat.add 11 (Nat.mul 7 r)) (Nat.mul r r)
    let c2 := Nat.add 21 (Nat.mul 6 r)
    Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul c0 Q) (Nat.mul c1 sq1)) (Nat.mul c2 sq2)) (Nat.mul 12 sq3)) 2)
private theorem two_mul_denF (u : ℕ) :
    2 * (denF u : ℚ) =
      (2 + (u % 6 : ℕ) * ((u % 6 : ℕ) + 1)) +
      (11 + 7 * (u % 6 : ℕ) + (u % 6 : ℕ) * (u % 6 : ℕ)) * (u / 6 : ℕ) +
      (21 + 6 * (u % 6 : ℕ)) * ((u / 6 : ℕ) : ℚ) ^ 2 +
      12 * ((u / 6 : ℕ) : ℚ) ^ 3 := by
  have hz : (denF u : ℤ) = K1_13_2.denominator (u : ℤ) := by
    rw [denF_eq, Low6969GateCell.denN_eq]
  have hsc := K1_13_2_3.scaled_denominator (u : ℤ) (Int.natCast_nonneg u)
  rw [← hz] at hsc
  unfold K1_13_2_3.polyDen at hsc
  have hq : ((u : ℤ) / 6) = ((u / 6 : ℕ) : ℤ) := by omega
  have hr : ((u : ℤ) % 6) = ((u % 6 : ℕ) : ℤ) := by omega
  rw [hq, hr] at hsc
  have hq' := congrArg (Int.cast : ℤ → ℚ) hsc
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hq'
  ring_nf at hq' ⊢
  linarith
theorem sumDenProg6F_eq (m0 step Q : ℕ) :
    sumDenProg6F m0 step Q = ∑ k ∈ range Q, denF (m0 + 6 * step * k) := by
  unfold sumDenProg6F
  by_cases hQ : Q = 0
  · subst hQ; simp
  · have hb : Nat.beq Q 0 = false := Bool.eq_false_iff.mpr fun e => hQ (Nat.eq_of_beq_eq_true e)
    rw [hb, Bool.cond_false]
    have hsum : (2 : ℚ) * (∑ k ∈ range Q, denF (m0 + 6 * step * k) : ℕ) =
        ((2 + (m0 % 6) * (m0 % 6 + 1)) * Q +
         (11 + 7 * (m0 % 6) + (m0 % 6) * (m0 % 6)) * ((m0 / 6) * Q + step * S1N Q) +
         (21 + 6 * (m0 % 6)) * ((m0 / 6) * (m0 / 6) * Q + 2 * (m0 / 6) * step * S1N Q + step * step * S2N Q) +
         12 * ((m0 / 6) * (m0 / 6) * (m0 / 6) * Q + 3 * (m0 / 6) * (m0 / 6) * step * S1N Q +
               3 * (m0 / 6) * step * step * S2N Q + step * step * step * S3N Q) : ℕ) := by
      rw [Nat.cast_sum, mul_sum]
      have hterm (k : ℕ) : (2 : ℚ) * (denF (m0 + 6 * step * k) : ℚ) =
          (2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
          (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * ((m0 / 6 : ℕ) + step * k) +
          (21 + 6 * (m0 % 6 : ℕ)) * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 2) +
          12 * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 3) := by
        rw [two_mul_denF]
        have hmod : (m0 + 6 * step * k) % 6 = m0 % 6 := by
          rw [mul_assoc, Nat.add_mul_mod_self_left]
        have hdiv : (m0 + 6 * step * k) / 6 = m0 / 6 + step * k := by
          rw [mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
        rw [hmod, hdiv]; push_cast; ring
      simp_rw [hterm]
      have hexp (k : ℕ) :
          (2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
          (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * ((m0 / 6 : ℕ) + step * k) +
          (21 + 6 * (m0 % 6 : ℕ)) * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 2) +
          12 * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 3) =
          ((2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
           (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * (m0 / 6 : ℕ) +
           (21 + 6 * (m0 % 6 : ℕ)) * (m0 / 6 : ℕ) ^ 2 + 12 * (m0 / 6 : ℕ) ^ 3) +
          ((11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * step +
           (21 + 6 * (m0 % 6 : ℕ)) * (2 * (m0 / 6 : ℕ) * step) +
           12 * (3 * (m0 / 6 : ℕ) ^ 2 * step)) * k +
          ((21 + 6 * (m0 % 6 : ℕ)) * (step : ℚ) ^ 2 +
           12 * (3 * (m0 / 6 : ℕ) * (step : ℚ) ^ 2)) * (k : ℚ) ^ 2 +
          (12 * (step : ℚ) ^ 3) * (k : ℚ) ^ 3 := by ring
      simp_rw [hexp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, ← S1N_eq, ← S2N_eq, ← S3N_eq]
      push_cast; ring
    have hnat : 2 * (∑ k ∈ range Q, denF (m0 + 6 * step * k)) =
        (2 + (m0 % 6) * (m0 % 6 + 1)) * Q +
         (11 + 7 * (m0 % 6) + (m0 % 6) * (m0 % 6)) * ((m0 / 6) * Q + step * S1N Q) +
         (21 + 6 * (m0 % 6)) * ((m0 / 6) * (m0 / 6) * Q + 2 * (m0 / 6) * step * S1N Q + step * step * S2N Q) +
         12 * ((m0 / 6) * (m0 / 6) * (m0 / 6) * Q + 3 * (m0 / 6) * (m0 / 6) * step * S1N Q +
               3 * (m0 / 6) * step * step * S2N Q + step * step * step * S3N Q) := by
      exact_mod_cast hsum
    symm
    dsimp only
    have hdiv := Nat.mul_div_cancel_left (∑ k ∈ range Q, denF (m0 + 6 * step * k)) (by decide : 0 < 2)
    rw [← hdiv, hnat]
    simp only [Nat.add_eq, Nat.mul_eq, show ∀ a b : ℕ, a.div b = a / b from fun _ _ => rfl,
      show ∀ a b : ℕ, a.mod b = a % b from fun _ _ => rfl]
    congr 1; ring
def sumDenStepF (a0 step n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0 (
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (sumDenProg6F a0 step (Nat.div (Nat.add n 5) 6))
      (sumDenProg6F (Nat.add a0 step) step (Nat.div (Nat.add n 4) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 2 step)) step (Nat.div (Nat.add n 3) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 3 step)) step (Nat.div (Nat.add n 2) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 4 step)) step (Nat.div (Nat.add n 1) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 5 step)) step (Nat.div n 6)))
private theorem nat_div_eq (a b : ℕ) : a.div b = a / b := rfl
theorem sumDenStepF_eq (a0 step n : ℕ) :
    sumDenStepF a0 step n = ∑ k ∈ range n, denF (a0 + step * k) := by
  unfold sumDenStepF
  by_cases hn : n = 0
  · subst hn; simp
  · have hb : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => hn (Nat.eq_of_beq_eq_true e)
    rw [hb, Bool.cond_false]
    simp only [Nat.add_eq, Nat.mul_eq, nat_div_eq, sumDenProg6F_eq]
    clear hb hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      set q := m / 6
      have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hmod with h | h | h | h | h | h
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q by omega,
          show (m + 1 + 3) / 6 = q by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega, sum_range_succ]
        rw [show a0 + 6 * step * q = a0 + step * m by
          rw [show 6 * step * q = step * (6 * q) by ring, show 6 * q = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + step + 6 * step * k)) q]
        rw [show a0 + step + 6 * step * q = a0 + step * m by
          rw [show a0 + step + 6 * step * q = a0 + step * (6 * q + 1) by ring, show 6 * q + 1 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 2 * step + 6 * step * k)) q]
        rw [show a0 + 2 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 2 * step + 6 * step * q = a0 + step * (6 * q + 2) by ring, show 6 * q + 2 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 3 * step + 6 * step * k)) q]
        rw [show a0 + 3 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 3 * step + 6 * step * q = a0 + step * (6 * q + 3) by ring, show 6 * q + 3 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q + 1 by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 4 * step + 6 * step * k)) q]
        rw [show a0 + 4 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 4 * step + 6 * step * q = a0 + step * (6 * q + 4) by ring, show 6 * q + 4 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q + 1 by omega, show (m + 1) / 6 = q + 1 by omega,
          sum_range_succ (f := fun k => denF (a0 + 5 * step + 6 * step * k)) q]
        rw [show a0 + 5 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 5 * step + 6 * step * q = a0 + step * (6 * q + 5) by ring, show 6 * q + 5 = m by omega]]; ring
def sumDenLinZ (A B : ℤ) (lo hi : ℕ) : ℕ :=
  if hi ≤ lo then 0
  else if B = 0 then
    if A < 0 then 0 else Nat.mul (Nat.sub hi lo) (denF A.toNat)
  else if 0 < B then
    let A0 := A + B * (lo : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A0 then 0 else ((-A0) + B - 1).toNat / B.toNat
    if len ≤ skip then 0 else sumDenStepF (A0 + B * (skip : ℤ)).toNat B.toNat (Nat.sub len skip)
  else
    let step := (-B).toNat
    let A_last := A + B * ((hi - 1 : ℕ) : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A_last then 0 else ((-A_last).toNat + step - 1) / step
    if len ≤ skip then 0 else sumDenStepF (A_last + (step : ℤ) * (skip : ℤ)).toNat step (Nat.sub len skip)
private theorem denF_eq_denominator (z : ℤ) (hz : 0 ≤ z) :
    (denF z.toNat : ℤ) = denominator z := by
  rw [denF_eq, ← Low6969GateCell.denN_eq, Int.toNat_of_nonneg hz]
theorem sumDenLinZ_eq (A B : ℤ) (lo hi : ℕ) :
    (sumDenLinZ A B lo hi : ℤ) = ∑ a ∈ Ico lo hi, denominator (A + B * (a : ℤ)) := by
  unfold sumDenLinZ
  by_cases hle : hi ≤ lo
  · rw [ite_eq_left hle, Ico_eq_empty_of_le hle, sum_empty]; rfl
  · rw [ite_eq_right hle]
    by_cases hB0 : B = 0
    · rw [ite_eq_left hB0]; subst hB0
      simp only [zero_mul, add_zero]
      by_cases hA : A < 0
      · rw [ite_eq_left hA]; symm
        exact sum_eq_zero fun _ _ => K1_13_2_3.denominator_of_neg A hA
      · rw [ite_eq_right hA, sum_const, Nat.card_Ico, nsmul_eq_mul]
        simp only [Nat.mul_eq, Nat.sub_eq, Nat.cast_mul]
        rw [denF_eq_denominator A (by omega)]
    · rw [ite_eq_right hB0]
      by_cases hBp : 0 < B
      · rw [ite_eq_left hBp]
        set A0 := A + B * (lo : ℤ); set len := hi - lo
        set skip := if 0 ≤ A0 then 0 else ((-A0) + B - 1).toNat / B.toNat
        have hskip_iff (k : ℕ) : skip ≤ k ↔ 0 ≤ A0 + B * (k : ℤ) := by
          dsimp [skip]
          by_cases h0 : 0 ≤ A0
          · rw [ite_eq_left h0]; constructor <;> intro _ <;> nlinarith
          · rw [ite_eq_right h0]
            have hBn : (B.toNat : ℤ) = B := by omega
            have hAn : ((-A0 + B - 1).toNat : ℤ) = -A0 + B - 1 := by omega
            have hBpN : 0 < B.toNat := by omega
            constructor
            · intro hk
              have h1 := Nat.mul_le_mul_right B.toNat hk
              have h2 := Nat.div_add_mod (-A0 + B - 1).toNat B.toNat
              have h3 := Nat.mod_lt (-A0 + B - 1).toNat hBpN
              have h1z : ((((-A0 + B - 1).toNat / B.toNat : ℕ) : ℤ) * (B.toNat : ℤ)) ≤ (k : ℤ) * (B.toNat : ℤ) := by
                exact_mod_cast h1
              have h2z : ((B.toNat : ℤ) * (((-A0 + B - 1).toNat / B.toNat : ℕ) : ℤ)) +
                  (((-A0 + B - 1).toNat % B.toNat : ℕ) : ℤ) = ((-A0 + B - 1).toNat : ℤ) := by
                exact_mod_cast h2
              have h3z : (((-A0 + B - 1).toNat % B.toNat : ℕ) : ℤ) < (B.toNat : ℤ) := by
                exact_mod_cast h3
              nlinarith
            · intro hk
              have h1 : (-A0 + B - 1).toNat < (k + 1) * B.toNat := by zify; nlinarith
              exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hBpN).mpr h1)
        rw [sum_Ico_eq_sum_range]
        have harg (k : ℕ) : A + B * ((lo + k : ℕ) : ℤ) = A0 + B * (k : ℤ) := by dsimp [A0]; ring
        simp_rw [harg]
        simp only [Nat.sub_eq]
        change ((if len ≤ skip then 0 else sumDenStepF (A0 + B * (skip : ℤ)).toNat B.toNat (len - skip) : ℕ) : ℤ) = _
        by_cases hls : len ≤ skip
        · rw [ite_eq_left hls]; symm
          refine sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ ?_
          have hlt : ¬ skip ≤ k := by have := mem_range.mp hk; omega
          have := (hskip_iff k).not.mp hlt; omega
        · rw [ite_eq_right hls, sumDenStepF_eq, Nat.cast_sum]
          have hsl : skip ≤ len := by omega
          rw [show range (hi - lo) = Ico 0 len from range_eq_Ico len,
            ← sum_Ico_consecutive _ (Nat.zero_le skip) hsl]
          have hzero : ∑ k ∈ Ico 0 skip, denominator (A0 + B * (k : ℤ)) = 0 :=
            sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ (by
              have := (hskip_iff k).not.mp (by have := (mem_Ico.mp hk).2; omega); omega)
          rw [hzero, zero_add, sum_Ico_eq_sum_range]
          refine sum_congr rfl fun k _ => ?_
          have hnn : 0 ≤ A0 + B * (skip : ℤ) := (hskip_iff skip).mp le_rfl
          rw [denF_eq, ← Low6969GateCell.denN_eq]
          congr 1; push_cast
          have h1 : ((A0 + B * (skip : ℤ)).toNat : ℤ) = A0 + B * (skip : ℤ) := by omega
          have h2 : (B.toNat : ℤ) = B := by omega
          rw [h1, h2]; ring
      · rw [ite_eq_right hBp]
        have hBn : B < 0 := by omega
        set step := (-B).toNat
        have hst : (step : ℤ) = -B := by omega
        have hst_pos : 0 < step := by omega
        set A_last := A + B * ((hi - 1 : ℕ) : ℤ); set len := hi - lo
        set skip := if 0 ≤ A_last then 0 else ((-A_last).toNat + step - 1) / step
        have hskip_iff (k : ℕ) : skip ≤ k ↔ 0 ≤ A_last + (step : ℤ) * (k : ℤ) := by
          dsimp [skip]
          by_cases h0 : 0 ≤ A_last
          · rw [ite_eq_left h0]; constructor <;> intro _ <;> nlinarith
          · rw [ite_eq_right h0]
            have hAn : ((-A_last).toNat : ℤ) = -A_last := by omega
            have hsub : ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) = ((-A_last).toNat : ℤ) + (step : ℤ) - 1 := by omega
            constructor
            · intro hk
              have h1 := Nat.mul_le_mul_right step hk
              have h2 := Nat.div_add_mod ((-A_last).toNat + step - 1) step
              have h3 := Nat.mod_lt ((-A_last).toNat + step - 1) hst_pos
              have h1z : (((((-A_last).toNat + step - 1) / step : ℕ) : ℤ) * (step : ℤ)) ≤ (k : ℤ) * (step : ℤ) := by
                exact_mod_cast h1
              have h2z : ((step : ℤ) * ((((-A_last).toNat + step - 1) / step : ℕ) : ℤ)) +
                  ((((-A_last).toNat + step - 1) % step : ℕ) : ℤ) = ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) := by
                exact_mod_cast h2
              have h3z : ((((-A_last).toNat + step - 1) % step : ℕ) : ℤ) < (step : ℤ) := by
                exact_mod_cast h3
              nlinarith
            · intro hk
              have h1 : (-A_last).toNat + step - 1 < (k + 1) * step := by
                have h1z : ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) < (((k + 1) * step : ℕ) : ℤ) := by
                  push_cast; nlinarith
                exact_mod_cast h1z
              exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hst_pos).mpr h1)
        have hrev : ∑ a ∈ Ico lo hi, denominator (A + B * (a : ℤ)) =
            ∑ k ∈ range len, denominator (A_last + (step : ℤ) * (k : ℤ)) := by
          refine sum_nbij' (fun a => hi - 1 - a) (fun k => hi - 1 - k) ?_ ?_ ?_ ?_ ?_
          · intro a ha; exact mem_range.mpr (by have := mem_Ico.mp ha; omega)
          · intro k hk; exact mem_Ico.mpr (by have := mem_range.mp hk; omega)
          · intro a ha; have := mem_Ico.mp ha; omega
          · intro k hk; have := mem_range.mp hk; omega
          · intro a ha
            have ha1 := (mem_Ico.mp ha).1; have ha2 := (mem_Ico.mp ha).2
            congr 1; dsimp [A_last]
            have hsub : ((hi - 1 - a : ℕ) : ℤ) = ((hi - 1 : ℕ) : ℤ) - (a : ℤ) := by omega
            rw [hsub, hst]; ring
        rw [hrev]
        dsimp only; simp only [Nat.sub_eq]
        change ((if len ≤ skip then 0 else sumDenStepF (A_last + (step : ℤ) * (skip : ℤ)).toNat step (len - skip) : ℕ) : ℤ) = _
        by_cases hls : len ≤ skip
        · rw [ite_eq_left hls]; symm
          refine sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ ?_
          have := (hskip_iff k).not.mp (by have := mem_range.mp hk; omega); omega
        · rw [ite_eq_right hls, sumDenStepF_eq, Nat.cast_sum]
          have hsl : skip ≤ len := by omega
          rw [show range len = Ico 0 len from range_eq_Ico len,
            ← sum_Ico_consecutive _ (Nat.zero_le skip) hsl]
          have hzero : ∑ k ∈ Ico 0 skip, denominator (A_last + (step : ℤ) * (k : ℤ)) = 0 :=
            sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ (by
              have := (hskip_iff k).not.mp (by have := (mem_Ico.mp hk).2; omega); omega)
          rw [hzero, zero_add, sum_Ico_eq_sum_range]
          refine sum_congr rfl fun k _ => ?_
          have hnn : 0 ≤ A_last + (step : ℤ) * (skip : ℤ) := (hskip_iff skip).mp le_rfl
          rw [denF_eq, ← Low6969GateCell.denN_eq]
          congr 1; push_cast
          have h1 : ((A_last + (step : ℤ) * (skip : ℤ)).toNat : ℤ) = A_last + (step : ℤ) * (skip : ℤ) := by omega
          rw [h1]; ring
def sumCumLinBlock (aD bD aV bV : ℤ) (lo hi : ℕ) : SP :=
  let p := Nat.add (Nat.add (Nat.add
    (sumDenLinZ aV bV lo hi)
    (sumDenLinZ (aV - 2 * aD - 3) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 4) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 5) (bV - 2 * bD) lo hi)
  let n := Nat.add (Nat.add (Nat.add
    (sumDenLinZ (aV - aD - 1) (bV - bD) lo hi)
    (sumDenLinZ (aV - aD - 2) (bV - bD) lo hi))
    (sumDenLinZ (aV - aD - 3) (bV - bD) lo hi))
    (sumDenLinZ (aV - 3 * aD - 6) (bV - 3 * bD) lo hi)
  (p, n)
private theorem spv_sumCumLinBlock (aD bD aV bV : ℤ) (lo hi : ℕ) :
    spv (sumCumLinBlock aD bD aV bV lo hi) =
      ∑ a ∈ Ico lo hi,
        (denominator (aV + bV * a) - denominator (aV + bV * a - (aD + bD * a) - 1) -
         denominator (aV + bV * a - (aD + bD * a) - 2) - denominator (aV + bV * a - (aD + bD * a) - 3) +
         denominator (aV + bV * a - 2 * (aD + bD * a) - 3) + denominator (aV + bV * a - 2 * (aD + bD * a) - 4) +
         denominator (aV + bV * a - 2 * (aD + bD * a) - 5) - denominator (aV + bV * a - 3 * (aD + bD * a) - 6)) := by
  unfold sumCumLinBlock spv
  dsimp only
  simp only [Nat.add_eq, Nat.cast_add, sumDenLinZ_eq]
  simp only [sum_add_distrib, sum_sub_distrib]
  have h1 : ∀ a : ℕ, aV - 2 * aD - 3 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 3 := fun _ => by ring
  have h2 : ∀ a : ℕ, aV - 2 * aD - 4 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 4 := fun _ => by ring
  have h3 : ∀ a : ℕ, aV - 2 * aD - 5 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 5 := fun _ => by ring
  have h4 : ∀ a : ℕ, aV - aD - 1 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 1 := fun _ => by ring
  have h5 : ∀ a : ℕ, aV - aD - 2 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 2 := fun _ => by ring
  have h6 : ∀ a : ℕ, aV - aD - 3 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 3 := fun _ => by ring
  have h7 : ∀ a : ℕ, aV - 3 * aD - 6 + (bV - 3 * bD) * a = aV + bV * a - 3 * (aD + bD * a) - 6 := fun _ => by ring
  simp_rw [h1, h2, h3, h4, h5, h6, h7]; ring
def sumCumLinZ (aD bD aU bU : ℤ) (lo hi : ℕ) : SP :=
  let loD := if 0 ≤ aD then 0 else ((-aD) + bD - 1).toNat / bD.toNat
  let hiU := if aU < 0 then 0 else if bU = 0 then hi else aU.toNat / (-bU).toNat + 1
  let lo1 := kMaxN lo loD
  let hi1 := kMinN hi hiU
  if hi1 ≤ lo1 then (0, 0)
  else
    let diff := aU - 3 * aD
    let slope := 3 * bD - bU
    let sw := if diff ≤ 0 then 0 else (diff + slope - 1).toNat / slope.toNat
    let mid := kMinN hi1 (kMaxN lo1 sw)
    spAdd (sumCumLinBlock aD bD (3 * aD) (3 * bD) lo1 mid)
          (sumCumLinBlock aD bD aU bU mid hi1)
theorem spv_sumCumLinZ {aD bD aU bU : ℤ} (hbD : 0 < bD) (hbU : bU ≤ 0) (lo hi : ℕ) :
    spv (sumCumLinZ aD bD aU bU lo hi) =
      ∑ a ∈ Ico lo hi, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) := by
  unfold sumCumLinZ
  dsimp only
  rw [kMaxN_eq, kMinN_eq]
  set loD := if 0 ≤ aD then 0 else ((-aD) + bD - 1).toNat / bD.toNat
  set hiU := if aU < 0 then 0 else if bU = 0 then hi else aU.toNat / (-bU).toNat + 1
  set lo1 := max lo loD
  set hi1 := min hi hiU
  have hloD (a : ℕ) : loD ≤ a ↔ 0 ≤ aD + bD * (a : ℤ) := by
    dsimp [loD]; by_cases h0 : 0 ≤ aD
    · rw [ite_eq_left h0]; constructor <;> intro _ <;> nlinarith
    · rw [ite_eq_right h0]
      have hbp : 0 < bD.toNat := by omega
      have hbn : (bD.toNat : ℤ) = bD := by omega
      have han : ((-aD + bD - 1).toNat : ℤ) = -aD + bD - 1 := by omega
      constructor
      · intro ha
        have h1 := Nat.mul_le_mul_right bD.toNat ha
        have h2 := Nat.div_add_mod (-aD + bD - 1).toNat bD.toNat
        have h3 := Nat.mod_lt (-aD + bD - 1).toNat hbp
        have h1z : ((((-aD + bD - 1).toNat / bD.toNat : ℕ) : ℤ) * (bD.toNat : ℤ)) ≤ (a : ℤ) * (bD.toNat : ℤ) := by
          exact_mod_cast h1
        have h2z : ((bD.toNat : ℤ) * (((-aD + bD - 1).toNat / bD.toNat : ℕ) : ℤ)) +
            (((-aD + bD - 1).toNat % bD.toNat : ℕ) : ℤ) = ((-aD + bD - 1).toNat : ℤ) := by
          exact_mod_cast h2
        have h3z : (((-aD + bD - 1).toNat % bD.toNat : ℕ) : ℤ) < (bD.toNat : ℤ) := by
          exact_mod_cast h3
        nlinarith
      · intro ha
        have h1 : (-aD + bD - 1).toNat < (a + 1) * bD.toNat := by zify; nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hbp).mpr h1)
  have hhiU (a : ℕ) (ha : a < hi) : a < hiU ↔ 0 ≤ aU + bU * (a : ℤ) := by
    dsimp [hiU]; by_cases h0 : aU < 0
    · rw [ite_eq_left h0]; constructor <;> intro _ <;> nlinarith
    · rw [ite_eq_right h0]; by_cases hb0 : bU = 0
      · rw [ite_eq_left hb0]; subst hb0; constructor <;> intro _ <;> omega
      · rw [ite_eq_right hb0]
        have hbp : 0 < (-bU).toNat := by omega
        have hbn : ((-bU).toNat : ℤ) = -bU := by omega
        have han : (aU.toNat : ℤ) = aU := by omega
        constructor
        · intro hlt
          have hle : a ≤ aU.toNat / (-bU).toNat := Nat.lt_succ_iff.mp hlt
          have h1 := Nat.mul_le_mul_right (-bU).toNat hle
          have h2 := Nat.div_mul_le_self aU.toNat (-bU).toNat
          have h1z : (a : ℤ) * ((-bU).toNat : ℤ) ≤ ((aU.toNat / (-bU).toNat : ℕ) : ℤ) * ((-bU).toNat : ℤ) := by
            exact_mod_cast h1
          have h2z : ((aU.toNat / (-bU).toNat : ℕ) : ℤ) * ((-bU).toNat : ℤ) ≤ (aU.toNat : ℤ) := by
            exact_mod_cast h2
          nlinarith
        · intro hnn
          have hle : a * (-bU).toNat ≤ aU.toNat := by zify; nlinarith
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hbp).mpr hle)
  have hzero_out (a : ℕ) (ha : a ∈ Ico lo hi) (hout : a < lo1 ∨ hi1 ≤ a) :
      cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 := by
    have ha1 := (mem_Ico.mp ha).1; have ha2 := (mem_Ico.mp ha).2
    unfold cumulative; rw [ite_eq_left]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hout with h1 | h2
    · left; have := (hloD a).not.mp (by omega); omega
    · right; have := (hhiU a ha2).not.mp (by omega); omega
  by_cases hemp : hi1 ≤ lo1
  · rw [ite_eq_left hemp]; symm
    refine sum_eq_zero fun a ha => hzero_out a ha (by omega)
  · rw [ite_eq_right hemp, kMinN_eq, kMaxN_eq, spv_add, spv_sumCumLinBlock, spv_sumCumLinBlock]
    set diff := aU - 3 * aD
    set slope := 3 * bD - bU
    set sw := if diff ≤ 0 then 0 else (diff + slope - 1).toNat / slope.toNat
    set mid := min hi1 (max lo1 sw)
    have hsw (a : ℕ) : sw ≤ a ↔ aU + bU * (a : ℤ) ≤ 3 * (aD + bD * (a : ℤ)) := by
      dsimp [sw, diff, slope]
      have hsl : 0 < 3 * bD - bU := by omega
      by_cases hd0 : aU - 3 * aD ≤ 0
      · rw [ite_eq_left hd0]; constructor <;> intro _ <;> nlinarith
      · rw [ite_eq_right hd0]
        have hsp : 0 < (3 * bD - bU).toNat := by omega
        have hsn : ((3 * bD - bU).toNat : ℤ) = 3 * bD - bU := by omega
        have hdn : ((aU - 3 * aD + (3 * bD - bU) - 1).toNat : ℤ) = aU - 3 * aD + (3 * bD - bU) - 1 := by omega
        constructor
        · intro ha
          have h1 := Nat.mul_le_mul_right (3 * bD - bU).toNat ha
          have h2 := Nat.div_add_mod (aU - 3 * aD + (3 * bD - bU) - 1).toNat (3 * bD - bU).toNat
          have h3 := Nat.mod_lt (aU - 3 * aD + (3 * bD - bU) - 1).toNat hsp
          have h1z : ((((aU - 3 * aD + (3 * bD - bU) - 1).toNat / (3 * bD - bU).toNat : ℕ) : ℤ) *
              ((3 * bD - bU).toNat : ℤ)) ≤ (a : ℤ) * ((3 * bD - bU).toNat : ℤ) := by
            exact_mod_cast h1
          have h2z : (((3 * bD - bU).toNat : ℤ) *
              (((aU - 3 * aD + (3 * bD - bU) - 1).toNat / (3 * bD - bU).toNat : ℕ) : ℤ)) +
              (((aU - 3 * aD + (3 * bD - bU) - 1).toNat % (3 * bD - bU).toNat : ℕ) : ℤ) =
              ((aU - 3 * aD + (3 * bD - bU) - 1).toNat : ℤ) := by
            exact_mod_cast h2
          have h3z : (((aU - 3 * aD + (3 * bD - bU) - 1).toNat % (3 * bD - bU).toNat : ℕ) : ℤ) <
              ((3 * bD - bU).toNat : ℤ) := by
            exact_mod_cast h3
          nlinarith
        · intro ha
          have h1 : (aU - 3 * aD + (3 * bD - bU) - 1).toNat < (a + 1) * (3 * bD - bU).toNat := by zify; nlinarith
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hsp).mpr h1)
    have hlo_le : lo ≤ lo1 := le_max_left _ _
    have hhi_le : hi1 ≤ hi := min_le_left _ _
    have hmid1 : lo1 ≤ mid := by omega
    have hmid2 : mid ≤ hi1 := min_le_left _ _
    rw [← sum_Ico_consecutive _ (by omega : lo ≤ hi1) hhi_le,
        ← sum_Ico_consecutive _ hlo_le (by omega : lo1 ≤ hi1)]
    have hzL : ∑ a ∈ Ico lo lo1, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 :=
      sum_eq_zero fun a ha => hzero_out a (mem_Ico.mpr ⟨(mem_Ico.mp ha).1, by have := (mem_Ico.mp ha).2; omega⟩)
        (Or.inl (mem_Ico.mp ha).2)
    have hzR : ∑ a ∈ Ico hi1 hi, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 :=
      sum_eq_zero fun a ha => hzero_out a (mem_Ico.mpr ⟨by have := (mem_Ico.mp ha).1; omega, (mem_Ico.mp ha).2⟩)
        (Or.inr (mem_Ico.mp ha).1)
    rw [hzL, hzR, zero_add, add_zero, ← sum_Ico_consecutive _ hmid1 hmid2]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
      have hDnn : 0 ≤ aD + bD * (a : ℤ) := (hloD a).mp (by omega)
      have hUnn : 0 ≤ aU + bU * (a : ℤ) := (hhiU a (by omega)).mp (by omega)
      have hlt : ¬ sw ≤ a := by omega
      have hv : min (aU + bU * (a : ℤ)) (3 * (aD + bD * (a : ℤ))) = 3 * aD + 3 * bD * (a : ℤ) := by
        have := (hsw a).not.mp hlt; rw [min_eq_right (by linarith)]; ring
      unfold cumulative
      simp only [show ¬ (aD + bD * (a : ℤ) < 0) by omega, show ¬ (aU + bU * (a : ℤ) < 0) by omega,
        Bool.false_or, decide_false, Bool.false_eq_true, ite_false, hv]
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
      have hDnn : 0 ≤ aD + bD * (a : ℤ) := (hloD a).mp (by omega)
      have hUnn : 0 ≤ aU + bU * (a : ℤ) := (hhiU a (by omega)).mp (by omega)
      have hge : sw ≤ a := by omega
      have hv : min (aU + bU * (a : ℤ)) (3 * (aD + bD * (a : ℤ))) = aU + bU * (a : ℤ) :=
        min_eq_left ((hsw a).mp hge)
      unfold cumulative
      simp only [show ¬ (aD + bD * (a : ℤ) < 0) by omega, show ¬ (aU + bU * (a : ℤ) < 0) by omega,
        Bool.false_or, decide_false, Bool.false_eq_true, ite_false, hv]
def sumKl1SP (q lo hi : ℕ) : SP :=
  let qz : ℤ := q
  let t1 := sumCumLinZ (qz - 24000) 4 13920 0 lo hi
  let t2 := sumCumLinZ (qz - 28321) 4 957 0 lo hi
  let t3 := sumCumLinZ (qz - 28321) 4 956 (-1) lo hi
  let t4 := sumCumLinZ (qz - 24000) 4 (37919 - qz) (-1) lo hi
  let t5 := sumCumLinZ (qz - 24000) 3 (37919 - qz) (-4) lo hi
  let t6 := sumCumLinZ (qz - 24000) 3 13919 (-1) lo hi
  spSub (spAdd (spSub (spAdd (spSub t1 t2) t3) t4) t5) t6
theorem bound_le_active_sub_kl1 {q a : ℕ} (hq1 : 28800 ≤ q) (hq2 : q ≤ 32160)
    (ha1 : 1 ≤ a) (ha2 : 4 * a < 24000 + cap24000 q - q) :
    (bound24000 (cap24000 q) (⟨q, by omega⟩, ⟨a, by unfold cap24000 at ha2; simp only [show ¬ (q < 28800) by omega, ite_false] at ha2; omega⟩)
      (power24000 (⟨q, by omega⟩, ⟨a, by unfold cap24000 at ha2; simp only [show ¬ (q < 28800) by omega, ite_false] at ha2; omega⟩)) : ℤ) ≤
      activeFee24000 q a -
        (cumulative ((q : ℤ) - 24000 + 4 * a) 13920
         - cumulative ((q : ℤ) - 28321 + 4 * a) 957
         + cumulative ((q : ℤ) - 28321 + 4 * a) (956 - a)
         - cumulative ((q : ℤ) - 24000 + 4 * a) (37919 - q - a)
         + cumulative ((q : ℤ) - 24000 + 3 * a) (37919 - q - 4 * a)
         - cumulative ((q : ℤ) - 24000 + 3 * a) (13919 - a)) := by
  have hcap_le : cap24000 q ≤ 11692 := by unfold cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega
  have ha_lt : a < 2000 := by omega
  let i : BlockIndex24000 := (⟨q, by omega⟩, ⟨a, by omega⟩)
  change (bound24000 (cap24000 q) i (power24000 i) : ℤ) ≤ _
  have hF_eq : initialFlag24000 (cap24000 q) i = rowFlag24000 q a := initialFlag24000_eq i
  have hord : ¬ (initialFlag24000 (cap24000 q) i).order ≤ 0 := by rw [hF_eq]; unfold rowFlag24000; dsimp only; omega
  have hact_eq : oldCount (rowFlag24000 q a) = activeFee24000 q a := by
    unfold activeFee24000 activeRowFlag24000
    rw [← oldCount_eq]
    congr 1; unfold rowFlag24000; congr 1; omega
  unfold bound24000
  dsimp only
  rw [ite_eq_right hord]
  have hmin_le : (min (oldCount (activeFlag24000 (cap24000 q) i))
      (oldCount (initialFlag24000 (cap24000 q) i) -
        max 0 (max (kernelLower (initialFlag24000 (cap24000 q) i))
          (kernelLower (residualFlag (initialFlag24000 (cap24000 q) i) (power24000 i)))))).toNat ≤
      oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
    rw [hF_eq]
    have hact_nn : 0 ≤ oldCount (activeFlag24000 (cap24000 q) i) := by
      change 0 ≤ oldCount (activeFlag24000 (cap24000 i.1.val) i)
      rw [activeFlag24000_eq, oldCount_eq]; exact (Int.natCast_nonneg _).trans (bound_le_active i)
    have h1 : kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) ≤
        max 0 (max (kernelLower (rowFlag24000 q a)) (kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : min (oldCount (activeFlag24000 (cap24000 q) i))
        (oldCount (rowFlag24000 q a) -
          max 0 (max (kernelLower (rowFlag24000 q a)) (kernelLower (residualFlag (rowFlag24000 q a) (power24000 i))))) ≤
        oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
      exact (min_le_right _ _).trans (by omega)
    have hnonneg_rhs : 0 ≤ oldCount (rowFlag24000 q a) - kernelLower (residualFlag (rowFlag24000 q a) (power24000 i)) := by
      have hcols := K1_13_2_2_3.proof K1_13_2_2_2.proof
      have hrows := K1_13_2_2_4.proof K1_13_2_2_2.proof
      obtain ⟨f, hf⟩ := K1_13_2_2_5.proof (rowFlag24000 q a) (power24000 i)
      have hle_ker := LinearMap.finrank_le_finrank_of_injective (f := f) hf
      have hk1 := K1_13_2_2.lower_le_kernel (residualFlag (rowFlag24000 q a) (power24000 i))
        (hcols _) (hrows _)
      have hker_le := Submodule.finrank_le (LinearMap.ker (K1_13_2_2.flagContact (rowFlag24000 q a)))
      rw [K1_13_2_2.finrank_oldSpace] at hker_le
      have hFcol := hcols (rowFlag24000 q a)
      omega
    omega
  refine hmin_le.trans (le_of_eq ?_)
  rw [hact_eq]
  congr 1
  have hres : residualFlag (rowFlag24000 q a) (power24000 i) =
      ⟨(q : ℤ) - 24000 + 4 * a, 13920 - a, 13920, 4320, 37920 - q - a⟩ := by
    have hd : residualDegree24000 (cap24000 q) i = cap24000 q := by
      unfold residualDegree24000; dsimp [i]; omega
    have hp : (power24000 i) = (⟨24000 + cap24000 q - (q + 4 * a), 0, 0⟩ : Powers).expand := by
      unfold power24000; dsimp [i]; rw [ite_eq_right (by omega : ¬ q < 13920), hd, ite_eq_left hq1]
      congr 2; omega
    unfold residualFlag rowFlag24000 K1_13_2.factorFlag
    rw [hp]
    dsimp [Powers.expand]
    simp [Fin.sum_univ_succ]
    omega
  rw [hres]
  unfold kernelLower
  have hcond_kl : (decide (((q : ℤ) - 24000 + 4 * a) < 0) || decide ((13920 : ℤ) < 0) || decide ((4320 : ℤ) < 0)) = false := by
    simp [show ¬ ((q : ℤ) - 24000 + 4 * a < 0) by omega]
  dsimp only
  rw [hcond_kl, ite_eq_right Bool.false_ne_true]
  rw [oldCount_eq, targetCount_eq]
  unfold oldCountI targetCountI
  dsimp only
  have hbal' : (37920 - (q : ℤ) - a - 1) - (13920 - a) + ((q : ℤ) - 24000 + 4 * a) = 4 * (a : ℤ) - 1 := by ring
  have hbal_nn : ¬ (4 * (a : ℤ) - 1 < 0) := by omega
  have hrem' : min ((q : ℤ) - 24000 + 4 * a) ((4 * (a : ℤ) - 1) / 4) + 1 = (a : ℤ) := by omega
  rw [hbal', ite_eq_right hbal_nn, hrem']
  simp only [← cappedCount_eq, ← cumulative_eq, cappedCount, show ¬ (4320 : ℤ) < 0 by decide, ite_false]
  have hmin_lo : min (13920 : ℤ) (13920 - a - 1) = 13919 - a := by omega
  rw [hmin_lo]
  have e1 : (q : ℤ) - 24000 + 4 * a - 4320 - 1 = (q : ℤ) - 28321 + 4 * a := by ring
  have e2 : (13920 : ℤ) - 3 * (4320 + 1) = 957 := by norm_num
  have e3 : (13919 : ℤ) - a - 3 * (4320 + 1) = 956 - a := by ring
  have e4 : (37920 : ℤ) - q - a - 1 = 37919 - q - a := by ring
  have e5 : (q : ℤ) - 24000 + 4 * a - a = (q : ℤ) - 24000 + 3 * a := by ring
  have e6 : (37920 : ℤ) - q - a - 1 - 3 * a = 37919 - q - 4 * a := by ring
  have e7 : (13920 : ℤ) - a - 1 = 13919 - a := by ring
  rw [e1, e2, e3, e6, e4, e5, e7]; ring
def a2Tail24000 (q : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add 23999 (capF q)) q) 4
def a1Tail24000 (_q : ℕ) : ℕ := 1
def tailGradeSP (q : ℕ) : SP :=
  let d := capF q
  let aEnd := Nat.sub 37920 q
  let a1 := a1Tail24000 q
  let a2 := a2Tail24000 q
  spAdd (spSub (activeRunNat24000 d (cappedSP d 13920) 0 a2) (spScale 24 (sumKl1SP q a1 a2)))
        (targetRunNat24000 q d a2 (Nat.sub aEnd a2))
private def tailRemAll : SP := sumSP_rem tailGradeSP 28800 3361
private theorem tailSlice0_1 : spv (sumSP_rem tailGradeSP 28800 200) = 155428415544455856 := by decide +kernel

private theorem tailSlice1_2 : spv (sumSP_rem tailGradeSP 29000 200) = 139480737374428512 := by decide +kernel

private theorem tailSlice0_2 : spv (sumSP_rem tailGradeSP 28800 400) = 294909152918884368 := 
  add_rem_slices tailGradeSP 28800 200 200 155428415544455856 139480737374428512 tailSlice0_1 tailSlice1_2

private theorem tailSlice2_3 : spv (sumSP_rem tailGradeSP 29200 200) = 124193971018637040 := by decide +kernel

private theorem tailSlice3_4 : spv (sumSP_rem tailGradeSP 29400 200) = 109584562128966648 := by decide +kernel

private theorem tailSlice2_4 : spv (sumSP_rem tailGradeSP 29200 400) = 233778533147603688 := 
  add_rem_slices tailGradeSP 29200 200 200 124193971018637040 109584562128966648 tailSlice2_3 tailSlice3_4

private theorem tailSlice0_4 : spv (sumSP_rem tailGradeSP 28800 800) = 528687686066488056 := 
  add_rem_slices tailGradeSP 28800 400 400 294909152918884368 233778533147603688 tailSlice0_2 tailSlice2_4

private theorem tailSlice4_5 : spv (sumSP_rem tailGradeSP 29600 200) = 95675104506133368 := by decide +kernel

private theorem tailSlice5_6 : spv (sumSP_rem tailGradeSP 29800 200) = 82494417816512760 := by decide +kernel

private theorem tailSlice4_6 : spv (sumSP_rem tailGradeSP 29600 400) = 178169522322646128 := 
  add_rem_slices tailGradeSP 29600 200 200 95675104506133368 82494417816512760 tailSlice4_5 tailSlice5_6

private theorem tailSlice6_7 : spv (sumSP_rem tailGradeSP 30000 200) = 70077556662819960 := by decide +kernel

private theorem tailSlice7_8 : spv (sumSP_rem tailGradeSP 30200 200) = 58465810603897200 := by decide +kernel

private theorem tailSlice6_8 : spv (sumSP_rem tailGradeSP 30000 400) = 128543367266717160 := 
  add_rem_slices tailGradeSP 30000 200 200 70077556662819960 58465810603897200 tailSlice6_7 tailSlice7_8

private theorem tailSlice4_8 : spv (sumSP_rem tailGradeSP 29600 800) = 306712889589363288 := 
  add_rem_slices tailGradeSP 29600 400 400 178169522322646128 128543367266717160 tailSlice4_6 tailSlice6_8

private theorem tailSlice0_8 : spv (sumSP_rem tailGradeSP 28800 1600) = 835400575655851344 := 
  add_rem_slices tailGradeSP 28800 800 800 528687686066488056 306712889589363288 tailSlice0_4 tailSlice4_8

private theorem tailSlice8_9 : spv (sumSP_rem tailGradeSP 30400 200) = 47706704154713760 := by decide +kernel

private theorem tailSlice9_10 : spv (sumSP_rem tailGradeSP 30600 200) = 37853996786366064 := by decide +kernel

private theorem tailSlice8_10 : spv (sumSP_rem tailGradeSP 30400 400) = 85560700941079824 := 
  add_rem_slices tailGradeSP 30400 200 200 47706704154713760 37853996786366064 tailSlice8_9 tailSlice9_10

private theorem tailSlice10_11 : spv (sumSP_rem tailGradeSP 30800 200) = 28967682929983296 := by decide +kernel

private theorem tailSlice11_12 : spv (sumSP_rem tailGradeSP 31000 200) = 21114039029338512 := by decide +kernel

private theorem tailSlice10_12 : spv (sumSP_rem tailGradeSP 30800 400) = 50081721959321808 := 
  add_rem_slices tailGradeSP 30800 200 200 28967682929983296 21114039029338512 tailSlice10_11 tailSlice11_12

private theorem tailSlice8_12 : spv (sumSP_rem tailGradeSP 30400 800) = 135642422900401632 := 
  add_rem_slices tailGradeSP 30400 400 400 85560700941079824 50081721959321808 tailSlice8_10 tailSlice10_12

private theorem tailSlice12_13 : spv (sumSP_rem tailGradeSP 31200 200) = 14366344461531216 := by decide +kernel

private theorem tailSlice13_14 : spv (sumSP_rem tailGradeSP 31400 200) = 8806168391416080 := by decide +kernel

private theorem tailSlice12_14 : spv (sumSP_rem tailGradeSP 31200 400) = 23172512852947296 := 
  add_rem_slices tailGradeSP 31200 200 200 14366344461531216 8806168391416080 tailSlice12_13 tailSlice13_14

private theorem tailSlice14_15 : spv (sumSP_rem tailGradeSP 31600 200) = 4523721505010640 := by decide +kernel

private theorem tailSlice15_16 : spv (sumSP_rem tailGradeSP 31800 200) = 1617863158745232 := by decide +kernel

private theorem tailSlice16_17 : spv (sumSP_rem tailGradeSP 32000 161) = 195585892222656 := by decide +kernel

private theorem tailSlice15_17 : spv (sumSP_rem tailGradeSP 31800 361) = 1813449050967888 := 
  add_rem_slices tailGradeSP 31800 200 161 1617863158745232 195585892222656 tailSlice15_16 tailSlice16_17

private theorem tailSlice14_17 : spv (sumSP_rem tailGradeSP 31600 561) = 6337170555978528 := 
  add_rem_slices tailGradeSP 31600 200 361 4523721505010640 1813449050967888 tailSlice14_15 tailSlice15_17

private theorem tailSlice12_17 : spv (sumSP_rem tailGradeSP 31200 961) = 29509683408925824 := 
  add_rem_slices tailGradeSP 31200 400 561 23172512852947296 6337170555978528 tailSlice12_14 tailSlice14_17

private theorem tailSlice8_17 : spv (sumSP_rem tailGradeSP 30400 1761) = 165152106309327456 := 
  add_rem_slices tailGradeSP 30400 800 961 135642422900401632 29509683408925824 tailSlice8_12 tailSlice12_17

private theorem tailSlice0_17 : spv (sumSP_rem tailGradeSP 28800 3361) = 1000552681965178800 := 
  add_rem_slices tailGradeSP 28800 1600 1761 835400575655851344 165152106309327456 tailSlice0_8 tailSlice8_17

private theorem tailRemAll_check : spv tailRemAll = 1000552681965178800 := tailSlice0_17
theorem tail_sum_le24000 :
    (∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) ≤ 41689695081882450 := by
  have h24 : 24 * (↑(∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) : ℤ) ≤
      spv tailRemAll := by
    have hsplit : (∑ i : BlockIndex24000, if 28800 ≤ i.1.val then debit24000 i else 0) =
        ∑ q ∈ Ico 28800 32161, ∑ a ∈ range (37920 - q), boundAt24000 q a :=
      sum_fin_prod_suffix (by decide : 28800 ≤ 32161) debit24000 boundAt24000 (fun q => 37920 - q)
        (fun q _ _ => by omega)
        (fun x y hx => by
          unfold debit24000 boundAt24000
          rw [ite_eq_right (by unfold plateau24000; dsimp; omega), dite_eq_left ⟨x.isLt, y.isLt⟩])
        (fun q _ hq2 a ha1 ha2 => by
          unfold boundAt24000; rw [dite_eq_left ⟨hq2, ha2⟩]
          exact bound_eq_zero_of_ge (⟨q, hq2⟩, ⟨a, ha2⟩) (by dsimp; omega))
    rw [hsplit]
    unfold tailRemAll
    rw [spv_sumSP_rem, show 28800 + 3361 = 32161 by decide, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_Ico.mp hq
    have hgc : gradeCap24000 q = capF q := by
      rw [capF_eq]; unfold gradeCap24000 cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega
    have hcap_bds : 8197 ≤ cap24000 q ∧ cap24000 q ≤ 11692 := by
      unfold cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega
    set a1 := a1Tail24000 q; set a2 := a2Tail24000 q
    have ha2_bds : 1 ≤ a2 ∧ a2 ≤ 1722 ∧ a2 ≤ 37920 - q := by
      dsimp [a2]; unfold a2Tail24000; rw [capF_eq]; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega
    have ha1_bds : 1 ≤ a1 ∧ a1 ≤ a2 := by
      dsimp [a1]; unfold a1Tail24000; exact ⟨le_rfl, ha2_bds.1⟩
    unfold tailGradeSP
    dsimp only
    simp only [Nat.sub_eq]
    rw [spv_add, spv_sub, spv_scale,
      show activeRunNat24000 (capF q) (cappedSP (capF q) 13920) 0 a2 =
          activeRunNat24000 (gradeCap24000 q) (cappedSP (gradeCap24000 q) 13920) 0 a2 by rw [hgc],
      show targetRunNat24000 q (capF q) a2 (37920 - q - a2) =
          targetRunNat24000 q (gradeCap24000 q) a2 (37920 - q - a2) by rw [hgc],
      spv_activeRunNat24000, spv_targetRunNat24000,
      ← activeRun24000_eq q 0 a2 (Or.inl (by omega)),
      ← targetRun24000_eq q a2 (37920 - q - a2) (by omega) (by omega)]
    rw [show ((24 : ℕ) : ℤ) = 24 from rfl, ← mul_sub, ← mul_add, Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 24)
    have hkl : spv (sumKl1SP q a1 a2) = ∑ a ∈ Ico a1 a2,
        (cumulative ((q : ℤ) - 24000 + 4 * a) 13920
         - cumulative ((q : ℤ) - 28321 + 4 * a) 957
         + cumulative ((q : ℤ) - 28321 + 4 * a) (956 - a)
         - cumulative ((q : ℤ) - 24000 + 4 * a) (37919 - q - a)
         + cumulative ((q : ℤ) - 24000 + 3 * a) (37919 - q - 4 * a)
         - cumulative ((q : ℤ) - 24000 + 3 * a) (13919 - a)) := by
      unfold sumKl1SP
      dsimp only
      rw [spv_sub, spv_add, spv_sub, spv_add, spv_sub,
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide)]
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [zero_mul, add_zero, show ∀ x y : ℤ, x + -1 * y = x - y from fun _ _ => by ring,
        show ∀ x y : ℤ, x + -4 * y = x - 4 * y from fun _ _ => by ring]
    rw [hkl]
    have hact_split : ∑ a ∈ range a2, activeFee24000 q (0 + a) =
        (∑ a ∈ Ico 0 a1, activeFee24000 q a) + (∑ a ∈ Ico a1 a2, activeFee24000 q a) := by
      simp only [Nat.zero_add]; rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    rw [hact_split, add_sub_assoc, ← sum_sub_distrib,
      range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a2) ha2_bds.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine sum_le_sum fun a ha => ?_
      have ha2 := (mem_Ico.mp ha).2
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_active (⟨q, hq2⟩, ⟨a, by omega⟩)
    · refine sum_le_sum fun a ha => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp ha
      have h4a : 4 * a < 24000 + cap24000 q - q := by
        dsimp [a2] at h2; unfold a2Tail24000 at h2; rw [capF_eq] at h2
        simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at h2; omega
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_active_sub_kl1 hq1 (by omega) (by omega) h4a
    · rw [sum_Ico_eq_sum_range]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      unfold boundAt24000; rw [dite_eq_left (by omega)]
      exact bound_le_target (⟨q, hq2⟩, ⟨a2 + a, by omega⟩)
  rw [tailRemAll_check] at h24
  omega
end Koala6978.Jet4.Row4Bank24000.Rem
end
