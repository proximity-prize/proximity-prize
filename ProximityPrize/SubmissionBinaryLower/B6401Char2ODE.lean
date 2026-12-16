import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Characteristic-2 Hasse derivatives, exact global ODE theorem, and unbounded STEP 0A/0B/0C bounds

Proves:
1. Exact closed-form solution of the characteristic-2 Hasse ODE `c₀ f^{[2]} + c₁ f^{[1]} = 0`
   (`c₀ ≠ 0`) on rational functions `P / Q` over an algebraically closed char-2 field `E`:
   every denominator root `a ∈ E` satisfies `v_{X - a}(Q) % 4 ∈ {0, 3}` (when `gcd(P, Q) = 1`).
2. Unbounded-`ℕ` Presburger (`omega`) proofs of all 6 local valuation bounds:
   - STEP 0A (2 bounds for `K ≠ 0`, `ODE_holds`),
   - STEP 0B (2 bounds for `b1c1`, `ODE_holds`),
   - STEP 0C (2 bounds for `K ≠ 0`, `ODE_fail_B1_holds`, NO ODE needed!).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Char2ODE

open Polynomial

/-! ### Part 1: Unbounded-`ℕ` STEP 0A, STEP 0B, STEP 0C local valuation bounds -/







/-! ### Part 2: Characteristic-2 Hasse derivatives `D^[1], D^[2]` and global ODE theorem -/

section Char2Hasse

variable {E : Type*} [Field E] [CharP E 2]

/-- The `k`-th Hasse derivative of a univariate polynomial (coefficient of `T^k` in `p(X + T)`). -/
noncomputable def hasse (k : ℕ) (p : E[X]) : E[X] :=
  ∑ i ∈ p.support, C ((Nat.choose i k : E) * p.coeff i) * X ^ (i - k)

omit [CharP E 2] in
private lemma coeff_finset_sum_E {ι : Type*} (s : Finset ι) (f : ι → E[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

lemma coeff_hasse (k : ℕ) (p : E[X]) (n : ℕ) :
    (hasse k p).coeff n = (Nat.choose (n + k) k : E) * p.coeff (n + k) := by
  classical
  unfold hasse
  rw [coeff_finset_sum_E]
  by_cases hmem : n + k ∈ p.support
  · rw [Finset.sum_eq_single (n + k)]
    · rw [coeff_C_mul_X_pow]; simp
    · intro i _ hne
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · by_cases hik : k ≤ i
        · omega
        · have hch : Nat.choose i k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch]
      · rfl
    · intro hnot; exact absurd hmem hnot
  · have hp0 : p.coeff (n + k) = 0 := by simpa [mem_support_iff] using hmem
    rw [hp0, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · by_cases hik : k ≤ i
      · have heq : i = n + k := by omega
        subst heq; exact absurd hi hmem
      · have hch : Nat.choose i k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
    · rfl


lemma hasse_one_eq_derivative (p : E[X]) : hasse 1 p = p.derivative := by
  ext n; simp [coeff_hasse, coeff_derivative, Nat.choose_one_right, mul_comm]

lemma hasse_add (k : ℕ) (p q : E[X]) : hasse k (p + q) = hasse k p + hasse k q := by
  ext n; simp [coeff_hasse, mul_add]








end Char2Hasse

/-! ### Part 3: Unbounded-`ℕ` 15-column STEP `omega` theorems (`K ≠ 0`) -/

/-- The 10 local point types for the 15-column `K ≠ 0` STEP inequalities. -/
inductive Step15Pt where
  | out | k0 | k1U | k2noU | k2U | k2U_mL | k2U_mb | k3U | k3U_mL | k3U_mb
  deriving DecidableEq

namespace Step15Pt

def nu : Step15Pt → ℕ
  | .out => 0 | _ => 1

def m0 : Step15Pt → ℕ
  | .k0 => 1 | _ => 0


def m1 : Step15Pt → ℕ
  | .k1U => 1 | _ => 0

def m2 : Step15Pt → ℕ
  | .k2noU => 1 | _ => 0

def k3 : Step15Pt → ℕ
  | .k3U | .k3U_mL | .k3U_mb => 1 | _ => 0

def isML : Step15Pt → Bool
  | .k2U_mL | .k3U_mL => true | _ => false











def t3 (pt : Step15Pt) (d2 mu e1 : ℕ) : ℕ :=
  if pt.isML = true ∧ d2 = 1 then 1 + e1 else 3 * pt.nu + 2 * mu + e1


end Step15Pt








/-! ### Part 4: Char-2 Hasse Leibniz rules, 4th-power Wronskian-ODE dichotomy, and `Z_ODE` (`ODE_fail`) -/

section Char2HasseExt

variable {E : Type*} [Field E] [CharP E 2]

lemma hasse_two_mul (p q : E[X]) :
    hasse 2 (p * q) = hasse 2 p * q + p.derivative * q.derivative + p * hasse 2 q := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 hp1 hp2 =>
      simp only [add_mul, hasse_add, derivative_add, hp1, hp2]; ring
  | monomial a ca =>
      induction q using Polynomial.induction_on' with
      | add q1 q2 hq1 hq2 =>
          simp only [mul_add, hasse_add, derivative_add, hq1, hq2]; ring
      | monomial b cb =>
          ext n
          rw [monomial_mul_monomial, coeff_hasse, coeff_add, coeff_add, coeff_monomial]
          have hmon_h : ∀ (k d : ℕ) (c : E),
              hasse k (monomial d c) = monomial (d - k) ((Nat.choose d k : E) * c) := by
            intro k d c; ext m
            rw [coeff_hasse, coeff_monomial, coeff_monomial]
            by_cases hkd : k ≤ d
            · by_cases h : m = d - k
              · subst h; rw [Nat.sub_add_cancel hkd]; simp [mul_comm]
              · have : m + k ≠ d := by omega
                simp [Ne.symm h, Ne.symm this]
            · have hch : Nat.choose d k = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have : m + k ≠ d := by omega
              simp [hch, Ne.symm this]
          rw [hmon_h 2 a ca, hmon_h 2 b cb, ← hasse_one_eq_derivative, ← hasse_one_eq_derivative,
            hmon_h 1 a ca, hmon_h 1 b cb, monomial_mul_monomial, monomial_mul_monomial,
            monomial_mul_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
          simp only [Finsupp.single_apply]
          by_cases hnab : a + b = n + 2
          · have hch2 : Nat.choose (a + b) 2 = Nat.choose a 2 + a * b + Nat.choose b 2 := by
              rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
              have h2dvd : ∀ m : ℕ, 2 ∣ m * (m - 1) := fun m => by
                cases m with
                | zero => simp
                | succ k =>
                    simp only [Nat.add_sub_cancel]
                    rw [mul_comm]; exact even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
              obtain ⟨u, hu⟩ := h2dvd a
              obtain ⟨v, hv⟩ := h2dvd b
              obtain ⟨w, hw⟩ := h2dvd (a + b)
              have hlin : 2 * w = 2 * u + 2 * (a * b) + 2 * v := by
                rw [← hu, ← hv, ← hw]; cases a <;> cases b <;> simp <;> ring
              rw [hu, hv, hw, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num),
                Nat.mul_div_right _ (by norm_num)]
              omega
            have hcast : ((Nat.choose (a + b) 2 : ℕ) : E) =
                (Nat.choose a 2 : E) + (a : E) * (b : E) + (Nat.choose b 2 : E) := by
              rw [hch2]; push_cast; ring
            rw [← hnab, hcast]; simp only [↓reduceIte]
            have hA : (if a - 2 + b = n then (Nat.choose a 2 : E) * ca * cb else 0) =
                (Nat.choose a 2 : E) * ca * cb := by
              by_cases ha2 : 2 ≤ a
              · simp [show a - 2 + b = n by omega]
              · have : Nat.choose a 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
                simp [this]
            have hB : (if a - 1 + (b - 1) = n then (Nat.choose a 1 : E) * ca * ((Nat.choose b 1 : E) * cb) else 0) =
                (a : E) * (b : E) * (ca * cb) := by
              by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
              · simp only [show a - 1 + (b - 1) = n by omega, ↓reduceIte, Nat.choose_one_right]; ring
              · rcases not_and_or.mp hab1 with ha0 | hb0
                · have ha' : a = 0 := by omega
                  subst ha'; simp
                · have hb' : b = 0 := by omega
                  subst hb'; simp
            have hC : (if a + (b - 2) = n then ca * ((Nat.choose b 2 : E) * cb) else 0) =
                (Nat.choose b 2 : E) * (ca * cb) := by
              by_cases hb2 : 2 ≤ b
              · simp only [show a + (b - 2) = n by omega, ↓reduceIte]; ring
              · have : Nat.choose b 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
                simp [this]
            rw [hA, hB, hC]; ring
          · simp only [hnab, ↓reduceIte, mul_zero]
            have hA : (if a - 2 + b = n then (Nat.choose a 2 : E) * ca * cb else 0) = 0 := by
              by_cases ha2 : 2 ≤ a
              · simp [show a - 2 + b ≠ n by omega]
              · have : Nat.choose a 2 = 0 := Nat.choose_eq_zero_of_lt (by omega); simp [this]
            have hB : (if a - 1 + (b - 1) = n then (Nat.choose a 1 : E) * ca * ((Nat.choose b 1 : E) * cb) else 0) = 0 := by
              by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
              · simp [show a - 1 + (b - 1) ≠ n by omega]
              · rcases not_and_or.mp hab1 with ha0 | hb0
                · have ha' : a = 0 := by omega
                  subst ha'; simp
                · have hb' : b = 0 := by omega
                  subst hb'; simp
            have hC : (if a + (b - 2) = n then ca * ((Nat.choose b 2 : E) * cb) else 0) = 0 := by
              by_cases hb2 : 2 ≤ b
              · simp [show a + (b - 2) ≠ n by omega]
              · have : Nat.choose b 2 = 0 := Nat.choose_eq_zero_of_lt (by omega); simp [this]
            rw [hA, hB, hC, add_zero, add_zero]

lemma char2_add_self (p : E[X]) : p + p = 0 := by
  ext n; simp [CharTwo.add_self_eq_zero]

lemma char2_derivative_sq (p : E[X]) : (p ^ 2).derivative = 0 := by
  rw [sq, derivative_mul, mul_comm p.derivative p, char2_add_self]

lemma char2_derivative_pow_four (p : E[X]) : (p ^ 4).derivative = 0 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, char2_derivative_sq]

lemma char2_hasse_two_sq (p : E[X]) : hasse 2 (p ^ 2) = p.derivative ^ 2 := by
  rw [sq, hasse_two_mul]
  calc hasse 2 p * p + p.derivative * p.derivative + p * hasse 2 p
      = (p * hasse 2 p + p * hasse 2 p) + p.derivative ^ 2 := by ring
    _ = p.derivative ^ 2 := by rw [char2_add_self, zero_add]

lemma char2_hasse_two_pow_four (p : E[X]) : hasse 2 (p ^ 4) = 0 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, char2_hasse_two_sq, char2_derivative_sq, zero_pow (by norm_num)]



lemma char2_add_pow_four (p q : E[X]) : (p + q) ^ 4 = p ^ 4 + q ^ 4 := by
  have h2 : ∀ a b : E[X], (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [char2_add_self, add_zero]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, h2, ← pow_mul, ← pow_mul]


















private lemma rootMultiplicity_pow_eq (p : E[X]) (hp : p ≠ 0) (n : ℕ) (a : E) :
    (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih]
      ring


end Char2HasseExt

end B6401Char2ODE
end ProximityPrize.SubmissionBinaryLower
