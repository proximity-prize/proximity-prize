import ProximityPrize.SubmissionLower.Bezout4Cap7014

set_option Elab.async false
set_option autoImplicit false

/-!
# Mode 1 Four-Cap Isolated-Jet Curve Counting Interface (`IsolatedJet22JSpec7014.lean`)

Shared Lean 4.36.0 interface for Theorem 22.J upgraded to Mode 1 (`contact_bound.py`) and
clipped 4-cap supports (`Bezout4Cap7014`) at `T = 178953` (`radius = 139/438`, `70.50` bits),
for all middle-band overheads `391 ≤ M.overhead ≤ 4164`:

- `lamMode1 T k L0 = (262144 + k - 2 * T) * (L0.1 - L0.2.1) + k * L0.2.1`
- `Kcost1 T k L0 = ceil(10000 * max(89 / 10, 8 * p * (p + 4 * lam) / (p - 4 * lam)^2))`
  from `CoreMode1Hodge7014.core_mode1_surface_bound_hybrid`.
- `IsolatedCurve22J_7014`: 1-dimensional prime `C ⊆ K_X[Y, Z, E, z]` isolated generically by
  three 4-cap equations whose caps sum to `≤ L0 + (3, 2, 1, 3)`.
- `IsolatedJet22JSpec7014`: for every anchored `(M, F)` at `T = 178953` (`H = 35309`,
  `391 ≤ M.overhead ≤ 4164`), `10000 * Γ_C.card ≤ Kcost1 178953 (131071 + M.overhead.toNat) L0 * deg4Cap C L0`.
-/

namespace Koala7014.IsolatedJet22J

open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z jetPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap)

abbrev T7014 : ℕ := 178953
abbrev H7014 : ℕ := 35309
abbrev n7014 : ℕ := 262144
abbrev b7014 : ℕ := 131071
abbrev midLo7014 : ℕ := 391
abbrev midHi7014 : ℕ := 4164

/-- Shifted-basis degree bound `λ = (n + k - 2 T) * (d - t) + k * t` matching `contact_bound.py`. -/
def lamMode1 (T k : ℕ) (L0 : Cap4) : ℕ :=
  (n7014 + k - 2 * T) * (L0.1 - L0.2.1) + k * L0.2.1

/-- Hybrid Mode 1 isolated-jet multiplier scaled by `10000`:
`ceil(10000 * max(89 / 10, 8 * p * (p + 4 * lam) / (p - 4 * lam)^2))`.
Valid whenever `4 * lamMode1 T k L0 < p7000` (in particular whenever `1000 * lam < 129 * p7000`). -/
def Kcost1 (T k : ℕ) (L0 : Cap4) : ℕ :=
  let lam : ℕ := lamMode1 T k L0
  let den : ℕ := p7000 - 4 * lam
  max 89000 ((80000 * p7000 * (p7000 + 4 * lam) + den * den - 1) / (den * den))

lemma scaled_max_le_Kcost1 (T k : ℕ) (L0 : Cap4)
    (heps : 1000 * lamMode1 T k L0 < 129 * p7000) :
    (10000 : ℚ) * max (89 / 10 : ℚ)
      (8 * (p7000 : ℚ) * ((p7000 : ℚ) + 4 * (lamMode1 T k L0 : ℚ)) /
        ((p7000 : ℚ) - 4 * (lamMode1 T k L0 : ℚ)) ^ 2) ≤ (Kcost1 T k L0 : ℚ) := by
  unfold Kcost1
  dsimp only
  set lam := lamMode1 T k L0
  set den : ℕ := p7000 - 4 * lam
  have h4lam : 4 * lam < p7000 := by omega
  have hden_pos : 0 < den := by omega
  have hden_q : (den : ℚ) = (p7000 : ℚ) - 4 * (lam : ℚ) := by
    have hle : 4 * lam ≤ p7000 := le_of_lt h4lam
    have h1 : ((p7000 - 4 * lam : ℕ) : ℚ) = (p7000 : ℚ) - ((4 * lam : ℕ) : ℚ) := Nat.cast_sub hle
    simpa [den] using h1
  have hden_pos_q : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden_pos
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 10000)]
  refine max_le_max (by norm_num) ?_
  have hrhs_eq :
      (10000 : ℚ) *
        (8 * (p7000 : ℚ) * ((p7000 : ℚ) + 4 * (lam : ℚ)) /
          ((p7000 : ℚ) - 4 * (lam : ℚ)) ^ 2) =
      ((80000 * p7000 * (p7000 + 4 * lam) : ℕ) : ℚ) / ((den * den : ℕ) : ℚ) := by
    rw [← hden_q]
    push_cast
    field_simp [ne_of_gt hden_pos_q]
    ring
  rw [hrhs_eq]
  have hdd_pos : 0 < den * den := Nat.mul_pos hden_pos hden_pos
  have hceil : 80000 * p7000 * (p7000 + 4 * lam) ≤
      ((80000 * p7000 * (p7000 + 4 * lam) + den * den - 1) / (den * den)) * (den * den) := by
    have hdiv := Nat.div_add_mod (80000 * p7000 * (p7000 + 4 * lam) + den * den - 1) (den * den)
    have hmod := Nat.mod_lt (80000 * p7000 * (p7000 + 4 * lam) + den * den - 1) hdd_pos
    rw [mul_comm] at hdiv
    omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hdd_pos)]
  exact_mod_cast hceil

noncomputable section

/-- Hypotheses of Theorem 22.J (Mode 1, 4-cap) for a 1-dimensional prime curve
`C ⊆ K_X[Y, Z, E, z]` isolated generically by three 4-cap equations summing to `≤ L0 + (3, 2, 1, 3)`. -/
structure IsolatedCurve22J_7014 (T k : ℕ) (L0 : Cap4) (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  chamber : Chamber4 L0
  cap_pos : 1 ≤ L0.1
  eps_pos : 1000 * lamMode1 T k L0 < 129 * p7000
  /-- `z = X 3` is transcendental over `K_X` modulo `C` (non-vertical / dominates `P^1_z`). -/
  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C
  /-- `Y = X 0` is transcendental over `K_X` modulo `C` (nonconstant value projection). -/
  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C
  /-- `C` has finite generic fiber over `K_X(z)` of tame degree `1 ≤ d < p7000`. -/
  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000
  /-- Three equations over `K_X(z)` with 4-cap supports summing to `≤ L0 + (3, 2, 1, 3)` isolating
  the generic point `C.map toPoly3Z` as a minimal prime. -/
  isolated :
    ∃ (s : Fin 3 → Cap4) (P : Fin 3 → Poly3Z),
      (∀ i, Chamber4 (s i)) ∧
      (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3 ∧
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2 ∧
      (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 ≤ L0.2.2.1 + 1 ∧
      (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 ≤ L0.2.2.2 + 3 ∧
      (∀ i, ∀ m ∈ (P i).support, m ∈ Support4Cap3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) ∧
      (Ideal.span {P 0, P 1, P 2}).IsMinimalPrime (C.map toPoly3Z)

/-- **Mode 1 Four-Cap Theorem 22.J Interface (`IsolatedJet22JSpec7014`):**
For every anchored model/family `(M, F)` at `T = 178953` (`H = 35309`, `391 ≤ M.overhead ≤ 4164`),
every generically isolated non-vertical nonconstant-value curve `C` satisfying
`IsolatedCurve22J_7014`, and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ Kcost1 178953 (131071 + M.overhead.toNat) L0 * deg4Cap C L0`. -/
def IsolatedJet22JSpec7014 : Prop :=
  ∀ {u del} (M : P1.ModelAt 35309 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178953 M Γ),
    391 ≤ M.overhead → M.overhead ≤ 4164 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      IsolatedCurve22J_7014 178953 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jetPoint M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 178953 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0

end
end Koala7014.IsolatedJet22J
