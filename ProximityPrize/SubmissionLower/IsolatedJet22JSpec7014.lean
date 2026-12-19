import ProximityPrize.SubmissionLower.Bezout4Cap7014

set_option Elab.async false
set_option autoImplicit false

/-!
# Mode 1 Four-Cap Isolated-Jet Curve Counting Interface (`IsolatedJet22JSpec7014.lean`)

Shared Lean 4.36.0 interface for Theorem 22.J upgraded to Mode 1 (`contact_bound.py`) and
clipped 4-cap supports (`Bezout4Cap7014`) at `T = 179244` (`radius = 956/3023`, `70.20` bits),
for all middle-band overheads `1401 ≤ M.overhead ≤ 3539`:

- `lamMode1 T k L0 = (262144 + k - 2 * T) * (L0.1 - L0.2.1) + k * L0.2.1`
- `Kcost1 T k L0 = ceil(10000 * max(89 / 10, 4 * (1 + ε) / ε²))` where
  `ε = 1 - 1000 * lamMode1 T k L0 / (129 * p7000)`.
- `IsolatedCurve22J_7014`: 1-dimensional prime `C ⊆ K_X[Y, Z, E, z]` isolated generically by
  three 4-cap equations whose caps sum to `≤ L0 + (3, 2, 1, 3)`.
- `IsolatedJet22JSpec7014`: for every anchored `(M, F)` at `T = 179244` (`H = 34727`,
  `1401 ≤ M.overhead ≤ 3539`), `10000 * Γ_C.card ≤ Kcost1 179244 (131071 + M.overhead.toNat) L0 * deg4Cap C L0`.
-/

namespace Koala7014.IsolatedJet22J

open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z jetPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap)

abbrev T7014 : ℕ := 179244
abbrev H7014 : ℕ := 34727
abbrev n7014 : ℕ := 262144
abbrev b7014 : ℕ := 131071
abbrev midLo7014 : ℕ := 1401
abbrev midHi7014 : ℕ := 3539

/-- Shifted-basis degree bound `λ = (n + k - 2 T) * (d - t) + k * t` matching `contact_bound.py`. -/
def lamMode1 (T k : ℕ) (L0 : Cap4) : ℕ :=
  (n7014 + k - 2 * T) * (L0.1 - L0.2.1) + k * L0.2.1

/-- Core Mode 1 isolated-jet multiplier scaled by `10000`:
`ceil(10000 * max(89 / 10, 4 * (1 + ε) / ε²))` where `ε = 1 - 1000 * λ / (129 * p7000)`.
Valid whenever `1000 * lamMode1 T k L0 < 129 * p7000`. -/
def Kcost1 (T k : ℕ) (L0 : Cap4) : ℕ :=
  let lam : ℕ := lamMode1 T k L0
  let D : ℕ := 129 * p7000
  let num : ℕ := D - 1000 * lam
  max 89000 ((40000 * D * (D + num) + num * num - 1) / (num * num))

lemma scaled_max_le_Kcost1 (T k : ℕ) (L0 : Cap4)
    (heps : 1000 * lamMode1 T k L0 < 129 * p7000) :
    let ε : ℚ := 1 - (1000 * (lamMode1 T k L0 : ℚ)) / (129 * (p7000 : ℚ))
    (10000 : ℚ) * max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) ≤ (Kcost1 T k L0 : ℚ) := by
  intro ε
  unfold Kcost1
  dsimp only
  set lam := lamMode1 T k L0
  set D : ℕ := 129 * p7000
  set num : ℕ := D - 1000 * lam
  have hnum_pos : 0 < num := by omega
  have hD_pos : (0 : ℚ) < (D : ℚ) := by
    change (0 : ℚ) < ((129 * 2130706433 : ℕ) : ℚ)
    norm_num
  have hnum_q : (num : ℚ) = (D : ℚ) - 1000 * (lam : ℚ) := by
    have hle : 1000 * lam ≤ D := le_of_lt heps
    have h1 : ((D - 1000 * lam : ℕ) : ℚ) = (D : ℚ) - ((1000 * lam : ℕ) : ℚ) := Nat.cast_sub hle
    simpa [num] using h1
  have hnum_pos_q : (0 : ℚ) < (num : ℚ) := Nat.cast_pos.mpr hnum_pos
  have hε_eq : ε = (num : ℚ) / (D : ℚ) := by
    dsimp only [ε]
    rw [show (129 * (p7000 : ℚ)) = (D : ℚ) by push_cast [D]; ring]
    rw [hnum_q]
    field_simp [ne_of_gt hD_pos]
    rfl
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 10000)]
  refine max_le_max (by norm_num) ?_
  have hrhs_eq : (10000 : ℚ) * (4 * (1 + ε) / ε ^ 2) =
      ((40000 * D * (D + num) : ℕ) : ℚ) / ((num * num : ℕ) : ℚ) := by
    rw [hε_eq]
    push_cast
    field_simp [ne_of_gt hD_pos, ne_of_gt hnum_pos_q]
    ring
  rw [hrhs_eq]
  have hnn_pos : 0 < num * num := Nat.mul_pos hnum_pos hnum_pos
  have hceil : 40000 * D * (D + num) ≤
      ((40000 * D * (D + num) + num * num - 1) / (num * num)) * (num * num) := by
    have hdiv := Nat.div_add_mod (40000 * D * (D + num) + num * num - 1) (num * num)
    have hmod := Nat.mod_lt (40000 * D * (D + num) + num * num - 1) hnn_pos
    rw [mul_comm] at hdiv
    omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hnn_pos)]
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
For every anchored model/family `(M, F)` at `T = 179244` (`H = 34727`, `1401 ≤ M.overhead ≤ 3539`),
every generically isolated non-vertical nonconstant-value curve `C` satisfying
`IsolatedCurve22J_7014`, and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ Kcost1 179244 (131071 + M.overhead.toNat) L0 * deg4Cap C L0`. -/
def IsolatedJet22JSpec7014 : Prop :=
  ∀ {u del} (M : P1.ModelAt 34727 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179244 M Γ),
    1401 ≤ M.overhead → M.overhead ≤ 3539 →
    ∀ (L0 : Cap4) (C : Ideal Poly4),
      IsolatedCurve22J_7014 179244 (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jetPoint M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost1 179244 (131071 + M.overhead.toNat) L0 : ℚ) * deg4Cap C L0

end
end Koala7014.IsolatedJet22J
