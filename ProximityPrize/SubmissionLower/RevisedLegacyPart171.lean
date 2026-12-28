import ProximityPrize.SubmissionLower.LegacyPart068
import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart170
set_option linter.all false
set_option Elab.async false

section AgMerge_LegacyPart171
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace Koala7014.IsolatedJet22J
open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap)
abbrev n7014 : ℕ := 262144
def lamMode1 (_T k : ℕ) (L0 : Cap4) : ℕ :=
  (k-121358)*(L0.1-L0.2.1)+235368 + k*L0.2.1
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
  have hnum_pos : 0 < num := Nat.sub_pos_of_lt heps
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
structure IsolatedCurve22J_7014 (T k : ℕ) (L0 : Cap4) (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  chamber : Chamber4 L0
  cap_pos : 1 ≤ L0.1
  eps_pos : 1000 * lamMode1 T k L0 < 129 * p7000

  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C

  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C

  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000


  isolated :
    ∃ (s : Fin 3 → Cap4) (P : Fin 3 → Poly3Z),
      (∀ i, Chamber4 (s i)) ∧
      (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3 ∧
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2 ∧
      (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 ≤ L0.2.2.1 + 1 ∧
      (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 ≤ L0.2.2.2 + 3 ∧
      (∀ i, ∀ m ∈ (P i).support, m ∈ Support4Cap3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) ∧
      (Ideal.span {P 0, P 1, P 2}).IsMinimalPrime (C.map toPoly3Z)
end
end Koala7014.IsolatedJet22J
end
end AgMerge_LegacyPart171

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace Koala7014.RevisedJet22J
open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap)
abbrev n7014 : ℕ := 262144
def lamMode1 (_T k : ℕ) (L0 : Cap4) : ℕ :=
  (k-121344)*(L0.1-L0.2.1)+235362 + k*L0.2.1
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
  have hnum_pos : 0 < num := Nat.sub_pos_of_lt heps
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
structure IsolatedCurve22J_7014 (T k : ℕ) (L0 : Cap4) (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  chamber : Chamber4 L0
  cap_pos : 1 ≤ L0.1
  eps_pos : 1000 * lamMode1 T k L0 < 129 * p7000

  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C

  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C

  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000


  isolated :
    ∃ (s : Fin 3 → Cap4) (P : Fin 3 → Poly3Z),
      (∀ i, Chamber4 (s i)) ∧
      (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3 ∧
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2 ∧
      (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 ≤ L0.2.2.1 + 1 ∧
      (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 ≤ L0.2.2.2 + 3 ∧
      (∀ i, ∀ m ∈ (P i).support, m ∈ Support4Cap3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) ∧
      (Ideal.span {P 0, P 1, P 2}).IsMinimalPrime (C.map toPoly3Z)
end
end Koala7014.RevisedJet22J
end
