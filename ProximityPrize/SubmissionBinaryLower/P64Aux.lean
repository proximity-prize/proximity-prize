import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.P64GSGeneric
set_option Elab.async false

/-!
# Lemma S_t: the near-power auxiliary (PROOF.md 4.6)

For a factor `R` and `t, q ≥ 1` with `(q + j_t)·Con_t < q·M(tw - A)`, the generic interpolation
kernel (`P64GS`, one multiplicity `φ_i = tμ_i - 1` per line) gives a nonzero `Ψ` with
`wdeg Ψ ≤ W = tw - A`, `deg_Y Ψ ≤ j_t = ⌊W/D⌋`, `d_Ψ < q + j_t` and order at least `φ_i` on every
line. The kernel box is the Lemma E box with `DZ = q + j_t`, so it has at least `q·M(W)` unknowns
and at most `(q + j_t)·Con_t` equations. Writing `Ψ = R^a·Ψ'` with `R ∤ Ψ'`, `a < t`, and every
dangerous slope kills `Ψ'`; Lemma R then bounds the dangerous slopes by
`j_t·d + h·(q + j_t - 1)`.

`StGood` is (3.2) with `t·h ≤ q` and `q + n ≤ 4·DZ` (so `q + j_t ≤ 4·DZ`), which gives the class-3
row `h(4·DZ - 1) + (4w/D)·d` of the ledger.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Aux

open Polynomial BCHKSSubstitutionVanish P64LineOrder P64Cofactor P64GS P64Light

/-- `2·Σ_{t < φ} (φ - t) = φ(φ + 1)`. -/
lemma two_mul_sum_range_sub (φ : ℕ) : 2 * ∑ t ∈ Finset.range φ, (φ - t) = φ * (φ + 1) := by
  induction φ with
  | zero => simp
  | succ φ ih =>
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun t => (φ - t) + 1)
        (fun t ht => by rw [Finset.mem_range] at ht; omega), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_sub_cancel_left]
      nlinarith [ih]

lemma sum_range_sub (φ : ℕ) : ∑ t ∈ Finset.range φ, (φ - t) = φ * (φ + 1) / 2 := by
  rw [← two_mul_sum_range_sub, Nat.mul_div_cancel_left _ (by norm_num)]

lemma card_conIndex_le (p : GSParams) :
    Fintype.card (ConIndex p) ≤ p.DZ * ∑ i : Fin p.n, p.m i * (p.m i + 1) / 2 := by
  rw [card_conIndex, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sum_range_sub, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_comm p.DZ]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- The parameters of the auxiliary interpolation. -/
def auxParams (φ : Fin 2097152 → ℕ) (W q : ℕ) (hφ : ∀ i, φ i ≤ q + W / 1048575)
    (hq : 1 ≤ q) : GSParams where
  n := 2097152
  k := 1048575
  m := φ
  DX := W + 1
  DY := W / 1048575 + 1
  DZ := q + W / 1048575
  hmDZ := hφ
  hDYDZ := by omega
  hDZpos := by omega

lemma card_var_ge (φ : Fin 2097152 → ℕ) (W q : ℕ) (hφ : ∀ i, φ i ≤ q + W / 1048575)
    (hq : 1 ≤ q) : q * P64Surf.Mbox W ≤ Fintype.card (VarIndex (auxParams φ W q hφ hq)) := by
  rw [card_varIndex]
  change q * P64Surf.Mbox W ≤ ∑ j ∈ Finset.range (W / 1048575 + 1),
    (W + 1 - 1048575 * j) * (q + W / 1048575 - j)
  unfold P64Surf.Mbox
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjW : j * 1048575 ≤ W := (Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
  rw [show W - 1048575 * j + 1 = W + 1 - 1048575 * j by omega, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The cast of a truncated difference dominates the integer difference. -/
lemma sub_cast_ge (x y : ℕ) : (x : ℤ) - 1 - y ≤ ((x - 1 - y : ℕ) : ℤ) := by omega

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
local notation "yzd" => P64Caps.YZ.yzSupportDegree




end P64Aux
end ProximityPrize.SubmissionBinaryLower
