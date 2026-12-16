import ProximityPrize.SubmissionBinaryLower.P64C6Bessel
set_option Elab.async false

-- merged module P64C6Uniform
section Merged_P64C6Uniform
set_option Elab.async false

/-!
# Uniform line weights for the positive-bias class

Weights `4h` and spatial coefficient `4*sum(mu)+beta` give an integral
parameter choice. A coarse numerical bound leaves ample room in the ledger.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Uniform

open P64C6Scale

def parameter (h q Q β : ℕ) : ℕ := 8 * h * Q / β + 4 * q * h + 1

lemma parameter_pos (h q Q β : ℕ) : 0 < parameter h q Q β := by
  exact Nat.succ_pos _

lemma parameter_weight (h q Q β : ℕ) : q * (4 * h) < parameter h q Q β := by
  calc q * (4 * h) = 4 * q * h := by ring
    _ ≤ 8 * h * Q / β + 4 * q * h := Nat.le_add_left _ _
    _ < parameter h q Q β := Nat.lt_succ_self _

lemma parameter_above (h q Q β : ℕ) (hβ : 0 < β) : 8 * h * Q < β * parameter h q Q β := by
  have hm := Nat.mod_lt (8 * h * Q) hβ
  calc 8 * h * Q = β * (8 * h * Q / β) + (8 * h * Q) % β := (Nat.div_add_mod _ _).symm
    _ < β * (8 * h * Q / β) + β := Nat.add_lt_add_left hm _
    _ = β * (8 * h * Q / β + 1) := by ring
    _ ≤ β * parameter h q Q β := Nat.mul_le_mul_left β (by unfold parameter; omega)

theorem leading_positive {ι : Type*} [Fintype ι] (h q d Q β : ℕ) (μ : ι → ℕ)
    (hh : 0 < h) (hβ : 0 < β)
    (hQ : (Q : ℤ) = ∑ i, ((d : ℤ) - q * μ i)) :
    (∑ i, quadraticCost q d (parameter h q Q β) (4 * h) (μ i)) <
      6 * (h : ℤ) * (4 * (∑ i, μ i) + β) * parameter h q Q β := by
  let E := parameter h q Q β
  have heq : ∀ i, quadraticCost q d E (4 * h) (μ i) =
      24 * (h : ℤ) * E * μ i + 48 * (h : ℤ) ^ 2 * ((d : ℤ) - q * μ i) := by
    intro i
    unfold quadraticCost
    push_cast
    ring
  change (∑ i, quadraticCost q d E (4 * h) (μ i)) < _
  rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hQ]
  have hp : 8 * (h : ℤ) * Q < β * E := by exact_mod_cast parameter_above h q Q β hβ
  have hmul := mul_lt_mul_of_pos_left hp (show 0 < 6 * (h : ℤ) by positivity)
  push_cast
  nlinarith

/-- The retained slopes fit a `16*n*d` charge at the protected radius. -/
theorem retained_numerical (h q d Q β n N c : ℕ)
    (hh : 0 < h) (hβ : 1000 * h ≤ β) (hd : 1 ≤ d) (hqh : q * h ≤ d)
    (hQ : Q ≤ n * d) (hn : 625 ≤ n) (hN : N ≤ 500000)
    (hc : c * β ≤ h * (2 * N) * parameter h q Q β) : c ≤ 16 * n * d := by
  let k := 8 * h * Q / β
  let E := parameter h q Q β
  have hk : 1000 * k ≤ 8 * Q := by
    apply le_of_mul_le_mul_left (a := h) ?_ hh
    calc h * (1000 * k) = (1000 * h) * k := by ring
      _ ≤ β * k := Nat.mul_le_mul_right k hβ
      _ ≤ 8 * h * Q := Nat.mul_div_le _ _
      _ = h * (8 * Q) := by ring
  have hE : 1000 * E ≤ 8 * Q + 1000 * (4 * q * h + 1) := by
    change 1000 * (k + 4 * q * h + 1) ≤ _
    omega
  have hcard : 1000 * c ≤ 2 * N * E := by
    apply le_of_mul_le_mul_left (a := h) ?_ hh
    calc h * (1000 * c) = c * (1000 * h) := by ring
      _ ≤ c * β := Nat.mul_le_mul_left c hβ
      _ ≤ h * (2 * N) * E := hc
      _ = h * (2 * N * E) := by ring
  have hinside : 8 * Q + 1000 * (4 * q * h + 1) ≤ 16 * n * d := by
    have h1 := Nat.mul_le_mul_left 8 hQ
    have h2 : 1000 * (4 * q * h + 1) ≤ 5000 * d := by nlinarith
    have h3 : 5000 * d ≤ 8 * n * d := Nat.mul_le_mul_right d (by omega)
    nlinarith
  have htotal : 1000000 * c ≤ 1000000 * (16 * n * d) := by
    calc 1000000 * c = 1000 * (1000 * c) := by ring
      _ ≤ 1000 * (2 * N * E) := Nat.mul_le_mul_left 1000 hcard
      _ = (2 * N) * (1000 * E) := by ring
      _ ≤ (2 * N) * (8 * Q + 1000 * (4 * q * h + 1)) := Nat.mul_le_mul_left _ hE
      _ ≤ _ := Nat.mul_le_mul (by omega) hinside
  exact le_of_mul_le_mul_left htotal (by norm_num)

end P64C6Uniform
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Uniform

-- merged module P64C6Retained
section Merged_P64C6Retained
set_option Elab.async false

/-!
# Retained curves in the positive-bias class

This statement allows arbitrary polynomial lines of parameter degree at most
`q`. The excess-agreement variable accounts for the Frobenius-twisted case.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Retained

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Bessel P64C6Uniform
  BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma outer_weight_le (R : Tri) (hR : R ≠ 0) (q d : ℕ) (hw : WtLE 0 q 1 d R) :
    q * R.natDegree ≤ d := by
  have hb : R.coeff R.natDegree ≠ 0 := by simpa using Polynomial.leadingCoeff_ne_zero.mpr hR
  obtain ⟨a, ha⟩ := Polynomial.nonempty_support_iff.mpr hb
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
  have h := hw a R.natDegree l (Polynomial.mem_support_iff.mp hl)
  omega

theorem card_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d n N β : ℕ) (hq : 0 < q) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (hlines : Fintype.card ι ≤ n) (hn : 625 ≤ n) (hN : 0 < N) (hNcap : N ≤ 500000)
    (hβ : 1000 * R.natDegree ≤ β) (hβN : β ≤ 4 * R.natDegree * N)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (excess : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hdefect : ∀ z ∈ S, normalDefect R ω y (A z) w D ≤ N + excess z)
    (hbias : ∀ z ∈ S, (β : ℤ) + 4 * R.natDegree * excess z ≤
      bias (fun _ => 4 * R.natDegree) (A z) (4 * (∑ i, lineOrd R (ω i) (y i)) + β)) :
    S.card ≤ 16 * n * d := by
  classical
  let h := R.natDegree
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  let Q := ∑ i, (d - q * μ i)
  let U := 4 * (∑ i, μ i) + β
  let E := parameter h q Q β
  have hqh : q * h ≤ d := outer_weight_le R hirr.ne_zero q d hRyz
  have hqd : ∀ i, q * μ i ≤ d := fun i =>
    (Nat.mul_le_mul_left q (lineOrd_le_natDegree_of_irreducible hirr hh (ω i) (y i))).trans hqh
  have hQ : (Q : ℤ) = ∑ i, ((d : ℤ) - q * μ i) := by
    dsimp only [Q]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sub (hqd i), Nat.cast_mul]
  have hQle : Q ≤ n * d := by
    calc Q ≤ ∑ _ : ι, d := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
      _ = Fintype.card ι * d := by simp
      _ ≤ n * d := Nat.mul_le_mul_right d hlines
  have hβpos : 0 < β := by dsimp [h] at *; omega
  have hU : 0 < U := by dsimp [U]; omega
  have hb : ∀ z ∈ S, 0 < bias (fun _ => 4 * h) (A z) U := by
    intro z hz
    have hb0 := hbias z hz
    have hx : (0 : ℤ) ≤ 4 * R.natDegree * excess z := by positivity
    have hβ0 : (0 : ℤ) < β := by exact_mod_cast hβpos
    change 0 < bias (fun _ => 4 * R.natDegree) (A z) U
    dsimp [U, μ]
    linarith
  have hslope : ∀ z ∈ S, 2 * (β : ℤ) * normalDefect R ω y (A z) w D ≤
      (2 * N : ℕ) * bias (fun _ => 4 * h) (A z) U := by
    intro z hz
    have hn0 := hdefect z hz
    have hb0 := hbias z hz
    have hβN' : (β : ℤ) ≤ 4 * R.natDegree * N := by exact_mod_cast hβN
    have h1 := mul_le_mul_of_nonneg_left hn0 (show 0 ≤ 2 * (β : ℤ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hβN' (Nat.cast_nonneg (excess z))
    have h3 := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 2 * (N : ℤ) by positivity)
    dsimp [h, U, μ]
    push_cast
    nlinarith
  have hc := weighted_orders_le R hirr D w q d U E (2 * N) hRw hRyz ω y hy
    (fun _ => 4 * h) hU (parameter_pos h q Q β) (by positivity)
    (fun _ => parameter_weight h q Q β)
    (leading_positive h q d Q β μ (by dsimp [h]; omega) hβpos hQ)
    S P A (fun _ => β) hP hcurve hderiv hμ hmatch hb hslope
  have hc' : S.card * β ≤ h * (2 * N) * E := by simpa using hc
  have hd : 1 ≤ d := by
    have hp : 0 < q * h := Nat.mul_pos hq (by dsimp [h]; omega)
    omega
  exact retained_numerical h q d Q β n N S.card (by dsimp [h]; omega) hβ hd hqh
    hQle hn hNcap hc'

end P64C6Retained
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Retained
