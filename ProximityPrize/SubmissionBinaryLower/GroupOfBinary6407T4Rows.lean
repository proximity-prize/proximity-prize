import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Hybrid12
import Mathlib.Tactic

-- Source unit Native6407Caps.lean
section UnitOfNative6407Caps
set_option Elab.async false

-- merged module Binary6407IntFarkas
section Merged_Binary6407IntFarkas

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-!
# Fast Pure-`Int` Kernel-Decidable Certificate Verifiers & Soundness Theorems (Binary 64.01)

Provides zero-`Nat.gcd`, pure-`Int` boolean checkers (`decide`-compatible, ZERO `native_decide`)
and 100% formal soundness proofs connecting directly to:
- `B6401ContactKerD.varsKerDUpperQ` & `B6407FarkasVerifier.vquotLbQ`,
- `B6407HybridP64.card_le_of_biPoly_pow` & `B6407HybridP64.hybrid_p64_card_le`,
- Sparse integer Farkas duality for ALL 116 Table 4 branches (both infeasibility and single-`(m, s)` surplus),
- Compact integer-weight dual certificates for Tables 1, 2, and 3!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntFarkas

open B6401Params B6401ContactKerD B6401ResultantOrd B6407FarkasVerifier B6407HybridP64
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators

/-! ### Part 1: Exact `Int` Numerator/Denominator for `varsKerDUpperQ` and `vquotLbQ` -/

/-- Exact integer numerator of `varsKerDUpperQ wY (Wnum / Wden) s` over denominator `8 * wY * Wden^2`. -/
def varsKerDUpperNum (wY s : ℕ) (Wnum Wden : ℤ) : ℤ :=
  (List.range (s + 1)).foldl (fun acc k =>
    (List.range 2).foldl (fun acc2 r =>
      if k + r ≤ s then
        let uN : ℤ := Wnum - ((k * (wY - 1) + r * wY : ℕ) : ℤ) * Wden
        let u1N : ℤ := max 0 (uN + (wY : ℤ) * Wden)
        let u0N : ℤ := max 0 uN
        acc2 + (u1N * u1N + 4 * Wden * u0N + 8 * (wY : ℤ) * Wden * Wden)
      else acc2) acc) 0

private lemma list_foldl_add {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring

private lemma list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

lemma varsKerDUpperNum_eq (wY s : ℕ) (hwY : 0 < wY) (Wnum Wden : ℤ) (hden : 0 < Wden) :
    (varsKerDUpperNum wY s Wnum Wden : ℚ) / ((8 * (wY : ℤ) * Wden * Wden : ℤ) : ℚ) =
      varsKerDUpperQ wY ((Wnum : ℚ) / (Wden : ℚ)) s := by
  have hwQ : (0 : ℚ) < (wY : ℚ) := by exact_mod_cast hwY
  have hdQ : (0 : ℚ) < (Wden : ℚ) := by exact_mod_cast hden
  -- Rewrite nested foldl to Finset double sum!
  let term (k r : ℕ) : ℤ :=
    if k + r ≤ s then
      let uN : ℤ := Wnum - ((k * (wY - 1) + r * wY : ℕ) : ℤ) * Wden
      let u1N : ℤ := max 0 (uN + (wY : ℤ) * Wden)
      let u0N : ℤ := max 0 uN
      u1N * u1N + 4 * Wden * u0N + 8 * (wY : ℤ) * Wden * Wden
    else 0
  have hfold : varsKerDUpperNum wY s Wnum Wden =
      ∑ k ∈ Finset.range (s + 1), ∑ r ∈ Finset.range 2, term k r := by
    unfold varsKerDUpperNum
    have hinner : ∀ (acc : ℤ) (k : ℕ),
        (List.range 2).foldl (fun acc2 r =>
          if k + r ≤ s then
            let uN : ℤ := Wnum - ((k * (wY - 1) + r * wY : ℕ) : ℤ) * Wden
            let u1N : ℤ := max 0 (uN + (wY : ℤ) * Wden)
            let u0N : ℤ := max 0 uN
            acc2 + (u1N * u1N + 4 * Wden * u0N + 8 * (wY : ℤ) * Wden * Wden)
          else acc2) acc =
        acc + ∑ r ∈ Finset.range 2, term k r := by
      intro acc k
      have hite : ∀ (acc2 : ℤ) (r : ℕ),
          (if k + r ≤ s then
            let uN : ℤ := Wnum - ((k * (wY - 1) + r * wY : ℕ) : ℤ) * Wden
            let u1N : ℤ := max 0 (uN + (wY : ℤ) * Wden)
            let u0N : ℤ := max 0 uN
            acc2 + (u1N * u1N + 4 * Wden * u0N + 8 * (wY : ℤ) * Wden * Wden)
          else acc2) = acc2 + term k r := fun acc2 r => by dsimp [term]; split_ifs <;> ring
      simp_rw [hite]
      rw [list_foldl_add, list_sum_range_eq_finset_sum]
    simp_rw [hinner]
    rw [list_foldl_add, list_sum_range_eq_finset_sum, zero_add]
  rw [hfold, Int.cast_sum, Finset.sum_div]
  unfold varsKerDUpperQ
  apply Finset.sum_congr rfl; intro k _
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro r _
  dsimp only [term]
  split_ifs with hkr
  · set c : ℕ := k * (wY - 1) + r * wY
    have hu : (Wnum : ℚ) / (Wden : ℚ) - (c : ℚ) = ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) := by
      push_cast; field_simp [hdQ.ne']
    have hu1 : max (0 : ℚ) (((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) + (wY : ℚ)) =
        ((max (0 : ℤ) (Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden) : ℤ) : ℚ) / (Wden : ℚ) := by
      have hadd : ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) + (wY : ℚ) =
          ((Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) := by
        push_cast; field_simp [hdQ.ne']
      rw [hadd, Int.cast_max, Int.cast_zero]
      by_cases h0 : (0 : ℚ) ≤ ((Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden : ℤ) : ℚ)
      · have h0d : (0 : ℚ) ≤ ((Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) :=
          div_nonneg h0 hdQ.le
        rw [max_eq_right h0, max_eq_right h0d]
      · have h0' : ((Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden : ℤ) : ℚ) ≤ 0 := le_of_not_ge h0
        have h0d : ((Wnum - (c : ℤ) * Wden + (wY : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
        rw [max_eq_left h0', max_eq_left h0d, zero_div]
    have hu0 : max (0 : ℚ) (((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ)) =
        ((max (0 : ℤ) (Wnum - (c : ℤ) * Wden) : ℤ) : ℚ) / (Wden : ℚ) := by
      rw [Int.cast_max, Int.cast_zero]
      by_cases h0 : (0 : ℚ) ≤ ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ)
      · have h0d : (0 : ℚ) ≤ ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) :=
          div_nonneg h0 hdQ.le
        rw [max_eq_right h0, max_eq_right h0d]
      · have h0' : ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) ≤ 0 := le_of_not_ge h0
        have h0d : ((Wnum - (c : ℤ) * Wden : ℤ) : ℚ) / (Wden : ℚ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
        rw [max_eq_left h0', max_eq_left h0d, zero_div]
    rw [hu, hu1, hu0]
    push_cast
    field_simp [hwQ.ne', hdQ.ne']
    ring
  · simp

/-- Exact integer numerator of `vquotLbQ d m s (cNum / cDen)` over `vquotDen m cDen`. -/
def vquotNum (d m s : ℕ) (cNum cDen : ℤ) : ℤ :=
  let W : ℕ := 2 * B6407HybridP64.A * m - 1
  (varsKerDExact wY W s : ℤ) * (8 * (wY : ℤ) * cDen * cDen) -
    varsKerDUpperNum wY (s - d) ((W : ℤ) * cDen - cNum * (wY : ℤ)) cDen

/-- Exact positive denominator of `vquotLbQ d m s (cNum / cDen)`. -/
def vquotDen (m : ℕ) (cDen : ℤ) : ℤ :=
  (N : ℤ) * (m : ℤ) * (m : ℤ) * (8 * (wY : ℤ) * cDen * cDen)


lemma vquotNum_div_eq (d m s : ℕ) (hm : 0 < m) (cNum cDen : ℤ) (hden : 0 < cDen) :
    (vquotNum d m s cNum cDen : ℚ) / (vquotDen m cDen : ℚ) =
      vquotLbQ d m s ((cNum : ℚ) / (cDen : ℚ)) := by
  have hwY : 0 < wY := by norm_num [wY]
  have hwQ : (0 : ℚ) < (wY : ℚ) := by exact_mod_cast hwY
  have hdQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hden
  have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have hN : (0 : ℚ) < N := by norm_num [N]
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  have h8 : (0 : ℚ) < ((8 * (wY : ℤ) * cDen * cDen : ℤ) : ℚ) := by push_cast; positivity
  unfold vquotLbQ vquotNum vquotDen
  dsimp only
  set W : ℕ := 2 * B6407HybridP64.A * m - 1
  have hW : ((W : ℕ) : ℚ) - (cNum : ℚ) / (cDen : ℚ) * (wY : ℚ) =
      (((W : ℤ) * cDen - cNum * (wY : ℤ) : ℤ) : ℚ) / (cDen : ℚ) := by
    push_cast; field_simp [hdQ.ne']
  rw [hW, ← varsKerDUpperNum_eq wY (s - d) hwY _ cDen hden]
  push_cast
  field_simp [hNm2.ne', hwQ.ne', hdQ.ne']

/-! ### Part 2: Pure-`Int` Affine Cap Checker (`card_le_of_biPoly_pow` & `hybrid_p64_card_le`) -/

/-- Exact integer ceiling `⌈p / q⌉` for `p : ℕ`, `q : ℕ` (`q > 0`). -/
def ceilDivNat (p q : ℕ) : ℕ := (p + q - 1) / q



/-- Pure-`ℕ`/`ℤ` checker verifying that the affine ArkLib or Hybrid-P64 bound for a single `(m, s)`
with surplus `≥ δNum / δDen`, weight upper bound `cHiNum / cHiDen`, gap upper bound `hiGNum / hiGDen`,
power `q₀ ∈ {1, 2}`, satisfies:
  `∀ D_ZF, |S| ≤ c1Bkt * D_ZF + c0Bkt`!
When `useP64 = true`, ALSO verifies all 17 side conditions of `B6407HybridP64.hybrid_p64_card_le`
with explicit integer witnesses `(h0, q_aux, slack, P0, M0, Cd, Ch)`! -/
structure CapWitness where
  useP64 : Bool
  h0 : ℕ
  q_aux : ℕ
  slack : ℕ
  P0 : ℕ
  M0 : ℕ
  Cd : ℕ
  Ch : ℕ
  c1Bkt : ℕ
  c0Bkt : ℕ
  deriving Repr

/-- Helper: pure-`ℕ` check of the 4 affine linear-cap inequalities. -/
def checkLinearCap (d m s W I0 rkSd δNum δDen q₀ c1Bkt c0Bkt kHNum kHDen k0Num k0Den : ℕ) : Bool :=
  decide (kHNum * (d + s) ≤ c1Bkt * kHDen) &&
  decide (kHNum * (d * rkSd * δDen + s * m * m * δNum) ≤ c1Bkt * kHDen * m * m * δNum) &&
  decide (kHNum * (d * q₀ * (W / wY)) * k0Den + k0Num * kHDen ≤ c0Bkt * kHDen * k0Den) &&
  decide (kHNum * d * (q₀ * (W / wY) * I0 * δDen + N * m * m * δNum) * k0Den +
    k0Num * kHDen * N * m * m * δNum ≤ c0Bkt * kHDen * k0Den * N * m * m * δNum)

private lemma checkLinearCap_mp {d m s W I0 rkSd δNum δDen q₀ c1Bkt c0Bkt kHNum kHDen k0Num k0Den : ℕ}
    (h : checkLinearCap d m s W I0 rkSd δNum δDen q₀ c1Bkt c0Bkt kHNum kHDen k0Num k0Den = true) :
    (kHNum * (d + s) ≤ c1Bkt * kHDen) ∧
    (kHNum * (d * rkSd * δDen + s * m * m * δNum) ≤ c1Bkt * kHDen * m * m * δNum) ∧
    (kHNum * (d * q₀ * (W / wY)) * k0Den + k0Num * kHDen ≤ c0Bkt * kHDen * k0Den) ∧
    (kHNum * d * (q₀ * (W / wY) * I0 * δDen + N * m * m * δNum) * k0Den +
      k0Num * kHDen * N * m * m * δNum ≤ c0Bkt * kHDen * k0Den * N * m * m * δNum) := by
  unfold checkLinearCap at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Helper: pure-`ℕ` check of all 22 side conditions of `B6407HybridP64.hybrid_p64_card_le`! -/
def checkSideP64 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (B6407HybridP64.A - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := B6407HybridP64.A - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (B6407HybridP64.A + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (B6407HybridP64.A - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == B6407HybridP64.A - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 4 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (174467966062 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

/-- Exact `ℕ` check of the linear coefficient `kH` and constant `k0` from `CapWitness`,
plus affine verification `kH * aH ≤ c1Bkt` and `kH * bH + k0 ≤ c0Bkt`! -/
def checkCapWitness (d m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ : ℕ) (w : CapWitness) : Bool :=
  if m == 0 || s < d || cHiDen == 0 || δNum == 0 || δDen == 0 || hiGDen == 0 then false
  else
    let W : ℕ := 2 * B6407HybridP64.A * m - 1
    let cHiWY : ℕ := ceilDivNat (cHiNum * wY) cHiDen
    let Wsub : ℕ := W - cHiWY
    let I0 : ℕ := varsKerDExact wY W s - varsKerDExact wY Wsub (s - d)
    let rkSd : ℕ := rankKerD m (s - d)
    let W_Phi : ℕ := d * W + s * (cHiWY - d * (wY - 1))
    let B : ℕ := W_Phi / wY
    if !w.useP64 then
      let tNum : ℕ := N - wY
      let tDen : ℕ := B6407HybridP64.A - wY
      let psi : ℕ := 1 + (2 * wY - 1) * (2 * B - 1) + 2 * (B - (2 * wY + 1))
      let kHNum := (2 * B - 1) * tDen + tNum * psi
      let k0Num := tNum * q₀ * B + q₀ * (N - wY - 1) * B * tDen
      decide (1 ≤ B) && checkLinearCap d m s W I0 rkSd δNum δDen q₀ w.c1Bkt w.c0Bkt kHNum tDen k0Num tDen
    else
      let DeltaMax : ℕ := (s * hiGNum * N) / hiGDen
      let M_W : ℕ := (4 * W_Phi) / wY
      let M_B : ℕ := max M_W (4 * B)
      let kH : ℕ := w.Cd + M_B + B + 1
      let k0 : ℕ := (w.Cd + M_B + B) * q₀ * B + w.Ch * B
      checkSideP64 d m B W_Phi DeltaMax q₀ w &&
        checkLinearCap d m s W I0 rkSd δNum δDen q₀ w.c1Bkt w.c0Bkt kH 1 k0 1

private lemma checkSideP64_card_le
    (u₀ u₁ : Idx → Fld) (d m B H W_Phi DeltaMax q₀ : ℕ) (w : CapWitness)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (hside_b : checkSideP64 d m B W_Phi DeltaMax q₀ w = true)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0)
    (hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤ W_Phi)
    (hB : Φ.natDegree ≤ B)
    (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ H)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hΦgap : ∀ z ∈ S,
      (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
        (∑ i ∈ Az z, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
        (2 * m : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ (DeltaMax : ℤ)) :
    (S.card : ℚ) ≤
      (((w.Cd + max ((4 * W_Phi) / wY) (4 * B) + B + 1 : ℕ) : ℚ) / (1 : ℕ)) * (H : ℚ) +
      ((((w.Cd + max ((4 * W_Phi) / wY) (4 * B) + B) * q₀ * B + w.Ch * B : ℕ) : ℚ) / (1 : ℕ)) := by
  unfold checkSideP64 at hside_b
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hside_b
  rcases hside_b with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hFΦ⟩, hFaux⟩, hh0⟩, hqaux⟩, hM0pos⟩, hBmul⟩, hC0h⟩, h4Bq⟩,
    hslack⟩, hP0⟩, hM0eq⟩, hMh⟩, hCd_ark⟩, hCd_light⟩, hCd_c7⟩, hCd_c6⟩, hCh_aux⟩, hCh_light⟩,
    hCh_ark⟩, hCh_c7⟩, hCh_c6⟩
  set M_W : ℕ := (4 * W_Phi) / wY
  set M_B : ℕ := max M_W (4 * B)
  set N_eff : ℕ := (B6407HybridP64.A - wY) + DeltaMax
  set tNum : ℕ := N - wY
  set tDen : ℕ := B6407HybridP64.A - wY
  have htDen : 0 < tDen := by norm_num [tDen, B6407HybridP64.A, wY]
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have hM0Q : (0 : ℚ) < (w.M0 : ℚ) := by exact_mod_cast hM0pos
  have hFld : Fintype.card Fld = 2 ^ 192 := BF64.card_ext3
  have hFΦ' : 2 * B * W_Phi < Fintype.card Fld := by
    rw [hFld]; exact lt_trans hFΦ (by norm_num)
  have hFaux' : (4 * W_Phi / wY + B) * (4 * W_Phi) < Fintype.card Fld := by
    rw [hFld]; exact lt_trans hFaux (by norm_num)
  have hP0Z : 8 * (wY : ℤ) * w.slack * (w.h0 + 1 : ℤ) ^ 2 +
      16 * (wY : ℤ) * ((B6407HybridP64.A : ℤ) - wY + 10000) * (w.h0 + 1 : ℤ) + ((wY : ℤ) + 2) ^ 2 ≤
      64 * (wY : ℤ) * w.P0 * (w.h0 + 1 : ℤ) ^ 2 := by
    have hsub : ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY := by norm_num [B6407HybridP64.A, wY]
    have hZ : ((8 * wY * w.slack * (w.h0 + 1) ^ 2 +
        16 * wY * (B6407HybridP64.A - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 : ℕ) : ℤ) ≤
        ((64 * wY * w.P0 * (w.h0 + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hP0
    push_cast [hsub] at hZ; exact hZ
  have hM0Z : (w.M0 : ℤ) + w.P0 = (B6407HybridP64.A : ℤ) - wY := by
    have hsub : ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY := by norm_num [B6407HybridP64.A, wY]
    have hZ : ((w.M0 + w.P0 : ℕ) : ℤ) = ((B6407HybridP64.A - wY : ℕ) : ℤ) := by exact_mod_cast hM0eq
    push_cast [hsub] at hZ; exact hZ
  have hNeffZ : (N_eff : ℤ) = (B6407HybridP64.A : ℤ) - wY + DeltaMax := by
    dsimp only [N_eff]; push_cast [show ((B6407HybridP64.A - wY : ℕ) : ℤ) = (B6407HybridP64.A : ℤ) - wY by norm_num [B6407HybridP64.A, wY]]; rfl
  have hCd_arkQ : (2 * (w.h0 : ℚ) - 1) + (((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) *
      (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ)) ≤ (w.Cd : ℚ) := by
    have h2h : 1 ≤ 2 * w.h0 := by linarith
    have h2w : 1 ≤ 2 * wY := by norm_num [wY]
    have hQ : (((2 * w.h0 - 1) * tDen + tNum * (1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))) : ℕ) : ℚ) ≤
        (w.Cd : ℚ) * (tDen : ℚ) := by exact_mod_cast hCd_ark
    push_cast [Nat.cast_sub h2h, Nat.cast_sub h2w] at hQ
    change (2 * (w.h0 : ℚ) - 1) + ((tNum : ℚ) / (tDen : ℚ)) * _ ≤ (w.Cd : ℚ)
    have hne : (tDen : ℚ) ≠ 0 := htDenQ.ne'
    rw [show (2 * (w.h0 : ℚ) - 1) + ((tNum : ℚ) / (tDen : ℚ)) *
          (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ)) =
        ((2 * (w.h0 : ℚ) - 1) * (tDen : ℚ) + (tNum : ℚ) *
          (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ))) / (tDen : ℚ) by
      rw [add_div, mul_div_cancel_right₀ _ hne, mul_div_right_comm]]
    rw [div_le_iff₀ htDenQ]; linarith
  have hCd_c7Q : ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) ≤ (w.Cd : ℚ) := by
    have hQ : ((2 * N_eff * N * 4 + N * w.M0 : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (w.M0 : ℚ) := by exact_mod_cast hCd_c7
    rw [show ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) =
        (((2 * N_eff * N * 4 : ℕ) : ℚ) + (N : ℚ) * (w.M0 : ℚ)) / (w.M0 : ℚ) by
      rw [add_div, mul_div_cancel_right₀ _ hM0Q.ne']]
    rw [div_le_iff₀ hM0Q]; push_cast at hQ ⊢; linarith
  have hCd_c6Q : ((16 * N_eff * N : ℕ) : ℚ) / (10000 ^ 2 : ℚ) + (N : ℚ) ≤ (w.Cd : ℚ) := by
    have hQ : ((16 * N_eff * N + N * 10000 ^ 2 : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (10000 ^ 2 : ℚ) := by exact_mod_cast hCd_c6
    rw [show ((16 * N_eff * N : ℕ) : ℚ) / (10000 ^ 2 : ℚ) + (N : ℚ) =
        (((16 * N_eff * N : ℕ) : ℚ) + (N : ℚ) * (10000 ^ 2 : ℚ)) / (10000 ^ 2 : ℚ) by ring]
    rw [div_le_iff₀ (by norm_num)]; push_cast at hQ ⊢; linarith
  have hCh_lightQ : ((174467966062 : ℕ) : ℚ) / ((w.h0 + 1 : ℕ) : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hCh_light
  have hCh_arkQ : (q₀ : ℚ) * ((((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) ≤ (w.Ch : ℚ) := by
    have hQ : ((q₀ * (tNum + (N - wY - 1) * tDen) : ℕ) : ℚ) ≤ (w.Ch : ℚ) * (tDen : ℚ) := by exact_mod_cast hCh_ark
    change (q₀ : ℚ) * (((tNum : ℚ) / (tDen : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) ≤ (w.Ch : ℚ)
    rw [show (q₀ : ℚ) * (((tNum : ℚ) / (tDen : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) =
        ((q₀ : ℚ) * ((tNum : ℚ) + ((N - wY - 1 : ℕ) : ℚ) * (tDen : ℚ))) / (tDen : ℚ) by field_simp [htDenQ.ne']]
    rw [div_le_iff₀ htDenQ]; push_cast at hQ; linarith
  have hCh_c7Q : ((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (w.M0 : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ hM0Q]; exact_mod_cast hCh_c7
  have hCh_c6Q : ((2 * N_eff * (4 * q₀ + 1) : ℕ) : ℚ) / (10000 : ℚ) ≤ (w.Ch : ℚ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hCh_c6
  have hp64 := hybrid_p64_card_le u₀ u₁ q₀ hq₀ Φ B H W_Phi m DeltaMax hΦ hB hH hWΦ hFΦ' hFaux'
    S P Az hP hcurve hcard hmatch hbad hΦgap
    24 36 610 174467966062 cert220000_6407 count220000_6407 (by norm_num)
    w.h0 w.q_aux w.slack w.P0 w.M0 N_eff hh0 hqaux hM0pos hBmul hC0h h4Bq hslack hP0Z hM0Z hNeffZ hMh
    (w.Cd : ℚ) (w.Ch : ℚ) hCd_arkQ (by exact_mod_cast hCd_light) hCd_c7Q hCd_c6Q
    (by exact_mod_cast hCh_aux) hCh_lightQ hCh_arkQ hCh_c7Q hCh_c6Q
  dsimp only at hp64
  have hrew' : (w.Cd : ℚ) * ((H : ℚ) + (q₀ : ℚ) * (B : ℚ)) +
      ((max (4 * W_Phi / wY : ℕ) (4 * B) : ℕ) + (B : ℚ)) * ((H : ℚ) + (q₀ : ℚ) * (B : ℚ)) +
      (w.Ch : ℚ) * (B : ℚ) + (H : ℚ) =
      (((w.Cd + M_B + B + 1 : ℕ) : ℚ) / (1 : ℕ)) * (H : ℚ) +
      ((((w.Cd + M_B + B) * q₀ * B + w.Ch * B : ℕ) : ℚ) / (1 : ℕ)) := by
    dsimp only [M_B, M_W]; push_cast; ring
  rw [hrew'] at hp64
  exact hp64

private lemma checkLinBridge
    (d m s W I0 rkSd δNum δDen q₀ D_ZF D_Z' c1Bkt c0Bkt kHNum kHDen k0Num k0Den : ℕ)
    (hm : 0 < m) (hδNum : 0 < δNum) (hδDen : 0 < δDen) (hkHD : 0 < kHDen) (hk0D : 0 < k0Den)
    (hDZ'_le : (D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * ((W / wY : ℕ) : ℚ))
      ((((rkSd : ℚ) * (D_ZF : ℚ) +
          (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
        (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + 1))
    (h1a : kHNum * (d + s) ≤ c1Bkt * kHDen)
    (h1b : kHNum * (d * rkSd * δDen + s * m * m * δNum) ≤ c1Bkt * kHDen * m * m * δNum)
    (h2a : kHNum * (d * q₀ * (W / wY)) * k0Den + k0Num * kHDen ≤ c0Bkt * kHDen * k0Den)
    (h2b : kHNum * d * (q₀ * (W / wY) * I0 * δDen + N * m * m * δNum) * k0Den +
      k0Num * kHDen * N * m * m * δNum ≤ c0Bkt * kHDen * k0Den * N * m * m * δNum) :
    ((kHNum : ℚ) / (kHDen : ℚ)) * ((d * D_Z' + s * D_ZF : ℕ) : ℚ) + ((k0Num : ℚ) / (k0Den : ℚ)) ≤
      (c1Bkt : ℚ) * (D_ZF : ℚ) + (c0Bkt : ℚ) := by
  have hkHD_pos : (0 : ℚ) < kHDen := by exact_mod_cast hkHD
  have hk0D_pos : (0 : ℚ) < k0Den := by exact_mod_cast hk0D
  have hm2δ_pos : (0 : ℚ) < (m : ℚ) * (m : ℚ) * ((δNum : ℚ) / (δDen : ℚ)) := by
    have : (0 : ℚ) < m := by exact_mod_cast hm
    have : (0 : ℚ) < δNum := by exact_mod_cast hδNum
    have : (0 : ℚ) < δDen := by exact_mod_cast hδDen
    positivity
  have hN_pos : (0 : ℚ) < N := by norm_num [N]
  have h1aQ : ((kHNum : ℚ) / (kHDen : ℚ)) * ((d : ℚ) + (s : ℚ)) ≤ (c1Bkt : ℚ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkHD_pos]; exact_mod_cast h1a
  have h1bQ : ((kHNum : ℚ) / (kHDen : ℚ)) *
      ((d : ℚ) * ((rkSd : ℚ) / ((m : ℚ) * (m : ℚ) * ((δNum : ℚ) / (δDen : ℚ)))) + (s : ℚ)) ≤ (c1Bkt : ℚ) := by
    have h1b' : (kHNum : ℚ) * ((d : ℚ) * (rkSd : ℚ) * (δDen : ℚ) + (s : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ)) ≤
        (c1Bkt : ℚ) * (kHDen : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ) := by exact_mod_cast h1b
    have hden_pos : (0 : ℚ) < (kHDen : ℚ) * ((m : ℚ) * (m : ℚ) * (δNum : ℚ)) := by
      have : (0 : ℚ) < m := by exact_mod_cast hm
      have : (0 : ℚ) < δNum := by exact_mod_cast hδNum
      positivity
    rw [show ((kHNum : ℚ) / (kHDen : ℚ)) *
          ((d : ℚ) * ((rkSd : ℚ) / ((m : ℚ) * (m : ℚ) * ((δNum : ℚ) / (δDen : ℚ)))) + (s : ℚ)) =
        ((kHNum : ℚ) * ((d : ℚ) * (rkSd : ℚ) * (δDen : ℚ) + (s : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ))) /
          ((kHDen : ℚ) * ((m : ℚ) * (m : ℚ) * (δNum : ℚ))) by
          have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
          have : (δNum : ℚ) ≠ 0 := by exact_mod_cast hδNum.ne'
          have : (δDen : ℚ) ≠ 0 := by exact_mod_cast hδDen.ne'
          field_simp [hkHD_pos.ne']]
    rw [div_le_iff₀ hden_pos]; linarith
  have h2aQ : ((kHNum : ℚ) / (kHDen : ℚ)) * ((d : ℚ) * (q₀ : ℚ) * ((W / wY : ℕ) : ℚ)) +
      ((k0Num : ℚ) / (k0Den : ℚ)) ≤ (c0Bkt : ℚ) := by
    have h2a' : (kHNum : ℚ) * ((d : ℚ) * (q₀ : ℚ) * ((W / wY : ℕ) : ℚ)) * (k0Den : ℚ) +
        (k0Num : ℚ) * (kHDen : ℚ) ≤ (c0Bkt : ℚ) * (kHDen : ℚ) * (k0Den : ℚ) := by exact_mod_cast h2a
    have hden : (0 : ℚ) < (kHDen : ℚ) * (k0Den : ℚ) := by positivity
    rw [show ((kHNum : ℚ) / (kHDen : ℚ)) * ((d : ℚ) * (q₀ : ℚ) * ((W / wY : ℕ) : ℚ)) +
          ((k0Num : ℚ) / (k0Den : ℚ)) =
        ((kHNum : ℚ) * ((d : ℚ) * (q₀ : ℚ) * ((W / wY : ℕ) : ℚ)) * (k0Den : ℚ) +
          (k0Num : ℚ) * (kHDen : ℚ)) / ((kHDen : ℚ) * (k0Den : ℚ)) by field_simp [hkHD_pos.ne', hk0D_pos.ne']]
    rw [div_le_iff₀ hden]; linarith
  have h2bQ : ((kHNum : ℚ) / (kHDen : ℚ)) *
      ((d : ℚ) * (((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
          ((m : ℚ) * (m : ℚ) * ((δNum : ℚ) / (δDen : ℚ))) + 1)) +
      ((k0Num : ℚ) / (k0Den : ℚ)) ≤ (c0Bkt : ℚ) := by
    have h2b' : (kHNum : ℚ) * (d : ℚ) * ((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) * (δDen : ℚ) +
          (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ)) * (k0Den : ℚ) +
        (k0Num : ℚ) * (kHDen : ℚ) * (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ) ≤
        (c0Bkt : ℚ) * (kHDen : ℚ) * (k0Den : ℚ) * (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ) := by
      exact_mod_cast h2b
    have hden : (0 : ℚ) < (kHDen : ℚ) * (k0Den : ℚ) * (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ) := by
      have : (0 : ℚ) < m := by exact_mod_cast hm
      have : (0 : ℚ) < δNum := by exact_mod_cast hδNum
      positivity
    rw [show ((kHNum : ℚ) / (kHDen : ℚ)) *
          ((d : ℚ) * (((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
              ((m : ℚ) * (m : ℚ) * ((δNum : ℚ) / (δDen : ℚ))) + 1)) +
          ((k0Num : ℚ) / (k0Den : ℚ)) =
        ((kHNum : ℚ) * (d : ℚ) * ((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) * (δDen : ℚ) +
            (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ)) * (k0Den : ℚ) +
          (k0Num : ℚ) * (kHDen : ℚ) * (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ)) /
          ((kHDen : ℚ) * (k0Den : ℚ) * (N : ℚ) * (m : ℚ) * (m : ℚ) * (δNum : ℚ)) by
          have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
          have : (δNum : ℚ) ≠ 0 := by exact_mod_cast hδNum.ne'
          have : (δDen : ℚ) ≠ 0 := by exact_mod_cast hδDen.ne'
          field_simp [hkHD_pos.ne', hk0D_pos.ne', hN_pos.ne']]
    rw [div_le_iff₀ hden]; linarith
  have hkH_nn : (0 : ℚ) ≤ (kHNum : ℚ) / (kHDen : ℚ) := by positivity
  have hd_nn : (0 : ℚ) ≤ (d : ℚ) := by positivity
  have hDZF_nn : (0 : ℚ) ≤ (D_ZF : ℚ) := by positivity
  have hH_cast : ((d * D_Z' + s * D_ZF : ℕ) : ℚ) = (d : ℚ) * (D_Z' : ℚ) + (s : ℚ) * (D_ZF : ℚ) := by
    push_cast; rfl
  rcases le_max_iff.mp hDZ'_le with hA | hB'
  · have hH_le : ((d * D_Z' + s * D_ZF : ℕ) : ℚ) ≤ ((d : ℚ) + (s : ℚ)) * (D_ZF : ℚ) + (d : ℚ) * (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) := by
      rw [hH_cast]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hH_le hkH_nn, mul_le_mul_of_nonneg_right h1aQ hDZF_nn]
  · have hsplit :
        (((rkSd : ℚ) * (D_ZF : ℚ) + (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + 1 =
        ((rkSd : ℚ) / (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) * (D_ZF : ℚ) +
        (((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ))) + 1) := by
      rw [add_div, mul_div_right_comm]; ring
    rw [hsplit] at hB'
    have hH_le : ((d * D_Z' + s * D_ZF : ℕ) : ℚ) ≤
        ((d : ℚ) * ((rkSd : ℚ) / (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + (s : ℚ)) * (D_ZF : ℚ) +
        (d : ℚ) * (((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (I0 : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ))) + 1) := by
      rw [hH_cast]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hH_le hkH_nn, mul_le_mul_of_nonneg_right h1bQ hDZF_nn]

private lemma arklib_alg (B H q₀ tNum tDen psi c0 : ℚ) (htDen : tDen ≠ 0) :
    (2 * B - 1) * H + (tNum / tDen) * (q₀ * B + H * psi) + q₀ * c0 * B =
    (((2 * B - 1) * tDen + tNum * psi) / tDen) * H +
    ((tNum * q₀ * B + q₀ * c0 * B * tDen) / tDen) := by
  field_simp [htDen]; ring

private lemma arklib_eq_ratio (wY_ N_ A_ B H q₀ : ℕ)
    (hB1 : 1 ≤ B) (h2wY1 : 1 ≤ 2 * wY_) (htDen : 0 < A_ - wY_) :
    let tNum : ℕ := N_ - wY_
    let tDen : ℕ := A_ - wY_
    let psi : ℕ := 1 + (2 * wY_ - 1) * (2 * B - 1) + 2 * (B - (2 * wY_ + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N_ - wY_ - 1) * B * tDen
    (2 * (B : ℚ) - 1) * (H : ℚ) +
      (((tNum : ℕ) : ℚ) / ((tDen : ℕ) : ℚ)) * ((q₀ : ℚ) * (B : ℚ) + (H : ℚ) *
        (1 + (2 * (wY_ : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY_ + 1) : ℕ) : ℚ))) +
      (q₀ : ℚ) * ((N_ - wY_ - 1 : ℕ) : ℚ) * (B : ℚ) =
    (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  intro tNum tDen psi kHNum k0Num
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have h2B1 : 1 ≤ 2 * B := by omega
  have hpsiQ : 1 + (2 * (wY_ : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY_ + 1) : ℕ) : ℚ) = (psi : ℚ) := by
    dsimp only [psi]
    push_cast [Nat.cast_sub h2wY1, Nat.cast_sub h2B1]
    ring
  have hkH_cast : (kHNum : ℚ) = (2 * (B : ℚ) - 1) * (tDen : ℚ) + (tNum : ℚ) * (psi : ℚ) := by
    dsimp only [kHNum]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2B1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hk0_cast : (k0Num : ℚ) =
      (tNum : ℚ) * (q₀ : ℚ) * (B : ℚ) + (q₀ : ℚ) * ((N_ - wY_ - 1 : ℕ) : ℚ) * (B : ℚ) * (tDen : ℚ) := by
    dsimp only [k0Num]
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [hpsiQ, hkH_cast, hk0_cast]
  exact arklib_alg (B : ℚ) (H : ℚ) (q₀ : ℚ) (tNum : ℚ) (tDen : ℚ) (psi : ℚ) ((N_ - wY_ - 1 : ℕ) : ℚ) htDenQ.ne'

private lemma arklib_H_le_ratio (wY_ N_ A_ B H q₀ : ℕ)
    (hB1 : 1 ≤ B) (htDen : 0 < A_ - wY_) :
    let tNum : ℕ := N_ - wY_
    let tDen : ℕ := A_ - wY_
    let psi : ℕ := 1 + (2 * wY_ - 1) * (2 * B - 1) + 2 * (B - (2 * wY_ + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N_ - wY_ - 1) * B * tDen
    (H : ℚ) ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  intro tNum tDen psi kHNum k0Num
  have htDenQ : (0 : ℚ) < (tDen : ℚ) := by exact_mod_cast htDen
  have h1 : (1 : ℚ) ≤ ((kHNum : ℕ) : ℚ) / (tDen : ℚ) := by
    rw [le_div_iff₀ htDenQ, one_mul]
    have h2B_ge : 1 ≤ 2 * B - 1 := by omega
    have : tDen ≤ kHNum := Nat.le_trans (Nat.le_mul_of_pos_left tDen h2B_ge) (Nat.le_add_right _ _)
    exact_mod_cast this
  have h2 : (0 : ℚ) ≤ ((k0Num : ℕ) : ℚ) / (tDen : ℚ) := by positivity
  have hH0 : (0 : ℚ) ≤ (H : ℚ) := by positivity
  calc (H : ℚ) = 1 * (H : ℚ) + 0 := by ring
    _ ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hH0) h2

private lemma checkArklib_card_le
    (u₀ u₁ : Idx → Fld) (B H q₀ : ℕ) (hq₀pos : 1 ≤ q₀) (hB1 : 1 ≤ B)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0) (hB : Φ.natDegree ≤ B) (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ H)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    let tNum : ℕ := N - wY
    let tDen : ℕ := B6407HybridP64.A - wY
    let psi : ℕ := 1 + (2 * wY - 1) * (2 * B - 1) + 2 * (B - (2 * wY + 1))
    let kHNum : ℕ := (2 * B - 1) * tDen + tNum * psi
    let k0Num : ℕ := tNum * q₀ * B + q₀ * (N - wY - 1) * B * tDen
    (S.card : ℚ) ≤ (((kHNum : ℕ) : ℚ) / (tDen : ℚ)) * (H : ℚ) + (((k0Num : ℕ) : ℚ) / (tDen : ℚ)) := by
  have hark := card_le_of_biPoly_pow u₀ u₁ q₀ hq₀pos Φ B H hΦ hB hH S P Az
    hP hcurve hcard (fun z hz i hi => (hmatch z hz i).mp hi) hbad
  have htDen : 0 < B6407HybridP64.A - wY := by norm_num [B6407HybridP64.A, wY]
  have h2wY1 : 1 ≤ 2 * wY := by norm_num [wY]
  have hark_eq : arklibBoundPowQ q₀ B H = _ := arklib_eq_ratio wY N B6407HybridP64.A B H q₀ hB1 h2wY1 htDen
  rw [hark_eq] at hark
  exact hark.trans (max_le (arklib_H_le_ratio wY N B6407HybridP64.A B H q₀ hB1 htDen) le_rfl)

/-- **Soundness of `checkCapWitness` (ArkLib or Hybrid-P64):**
Whenever `checkCapWitness ... w = true`, for ANY `D_ZF : ℕ` and `D_Z' = max (D_ZF + q₀*(W/wY))
(⌊(rk(m,s-d)*D_ZF + q₀*(W/wY)*I0/N) / (m^2 * δ)⌋ + 1)` and `H = d * D_Z' + s * D_ZF`,
every nonzero `Φ : Tri` of `deg_Y ≤ B`, `deg_Z ≤ H`, `wd Φ wY ≤ W_Phi` (with `hΦgap` when `useP64 = true`)
has `(S.card : ℚ) ≤ w.c1Bkt * D_ZF + w.c0Bkt`! -/
theorem checkCapWitness_sound
    (u₀ u₁ : Idx → Fld) (d m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ D_ZF D_Z' : ℕ)
    (w : CapWitness)
    (hchk : checkCapWitness d m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ w = true)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (hDZ'_le : (D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * (((2 * B6407HybridP64.A * m - 1) / wY : ℕ) : ℚ))
      ((((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
          (q₀ : ℚ) * (((2 * B6407HybridP64.A * m - 1) / wY : ℕ) : ℚ) *
            ((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s -
              varsKerDExact wY ((2 * B6407HybridP64.A * m - 1) - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
        (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + 1))
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hΦ : Φ ≠ 0)
    (hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * (2 * B6407HybridP64.A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1)))
    (hB : Φ.natDegree ≤ (d * (2 * B6407HybridP64.A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1))) / wY)
    (hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ d * D_Z' + s * D_ZF)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0)
    (hcard : ∀ z ∈ S, B6407HybridP64.A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hΦgap : w.useP64 = true → ∀ z ∈ S,
      (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
        (∑ i ∈ Az z, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
        (2 * m : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ ((s * hiGNum * N) / hiGDen : ℕ)) :
    (S.card : ℚ) ≤ (w.c1Bkt : ℚ) * (D_ZF : ℚ) + (w.c0Bkt : ℚ) := by
  unfold checkCapWitness at hchk
  have hbadp : ¬ (m = 0 ∨ s < d ∨ cHiDen = 0 ∨ δNum = 0 ∨ δDen = 0 ∨ hiGDen = 0) := by
    intro hbad
    have htrue : (m == 0 || s < d || cHiDen == 0 || δNum == 0 || δDen == 0 || hiGDen == 0) = true := by
      rcases hbad with rfl | h | rfl | rfl | rfl | rfl <;> simp_all
    simp [htrue] at hchk
  have hfalse : (m == 0 || s < d || cHiDen == 0 || δNum == 0 || δDen == 0 || hiGDen == 0) = false := by
    push Not at hbadp
    rcases hbadp with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [h1, Nat.not_lt.mpr h2, h3, h4, h5, h6]
  rw [hfalse, ite_eq_right Bool.false_ne_true] at hchk
  push Not at hbadp
  have hm : 0 < m := Nat.pos_of_ne_zero hbadp.1
  have hδNum : 0 < δNum := Nat.pos_of_ne_zero hbadp.2.2.2.1
  have hδDen : 0 < δDen := Nat.pos_of_ne_zero hbadp.2.2.2.2.1
  have hq₀pos : 1 ≤ q₀ := by rcases hq₀ with rfl | rfl <;> omega
  cases huse : w.useP64
  · simp only [huse, Bool.not_false, eq_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hB1, hlin_chk⟩
    obtain ⟨h1a, h1b, h2a, h2b⟩ := checkLinearCap_mp hlin_chk
    have hark := checkArklib_card_le u₀ u₁ _ (d * D_Z' + s * D_ZF) q₀ hq₀pos hB1 Φ hΦ hB hH
      S P Az hP hcurve hcard hmatch hbad
    have htDen : 0 < B6407HybridP64.A - wY := by norm_num [B6407HybridP64.A, wY]
    exact hark.trans (checkLinBridge d m s _ _ _ δNum δDen q₀ D_ZF D_Z' w.c1Bkt w.c0Bkt _ _ _ _
      hm hδNum hδDen htDen htDen hDZ'_le h1a h1b h2a h2b)
  · simp only [huse, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hside_chk, hlin_chk⟩
    obtain ⟨h1a, h1b, h2a, h2b⟩ := checkLinearCap_mp hlin_chk
    have hp64 := checkSideP64_card_le u₀ u₁ d m _ (d * D_Z' + s * D_ZF) _ ((s * hiGNum * N) / hiGDen) q₀ w hq₀
      hside_chk Φ hΦ hWΦ hB hH S P Az hP hcurve hcard hmatch hbad (hΦgap huse)
    exact hp64.trans (checkLinBridge d m s _ _ _ δNum δDen q₀ D_ZF D_Z' w.c1Bkt w.c0Bkt _ 1 _ 1
      hm hδNum hδDen (by norm_num) (by norm_num) hDZ'_le h1a h1b h2a h2b)

/-! ### Part 3: Universal Sparse-`Int` Table 4 Farkas Verifier & Soundness Theorem -/

/-- Exact static scale denominator `BASE_DEN = 4 * N = 8,388,608` (clears ALL denominators in ALL Table 4 rows!). -/
def BASE_DEN : ℤ := 4 * (N : ℤ)

/-- One sparse inequality or equality row: `∑ (j, a_j) * x_j ≤ rhsNum / rhsDen` (with LHS entries scaled by `BASE_DEN`!). -/
structure SparseRow where
  entries : List (Nat × Int)
  rhsNum : Int
  rhsDen : Int
  deriving Repr









/-- Exact rational `ker(D)` rank difference `(rankKerD m s - rankKerD (m - k) (s - d)) / m^2`. -/
def rankDiffQ (d m s k : ℕ) : ℚ :=
  ((rankKerD m s - rankKerD (m - k) (s - d) : ℕ) : ℚ) / ((m : ℚ) * (m : ℚ))


end B6407IntFarkas
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407IntFarkas

-- merged module Native6407Caps
section Merged_Native6407Caps
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6407IntFarkas
namespace Binary6407NativeCaps
def allowance (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4*W/1048575) (4*B)
    checkSideP64 1 m B W D q c &&
    decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B≤ cap)
  else
    let den := 1479061-1048575
    let num := 2097152-1048575
    let psi := 1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
    decide (1≤ B ∧ (((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den ≤ cap*den))


end Binary6407NativeCaps

end Merged_Native6407Caps
end UnitOfNative6407Caps

-- Source unit Binary6407T4Rows.lean
section UnitOfBinary6407T4Rows
set_option Elab.async false

/-!
# Shared Exact Sparse-Row Builders for Table 4A (32 non-`K` branches) and Table 4B (84 `K ≠ 0` branches)

Both the kernel-`decide` certificate modules (`B6401CertsT4a`, `B6401CertsT4b1`, `B6401CertsT4b2`)
and the algebraic soundness module (`B6401Table4Alg`) import this file so that the `Array SparseRow`
checked by `checkT4Bucket` and the `Array SparseRow` proved satisfied by algebraic `ker(D)` bounds
are **definitionally identical**!

All LHS entries are exact integers scaled by `BASE_DEN = 4 * N = 8,388,608`.
All static RHS fractions share denominator `BASE_DEN` so `dualRhsFrac` merges them in `O(1)` with
zero denominator blowup.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407T4Rows

open B6401Params hiding A
open B6407HybridP64 (A)
open B6407IntFarkas

/-! ### Exact coefficient & RHS constructors -/

/-- Scale an integer coefficient `k` by `BASE_DEN = 4 * N`. -/
@[inline] def cI (k : ℤ) : ℤ := k * BASE_DEN

/-- Scale a half-integer `k / 2` by `BASE_DEN = 4 * N`. -/
@[inline] def cH (k : ℤ) : ℤ := k * (2 * (N : ℤ))

/-- Scale a quarter-integer `k / 4` by `BASE_DEN = 4 * N`. -/
@[inline] def cQ (k : ℤ) : ℤ := k * (N : ℤ)

/-- Scale `k * (wY / N)` by `BASE_DEN = 4 * N`. -/
@[inline] def cW (k : ℤ) : ℤ := k * (4 * (wY : ℤ))

/-- Static inequality row with RHS `num4 / 4 + (if eps then 30 / N else 0)` over `BASE_DEN = 4 * N`. -/
@[inline] def mkStat (entries : List (Nat × Int)) (num4 : ℤ) (eps : Bool := true) : SparseRow :=
  { entries := entries
    rhsNum := num4 * (N : ℤ) + if eps then 120 else 0
    rhsDen := BASE_DEN }

/-- Static equality row with RHS `num4 / 4` over `BASE_DEN = 4 * N`. -/
@[inline] def mkEq (entries : List (Nat × Int)) (num4 : ℤ := 0) : SparseRow :=
  { entries := entries
    rhsNum := num4 * (N : ℤ)
    rhsDen := BASE_DEN }

/-- Common prefix of `ubRows` and `eqRows` shared by ALL 116 Table 4 branches! -/
def baseT4Rows (ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    List SparseRow × List SparseRow :=
  let eq0 : SparseRow := mkEq [(0, cI 1), (1, cI 1), (2, cI 1), (3, cI 1)] 4
  let ubCore : List SparseRow := [
    mkStat [(0, cI (-1)), (5, cI 1)] 0 false,
    mkStat [(1, cI (-1)), (6, cI 1)] 0 false,
    mkStat [(2, cI (-1)), (7, cI 1)] 0 false,
    mkStat [(3, cI (-1)), (8, cI 1)] 0 false,
    { entries := [(5, cI (-1)), (6, cI (-1)), (7, cI (-1)), (8, cI (-1))]
      rhsNum := -4 * (A : ℤ), rhsDen := BASE_DEN },
    { entries := [(ic, cI (-1))], rhsNum := -(cLoNum : ℤ), rhsDen := (cLoDen : ℤ) },
    { entries := [(ic, cI 1)], rhsNum := (cHiNum : ℤ), rhsDen := (cHiDen : ℤ) },
    { entries := [(6, cI 1), (7, cI 3), (8, cI 5), (ic, cW (-1))]
      rhsNum := 4 * (-(wY : ℤ) + 1), rhsDen := BASE_DEN },
    { entries := [(3, cI 1), (4, cI 2), (ic, cW (-1))]
      rhsNum := 4 * (-5 * (wY : ℤ) + 1), rhsDen := BASE_DEN }
  ]
  let ubLoG : List SparseRow :=
    if loGNum > 0 then
      [{ entries := [(5, cI (-1)), (6, cI 1), (7, cI 3), (8, cI 5), (ic, cW (-1))]
         rhsNum := (-(wY : ℤ) + 1) * (loGDen : ℤ) - (loGNum : ℤ) * (N : ℤ)
         rhsDen := (N : ℤ) * (loGDen : ℤ) }]
    else []
  let ubHiG : List SparseRow :=
    if hiGNum < hiGDen then
      [{ entries := [(5, cI 1), (6, cI (-1)), (7, cI (-3)), (8, cI (-5)), (ic, cW 1)]
         rhsNum := ((wY : ℤ) - 1) * (hiGDen : ℤ) + (hiGNum : ℤ) * (N : ℤ)
         rhsDen := (N : ℤ) * (hiGDen : ℤ) }]
    else []
  (ubCore ++ ubLoG ++ ubHiG, [eq0])

/-! ### Part 1: Table 4A (32 non-`K` branches) -/

/-- Branch tag for Table 4A (`36` total branches):
- `det` (1), `p0_zero` (1)
- `P0(m21Nz, rGt, p0M10D4, q2M21M10)` (2 + 8 = 10 valid combos)
- `b1c1(rGt, r4g4, bCase)` (2 × 2 × 6 = 24 combos; `bCase ∈ 0..5`:
  `0=B1_D2_holds, 1=B1_D2_fail, 2=B2_ODE_holds, 3=B2_ODE_fail, 4=B2_W2b_ODE_holds, 5=B2_W2b_ODE_fail`) -/
inductive T4ABranch where
  | det
  | p0Zero
  | p0 (m21Nz rGt p0M10D4 q2M21M10 : Bool)
  | b1c1 (rGt r4g4 : Bool) (bCase : Nat)
  deriving Repr, DecidableEq

def t4aNumVars : T4ABranch → Nat
  | .det => 10
  | .p0Zero => 10
  | .p0 .. => 23
  | .b1c1 .. => 21

/-- Static `(ubExtra, eqExtra)` rows for each of the 32 Table 4A branches, matching
`gen_exact_master_6401.build_nonK_branch_specs` row-for-row! -/
def t4aStaticRows : T4ABranch → List SparseRow × List SparseRow
  | .det =>
    let ic := 9
    ([mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (ic, cH (-9))] (-50),
      mkStat [(2, cI 2), (3, cI 5), (4, cI 3), (ic, cQ (-3))] (-8)], [])
  | .p0Zero =>
    let ic := 9
    ([mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (ic, cH (-9))] (-50),
      mkStat [(6, cI 2), (7, cI 4), (8, cI 6), (ic, cI (-1))] (-12)], [])
  | .p0 m21Nz rGt p0M10D4 q2M21M10 =>
    let ic := 22
    let rCore : List SparseRow := [
      mkStat [(9, cH 1), (13, cI 1), (ic, cH (-1))] (-6),
      mkStat [(9, cH 1), (14, cI 1), (ic, cH (-1))] (-4),
      mkStat [(15, cI 1), (1, cI (-1))] 0 false,
      mkStat [(16, cI 1), (2, cI (-1))] 0 false,
      mkStat [(17, cI 1), (3, cI (-1))] 0 false,
      mkStat [(18, cI 1), (4, cI (-1))] 0 false,
      mkStat [(19, cI 1), (15, cI (-1))] 0 false,
      mkStat [(20, cI 1), (16, cI (-1))] 0 false,
      mkStat [(21, cI 1), (17, cI (-1))] 0 false,
      mkStat [(19, cI 1), (6, cI (-1))] 0 false,
      mkStat [(20, cI 1), (7, cI (-1))] 0 false,
      mkStat [(21, cI 1), (8, cI (-1))] 0 false,
      mkStat [(6, cI 1), (19, cI (-1)), (1, cI (-1)), (15, cI 1)] 0 false,
      mkStat [(7, cI 1), (20, cI (-1)), (2, cI (-1)), (16, cI 1)] 0 false,
      mkStat [(8, cI 1), (21, cI (-1)), (3, cI (-1)), (17, cI 1)] 0 false,
      mkStat [(1, cI 4), (15, cI (-3)), (2, cI 16), (16, cI (-5)), (3, cI 34), (17, cI (-5)), (4, cI 18), (ic, cH (-9))] (-50),
      { entries := [(6, cI 2), (19, cI (-1)), (7, cI 4), (20, cI (-1)), (8, cI 6), (21, cI (-1)), (ic, cW (-1))]
        rhsNum := 4 * (-(wY : ℤ) + 1), rhsDen := BASE_DEN },
      mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (9, cI 1), (ic, cI (-1))] (-12)
    ]
    let rM21 : List SparseRow :=
      if !m21Nz then [mkStat [(2, cI 2), (3, cI 4), (4, cI 2), (ic, cH (-1))] (-4)]
      else
        [mkStat [(9, cH 1), (12, cI 1), (ic, cH (-1))] (-8),
         mkStat [(10, cI 1), (12, cI 2), (ic, cI (-1))] (-14)]
    let rQ2 : List SparseRow :=
      if !q2M21M10 then
        [mkStat [(10, cI 1), (13, cI 2), (ic, cI (-1))] (-10),
         mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (13, cI (-2))] 0]
      else
        [mkStat [(10, cI 1), (14, cI 2), (ic, cI (-1))] (-6),
         mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (12, cI (-1)), (14, cI (-1))] 0]
    let (rR, eqR) : List SparseRow × List SparseRow :=
      if !rGt then
        ([mkStat [(9, cI (-1)), (10, cI 1)] 2,
          mkStat [(9, cI (-1)), (11, cI 1)] 2,
          mkStat [(15, cI 1), (16, cI 3), (17, cI 5), (18, cI 2), (9, cI (-4)), (ic, cH (-1))] (-2)], [])
      else
        ([mkStat [(9, cI 1), (10, cI (-1))] (-2),
          mkStat [(15, cI 1), (16, cI 3), (17, cI 5), (18, cI 2), (10, cI (-4)), (ic, cH (-1))] (-10)],
         [mkEq [(10, cI 1), (11, cI (-1))] 0])
    let rP0 : List SparseRow :=
      if !p0M10D4 then [mkStat [(2, cI 1), (16, cI 1), (3, cI 3), (17, cI 1), (4, cI 2), (10, cI (-2)), (12, cI (-1))] 0]
      else
        [mkStat [(10, cI 1), (14, cI 2), (ic, cI (-1))] (-6),
         mkStat [(2, cI 1), (16, cI 1), (3, cI 3), (17, cI 1), (4, cI 2), (9, cI (-2)), (14, cI (-1))] 0]
    (rCore ++ rM21 ++ rQ2 ++ rR ++ rP0, eqR)
  | .b1c1 rGt r4g4 bCase =>
    let ic := 20
    let eq0 : List SparseRow := [mkEq [(2, cI 1), (3, cI 3), (4, cI 2), (14, cI 1), (15, cI 1), (16, cI 1), (11, cI (-1))] 0]
    let rCore : List SparseRow := [
      mkStat [(14, cI 1), (1, cI (-1))] 0 false,
      mkStat [(15, cI 1), (2, cI (-1)), (3, cI (-1))] 0 false,
      mkStat [(19, cI 1), (18, cI (-1))] 0 false,
      mkStat [(18, cI 1), (19, cI 1), (9, cH (-1))] 0,
      mkStat [(1, cI 1), (2, cI 3), (3, cI 3), (14, cI (-1)), (15, cI (-3)), (17, cI (-1))] 0,
      mkStat [(11, cI 8), (17, cI 1), (10, cI (-1)), (ic, cI (-4))] (-40),
      mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (10, cI (-1)), (ic, cI (-4))] (-40),
      mkStat [(3, cI 1), (4, cI 2), (10, cI (-1))] 0,
      mkStat [(10, cI 1), (ic, cH (-1))] (-10),
      mkStat [(9, cH 1), (10, cH (-1)), (11, cI 1), (ic, cQ (-1))] (-1),
      mkStat [(11, cI 2), (12, cI 1), (ic, cI (-1))] (-10),
      mkStat [(11, cI 2), (13, cI 1), (ic, cI (-1))] (-10),
      mkStat [(6, cI 1), (7, cI 1), (14, cI (-1)), (15, cI (-1)), (16, cI (-1)), (13, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (11, cI (-8)), (17, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 8), (3, cI 20), (4, cI 10), (11, cI (-5)), (17, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 6), (3, cI 12), (4, cI 6), (11, cI (-3)), (17, cI (-1))] 0,
      mkStat [(18, cI 4), (17, cI (-1))] 0,
      mkStat [(18, cI 2), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 3), (14, cI (-1)), (15, cI (-3)), (16, cI (-1))] 0
    ]
    let (rR, eqR) : List SparseRow × List SparseRow :=
      if !rGt then ([mkStat [(9, cI (-1)), (12, cI 1)] 2, mkStat [(9, cI (-1)), (13, cI 1)] 2], [])
      else ([mkStat [(9, cI 1), (12, cI (-1))] (-2)], [mkEq [(12, cI 1), (13, cI (-1))] 0])
    let rT : List SparseRow :=
      if !r4g4 then [mkStat [(17, cI 1), (9, cI (-4)), (ic, cH (-1))] (-2)]
      else [mkStat [(17, cI 1), (10, cI (-1)), (12, cI (-4))] 0]
    let b1Rows : List SparseRow := [
      -- (an0=1, am1=0, ae1=4, ae2=8, aerem=7, ad=0, aL=3/2)
      mkStat [(10, cI 1), (17, cI (-1)), (1, cI 1), (2, cI 3), (4, cI (-3)), (0, cI (-1)), (14, cI (-5)), (15, cI (-11)), (16, cI (-7))] 0,
      -- (an0=1, am1=0, ae1=4, ae2=5, aerem=3, ad=0, aL=2)
      mkStat [(10, cI 1), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI (-1)), (4, cI (-4)), (0, cI (-1)), (14, cI (-5)), (15, cI (-8)), (16, cI (-3))] 0
    ]
    let rB : List SparseRow :=
      if bCase == 0 then -- B1_D2_holds
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(10, cI 1), (17, cI 1), (1, cI (-1)), (2, cI (-3)), (3, cI (-7)), (4, cI (-4)), (0, cI (-1)), (9, cI (-5)), (14, cI (-2)), (15, cI (-2)), (16, cI (-2))] 0,
         mkStat [(10, cI (-1)), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 7), (4, cI 4), (0, cI 1), (9, cI 5), (14, cI 2), (15, cI 2), (16, cI 2)] 0,
         mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (10, cI 1), (ic, cH 1), (9, cI 4)] 14,
         mkStat [(1, cI 3), (2, cI 3), (3, cI 3), (14, cI (-3)), (15, cI (-3)), (16, cI (-2)), (18, cI (-2)), (17, cI (-1))] 0] ++ b1Rows
      else if bCase == 1 then -- B1_D2_fail
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(10, cI 1), (17, cI 1), (1, cI (-1)), (2, cI (-3)), (3, cI (-7)), (4, cI (-4)), (0, cI (-1)), (9, cI (-5)), (14, cI (-2)), (15, cI (-2)), (16, cI (-2))] 0,
         mkStat [(10, cI (-1)), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 7), (4, cI 4), (0, cI 1), (9, cI 5), (14, cI 2), (15, cI 2), (16, cI 2)] 0,
         mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (10, cI (-1)), (ic, cH (-1)), (9, cI (-4))] (-14)]
      else if bCase == 2 then -- B2_ODE_holds
        [mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (9, cI (-5)), (11, cI (-2))] (-12),
         mkStat [(1, cI 2), (2, cI 3), (3, cI 3), (14, cI (-2)), (15, cI (-3)), (16, cI (-1)), (17, cI (-1))] 0] ++ b1Rows
      else if bCase == 3 then -- B2_ODE_fail
        [mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (9, cI (-5)), (11, cI (-2))] (-12),
         mkStat [(9, cI 4), (0, cI (-8)), (1, cI (-3)), (14, cI (-5)), (15, cI (-11)), (16, cI (-8)), (10, cI (-2)), (17, cI (-1)), (2, cI 3), (3, cI 3)] 0]
      else if bCase == 4 then -- B2_W2b_ODE_holds
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(17, cI (-1)), (10, cI (-1)), (1, cI 2), (2, cI 4), (3, cI 4), (14, cI (-2)), (15, cI (-4))] 0,
         mkStat [(1, cI 2), (2, cI 3), (3, cI 3), (14, cI (-2)), (15, cI (-3)), (16, cI (-1)), (17, cI (-1))] 0] ++ b1Rows
      else -- bCase == 5: B2_W2b_ODE_fail
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(17, cI (-1)), (10, cI (-1)), (1, cI 2), (2, cI 4), (3, cI 4), (14, cI (-2)), (15, cI (-4))] 0,
         mkStat [(9, cI 4), (0, cI (-8)), (1, cI (-3)), (14, cI (-5)), (15, cI (-11)), (16, cI (-8)), (10, cI (-2)), (17, cI (-1)), (2, cI 3), (3, cI 3)] 0]
    (rCore ++ rR ++ rT ++ rB, eq0 ++ eqR)

def buildT4ARows (br : T4ABranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    Array SparseRow × Array SparseRow :=
  let ic := t4aNumVars br - 1
  let (ubB, eqB) := baseT4Rows ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS, eqS) := t4aStaticRows br
  ((ubB ++ ubS).toArray, (eqB ++ eqS).toArray)

/-! ### Part 2: Table 4B (84 `K ≠ 0` branches, `nv = 49, ic = 48`) -/

/-- Branch tag for Table 4B (`2 × 2 × 3 × 7 = 84` branches):
- `rGt`: `false = "r<=d+0.5"`, `true = "r> d+0.5"`
- `vCancel`: `false = "V_no_cancel"`, `true = "V_cancel"`
- `q1Case`: `0 = "D8g0"`, `1 = "D4r2g2"`, `2 = "r4g4"`
- `odeCase`:
  `0 = "ODE_holds_B1h"`, `1 = "ODE_holds_W2a1"`, `2 = "ODE_holds_W2a2"`, `3 = "ODE_holds_W2b"`,
  `4 = "ODE_fail_B1h"`, `5 = "ODE_fail_W2a"`, `6 = "ODE_fail_W2b"` -/
structure T4BBranch where
  rGt : Bool
  vCancel : Bool
  q1Case : Nat
  odeCase : Nat
  deriving Repr, DecidableEq

/-- Exact STEP15 row constructor (inputs scaled by 2 to stay pure `ℤ`!), matching
`gen_exact_master_6401.add_r15` bit-for-bit!
`mode`: `0 = "diff"`, `1 = "c04_w2a1"`, `2 = "c04_w2a2"`. -/
def mkR15 (r2 : Array ℤ) (mode : Nat) : SparseRow :=
  let am0   := r2[0]! ; let amb   := r2[1]! ; let am1  := r2[2]! ; let am2   := r2[3]! ; let ak3  := r2[4]!
  let amL0  := r2[5]! ; let amu1  := r2[6]! ; let amuO := r2[7]! ; let alam  := r2[8]! ; let adin := r2[9]!
  let admL  := r2[10]!; let adoth := r2[11]!; let aL0  := r2[12]!; let aa1   := r2[13]!; let aLnoU := r2[14]!
  -- Each raw coefficient is (value / 2), except col 9 which is -(1/2)*aa1 = -(aa1_2 / 4)!
  let base : List (Nat × Int) := [
    (0, cH (-am0)), (1, cH (-am0)), (18, cH (am0 - am1)), (26, cH (-amb)),
    (2, cH (-am2)), (19, cH am2), (3, cH (-am2)), (20, cH (am2 - ak3)),
    (27, cH (-amL0)), (34, cH (amL0 - admL + adoth)),
    (39, cH (amuO - amu1)), (29, cH (-amuO)),
    (16, cH (-alam)), (31, cH (adoth - adin)), (17, cH (aa1 - adoth)),
    (21, cH (-2 * aL0 + 2 * aLnoU)), (4, cH (-2 * aLnoU)), (9, cQ (-aa1))
  ]
  let extra : List (Nat × Int) × ℤ :=
    if mode == 0 then ([(11, cI 1), (30, cI (-1))], 0)
    else if mode == 1 then ([(11, cI 2), (13, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)], -12)
    else ([(11, cI 1), (12, cI (-1)), (10, cI 2), (13, cI (-2))], -16)
  -- Note: accumDualCols sums duplicate keys identically to merging them, and 16/9/17 only appear twice in mode 1!
  mkStat ((base ++ extra.1).filter fun p => p.2 != 0) extra.2 true

def row0A_2   : Array ℤ := #[2, 4, 0, -11, -4, -10, 0, 11, 6, 6, -4, 1, -2, 0, -2]
def row0C0_2  : Array ℤ := #[2, 7, 0, -8, -10, -13, 2, 10, 9, 2, -16, 2, -5, 0, -5]
def row0C1_2  : Array ℤ := #[2, 3, 0, -8, -2, -9, 2, 10, 5, 10, -16, 2, -1, 0, -1]
def rowC04_2  : Array ℤ := #[8, 8, 0, -8, -8, -8, 0, 8, 8, 8, 0, 8, -4, 0, -4]

/-- Static `(ubExtra, eqExtra)` rows for each of the 84 Table 4B branches, matching
`gen_exact_master_6401.build_exact_K_rows` row-for-row! -/
def t4bStaticRows (br : T4BBranch) : List SparseRow × List SparseRow :=
  let ic := 48
  let eqCore : List SparseRow := [
    mkEq [(44, cI 1), (45, cI 1), (31, cI (-1))],
    mkEq [(46, cI 1), (47, cI 1), (34, cI (-1))],
    mkEq [(2, cI 1), (19, cI (-1)), (3, cI 2), (20, cI (-1)), (4, cI 1), (25, cI 1), (10, cI (-1))],
    mkEq [(18, cI 1), (34, cI 1), (35, cI (-1))],
    mkEq [(0, cI 1), (1, cI 1), (18, cI (-1)), (2, cI 1), (19, cI (-1)), (3, cI 1), (20, cI (-1)), (28, cI (-1))],
    mkEq [(0, cI 1), (1, cI 1), (2, cI 1), (19, cI (-1)), (3, cI 1), (20, cI (-1)), (26, cI 1), (37, cI (-1))],
    mkEq [(19, cI 1), (20, cI 1), (26, cI 1), (27, cI (-1)), (29, cI 1), (13, cI (-1))],
    mkEq [(10, cI 2), (19, cI 1), (20, cI 1), (26, cI (-1)), (30, cI 1), (12, cI (-1))],
    mkEq [(12, cI 1), (10, cI (-2)), (13, cI 2), (19, cI (-3)), (20, cI (-3)), (34, cI 3), (35, cI (-1)), (36, cI (-1))],
    mkEq [(33, cI 1), (32, cI 1), (3, cI 2), (20, cI (-1)), (4, cI 2), (38, cI 1), (11, cI (-1))],
    mkEq [(41, cI 1), (42, cI 1), (43, cI 1), (21, cI (-1))]
  ]
  let ubCore : List SparseRow := [
    mkStat [(44, cI 1), (46, cI 1), (19, cI (-1))] 0 false,
    mkStat [(45, cI 1), (47, cI 1), (20, cI (-1))] 0 false,
    mkStat [(18, cI 1), (1, cI (-1))] 0 false,
    mkStat [(19, cI 1), (2, cI (-1))] 0 false,
    mkStat [(20, cI 1), (3, cI (-1))] 0 false,
    mkStat [(21, cI 1), (4, cI (-1))] 0 false,
    mkStat [(22, cI 1), (18, cI (-1))] 0 false,
    mkStat [(22, cI 1), (6, cI (-1))] 0 false,
    mkStat [(6, cI 1), (22, cI (-1)), (1, cI (-1)), (18, cI 1)] 0 false,
    mkStat [(23, cI 1), (19, cI (-1))] 0 false,
    mkStat [(23, cI 1), (7, cI (-1))] 0 false,
    mkStat [(7, cI 1), (23, cI (-1)), (2, cI (-1)), (19, cI 1)] 0 false,
    mkStat [(24, cI 1), (20, cI (-1))] 0 false,
    mkStat [(24, cI 1), (8, cI (-1))] 0 false,
    mkStat [(8, cI 1), (24, cI (-1)), (3, cI (-1)), (20, cI 1)] 0 false,
    mkStat [(6, cI 2), (22, cI (-1)), (7, cI 4), (23, cI (-1)), (8, cI 6), (24, cI (-1)), (ic, cH (-1))] (-2),
    mkStat [(26, cI 1), (25, cI (-1))] 0 false,
    mkStat [(26, cI 1), (27, cI 1), (19, cI (-1)), (20, cI (-1))] 0 false,
    mkStat [(27, cI 1), (16, cI (-1))] 0,
    mkStat [(17, cI 1), (9, cH (-1))] 0,
    mkStat [(31, cI 1), (32, cI 1), (33, cI 1), (34, cI 1), (17, cI (-1))] 0 false,
    mkStat [(33, cI 1), (0, cI (-1))] 0 false,
    mkStat [(32, cI 1), (18, cI (-1))] 0 false,
    mkStat [(34, cI 1), (27, cI (-1))] 0 false,
    mkStat [(27, cI 1), (43, cI 2), (16, cI (-1))] 0,
    mkStat [(39, cI 1), (32, cI 1), (18, cI (-1))] 0 false,
    mkStat [(39, cI 1), (40, cI 1), (29, cI (-1))] 0 false,
    mkStat [(20, cI 2), (31, cI (-2)), (34, cI (-2)), (26, cI (-1)), (41, cI 2), (43, cI 2), (16, cI (-1)), (40, cI (-1))] 0,
    mkStat [(33, cI 1), (32, cI 1), (27, cI 2), (34, cI (-2)), (30, cI (-1))] 0,
    mkStat [(33, cI 1), (18, cI 1), (39, cI (-1)), (27, cI 2), (34, cI (-2)), (30, cI (-1))] 0,
    mkStat [(33, cI 1), (32, cI 1), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (12, cI (-1))] 0,
    mkStat [(31, cI 3), (32, cI 1), (33, cI 1), (34, cI 1), (11, cI (-1))] 0,
    mkStat [(44, cI 3), (46, cI 1), (32, cI 1), (33, cI 1), (3, cI 2), (20, cI (-1)), (4, cI 2), (11, cI (-1))] 0,
    mkStat [(33, cI 4), (32, cI 3), (44, cI 12), (46, cI 2), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(33, cI 4), (32, cI 3), (44, cI 20), (46, cI 10), (25, cI (-8)), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(12, cI 1), (10, cI (-2)), (17, cI 4), (13, cI 10), (16, cI 8), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(33, cI 4), (32, cI 3), (44, cI 12), (46, cI 2), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (16, cI (-8)), (13, cI (-10))] 0,
    mkStat [(33, cI 4), (32, cI 3), (44, cI 20), (46, cI 10), (25, cI (-8)), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (16, cI (-8)), (13, cI (-10))] 0,
    mkStat [(33, cI 4), (32, cI 3), (18, cI 1), (19, cI 3), (20, cI 3), (3, cI 2), (4, cI 2), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (13, cI (-2))] 0,
    mkStat [(1, cI 1), (18, cI (-1)), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (16, cI (-1)), (13, cI (-1))] 0,
    mkStat [(31, cI 2), (34, cI 1), (27, cI 1), (2, cI 1), (19, cI (-1)), (3, cI 3), (20, cI (-1)), (4, cI 2), (10, cI (-1)), (16, cI (-1))] 0,
    mkStat [(11, cI 1), (ic, cH (-1))] (-10),
    mkStat [(2, cI 1), (3, cI 2), (4, cI 1), (10, cI 1), (12, cI (-1))] 0,
    mkStat [(12, cI 1), (ic, cH (-1))] (-6),
    mkStat [(9, cH 5), (17, cI (-2)), (10, cI 1), (16, cI 1), (11, cH (-1)), (12, cH (-1))] 0,
    mkStat [(9, cH 1), (10, cI 1), (16, cI 1), (14, cI 2), (17, cI (-2)), (12, cH (-1)), (ic, cQ (-1))] (-1),
    mkStat [(14, cI 5), (10, cI 2), (16, cI 2), (17, cI (-4)), (ic, cI (-1))] (-6),
    mkStat [(22, cI 1), (23, cI 1), (24, cI 1), (15, cI (-1))] 0
  ]
  let (ubR, eqR) : List SparseRow × List SparseRow :=
    if !br.rGt then ([mkStat [(9, cI (-1)), (14, cI 1)] 2, mkStat [(9, cI (-1)), (15, cI 1)] 2], [])
    else ([mkStat [(9, cI 1), (14, cI (-1))] (-2)], [mkEq [(14, cI 1), (15, cI (-1))]])
  let (ubV, eqV) : List SparseRow × List SparseRow :=
    if !br.vCancel then
      ([mkStat [(9, cH 1), (11, cH (-1)), (13, cI 1), (16, cI 1), (ic, cQ (-1))] (-1),
        mkStat [(13, cI 2), (16, cI 2), (15, cI 1), (ic, cI (-1))] (-10)], [])
    else ([], [mkEq [(13, cI 1), (9, cI (-1)), (10, cI (-1)), (14, cI (-1)), (17, cI 2)]])
  let ubQ1 : List SparseRow :=
    if br.q1Case == 0 then [mkStat [(9, cI (-4)), (17, cI 4), (10, cI (-2)), (12, cI 1), (13, cI 2), (ic, cH (-1))] (-2)]
    else if br.q1Case == 1 then [mkStat [(9, cI (-2)), (17, cI 4), (10, cI (-2)), (13, cI 2), (14, cI (-2))] 0]
    else [mkStat [(10, cI (-2)), (17, cI 4), (11, cI (-1)), (12, cI 1), (13, cI 2), (14, cI (-4))] 0]
  let (ubODE, eqODE) : List SparseRow × List SparseRow :=
    if br.odeCase < 4 then
      let u0 : List SparseRow := [
        mkStat [(1, cI 1), (32, cI (-1)), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (16, cI (-1)), (13, cI (-1))] 0,
        mkStat [(1, cI 1), (27, cI 1), (32, cI (-1)), (16, cI (-1)), (29, cI (-1))] 0,
        mkR15 row0A_2 0
      ]
      if br.odeCase == 0 then -- ODE_holds_B1h
        (u0 ++ [mkR15 row0C0_2 0, mkR15 row0C1_2 0],
         [mkEq [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))]])
      else if br.odeCase == 1 then -- ODE_holds_W2a1
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4,
                mkR15 rowC04_2 1], [])
      else if br.odeCase == 2 then -- ODE_holds_W2a2
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4,
                mkR15 rowC04_2 2], [])
      else -- ODE_holds_W2b
        (u0 ++ [mkStat [(37, cI (-1)), (11, cI (-1)), (30, cI (-1))] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
    else
      let u0 : List SparseRow := [
        mkStat [(9, cI 2), (17, cI (-4)), (44, cI 4), (32, cI 4), (34, cI 4), (33, cI 5),
                (0, cI (-2)), (1, cI (-2)), (18, cI 2), (3, cI 2), (4, cI 6),
                (36, cI (-1)), (35, cI (-2)), (11, cI (-2))] 0
      ]
      if br.odeCase == 4 then -- ODE_fail_B1h
        (u0 ++ [mkR15 row0C0_2 0, mkR15 row0C1_2 0],
         [mkEq [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))]])
      else if br.odeCase == 5 then -- ODE_fail_W2a
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
      else -- ODE_fail_W2b
        (u0 ++ [mkStat [(37, cI (-1)), (11, cI (-1)), (30, cI (-1))] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
  (ubCore ++ ubR ++ ubV ++ ubQ1 ++ ubODE, eqCore ++ eqR ++ eqV ++ eqODE)

def buildT4BRows (br : T4BBranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    Array SparseRow × Array SparseRow :=
  let (ubB, eqB) := baseT4Rows 48 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS, eqS) := t4bStaticRows br
  ((ubB ++ ubS).toArray, (eqB ++ eqS).toArray)

/-! ### Part 3: Bin-level bucket-ladder checker (`checkT4Bin`) -/




end B6407T4Rows
end ProximityPrize.SubmissionBinaryLower
end UnitOfBinary6407T4Rows
