import ProximityPrize.SubmissionLower.Left2276Prices
import ProximityPrize.SubmissionLower.Left2276FastAmb
import ProximityPrize.SubmissionLower.Z6970GateDefaultTail
import ProximityPrize.SubmissionLower.Z6970H2307PreciseOrdinary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Dual-Bank Gate Core (`B = 4024` and `B = 12072`, Tilted and Ordinary)

Provides:
1. O(1) pure-`Nat` certificate evaluator `minVn r a k` with universal soundness
   `minVn_classCert` (using exact linear factorization of `P0(e)/(e-1)` and `P1(e)/(e-1)`),
   eliminating all per-packet `tableOK` certificates and compressing `ws` to 4 bits per `(r, a)`.
2. Dual-bank `tail_ok_gen` and `hI_of_free_gen` via `Gate6970Row.levelG` + `Gate6966Cell.level_sound`
   for both Bank 4 `(4024, 1679, 500)` and Bank 12 `(12072, 5179, 1726)`.
3. Bit-exact O(1) loss summation `sumLoss4` / `sumLoss12` backed by `Left2276ExactAmb`
   (`ambCount4_eq_exact`, `ambCount12_eq_exact`).
4. Exact rational ray-scaling `ratioPair` / `quote2276` and dual-bank pricing theorems
   `price_T_4_2276`, `price_T_12_2276`, and `price_O_12_2276` matching `audit40_build_final_v3.py`.
-/

namespace Koala6974.Left2276GateCore

open P3 (K)
open K1_13 (Row Shape shape InBox ceilDiv)
open K1_13_6 (GeoJets GenericField toGeneric)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedPrice (coord)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedShapeRank (ambient contactSpace)
open Low6969GateCell (Gt Lv Pr VD TT mkPr lhsV LS lhsV_eq LS_mono levelOK level_sound quad
  hB hJ hT rhs_le_tilted_exact rhs_le_ord_2298)
open Low6969GateBilinear (tpOf opOf)
open Low6969GateFreeCard (mx mn mx_eq mn_eq)
open Low6969GateClass (P0 P1 classCert_of_checks)
open Low6969GateTwoCut (ClassCert)
open Low6969GateClassTable (P0_scaled P1_scaled)
open Low6969GateCertCF (cf_sound ceil_mul)
open Gate6970Row (levelG levelG_eq)
open Koala6974.Shave1C (PersistentBox)
open Koala6974.Left2276Base (Messages2276 SmallFactor2276 CutInput2276 ProperCut4
  primaryBox4 weightCutoff4 layerCount4 layerNeed4 bank_layers_box_4
  primaryBox12 layerCount12 layerNeed12 ambient12 ambient12_dim contactSpace12
  PersistentBox12 bank_layers_box_12)
open Koala6974.Left2276Shared.Bank12Gate (boxSpace12 boxSpace12_dim ambCount12_full)
open Koala6974.Left2276Shared.GateFinal2276 (level_dichotomy_4 level_dichotomy_12)
open Koala6974.Left2276Shared.GateFinalOrd2276 (level_dichotomy_ord_12)
open Koala6974.Left2276Prices (additiveBaseGen preciseFee1CGen additive_le_gen
  cover_counts_4_2276 cover_counts_12_2276)
open Koala6974.Left2276FastAmb (strictN strictN_eq ambCount4S ambCount4S_eq ambCount12S ambCount12S_eq)
open scoped Polynomial BigOperators

/-! ### 1. O(1) Pure-`Nat` `minVn` and Universal `ClassCert` Soundness -/

def ceilDiv0 (n d : ℕ) : ℕ :=
  if n = 0 then 0 else (n + d - 1) / d

theorem ceilDiv0_spec {n d v : ℕ} (hd : 0 < d) (h : ceilDiv0 n d ≤ v) : n ≤ v * d := by
  unfold ceilDiv0 at h
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  · rw [ite_eq_right hn] at h
    exact (ceil_mul n d hd).trans (Nat.mul_le_mul_right d h)

def needAt (ρ a cn e : ℕ) : ℕ :=
  let R := ρ - (e - 1) * a
  let ρ2 := ρ * ρ
  let ρ3 := ρ2 * ρ
  let ee := e * (e - 1)
  let d1 := 2 * ρ3 * ee
  let lhs1 := 10000000 * (2 * ρ - cn) * R * R + 10000000 * cn * ρ * e * R
  let q1 := ceilDiv0 (20000000 * ρ3 - lhs1) d1
  let d2 := ρ2 * ee
  let lhs2 := 10000000 * ρ * e * R
  let q2 := ceilDiv0 (10000000 * ρ2 - lhs2) d2
  max q1 q2

def minVn (r a k : ℕ) : ℕ :=
  let ρ := r - a
  let cn := min (2 * ρ) (k * a)
  let e0 := (ρ + a - 1) / a + 1
  let d0 := e0 * (e0 - 1)
  let v0 := (10000000 + d0 - 1) / d0
  if e0 ≤ 2 then v0
  else max v0 (max (needAt ρ a cn 2) (needAt ρ a cn (e0 - 1)))

def decodeK (w a : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (4 * (a - 1))) 15

def cvOfK (r a k : ℕ) : ℕ × ℕ :=
  if a = 0 ∨ r ≤ a then (0, 0)
  else if k = 0 then
    let ρ := r - a
    let ρ2 := ρ * ρ
    (2 * ρ, (10000000 * a * a + ρ2 - 1) / ρ2)
  else
    (min (2 * (r - a)) (k * a), minVn r a k)

def wordCV2276 (w r a : ℕ) : ℕ × ℕ :=
  cvOfK r a (decodeK w a)

def wsCV (ws : List ℕ) (r a : ℕ) : ℕ × ℕ :=
  wordCV2276 (ws.getD (r - 1) 0) r a

noncomputable def certK (ws : List ℕ) (r a : ℕ) : ℚ × ℚ :=
  (((wsCV ws r a).1 : ℚ) / (2 * ((r - a : ℕ) : ℚ)), ((wsCV ws r a).2 : ℚ) / 10000000)

theorem cvOfK_le (r a k : ℕ) : (cvOfK r a k).1 ≤ 2 * (r - a) := by
  unfold cvOfK
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl
  · exact Nat.min_le_left _ _

theorem wsCV_le (ws : List ℕ) (r a : ℕ) : (wsCV ws r a).1 ≤ 2 * (r - a) :=
  cvOfK_le r a _

theorem certK_bounds (ws : List ℕ) (r a : ℕ) :
    0 ≤ (certK ws r a).1 ∧ (certK ws r a).1 ≤ 1 ∧ 0 ≤ (certK ws r a).2 := by
  unfold certK
  refine ⟨by positivity, ?_, by positivity⟩
  by_cases hρ : r - a = 0
  · simp [hρ]
  · have hρq : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hρ
    rw [div_le_one (by positivity)]
    exact_mod_cast wsCV_le ws r a

theorem decodeK_zero (a : ℕ) : decodeK 0 a = 0 := by
  unfold decodeK
  have h0 : Nat.shiftRight 0 (4 * (a - 1)) = 0 := Nat.zero_shiftRight _
  rw [h0]
  rfl

theorem wsCV_tail (ws : List ℕ) (r a amax : ℕ) (hr : ws.length < r) (ha : a ≤ amax) (hlt : a < r) :
    (wsCV ws r a).2 * ((r - a) * (r - a)) ≤ VD * (amax * amax) + (r - a) * (r - a) := by
  unfold wsCV wordCV2276
  have hget : ws.getD (r - 1) 0 = 0 := by
    rw [List.getD_eq_default]; omega
  rw [hget, decodeK_zero]
  unfold cvOfK
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hnot : ¬ (a = 0 ∨ r ≤ a) := by omega
    rw [ite_eq_right hnot, ite_eq_left rfl]
    dsimp only
    have hdiv : ((10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a))) *
        ((r - a) * (r - a)) ≤ 10000000 * a * a + (r - a) * (r - a) - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le _ _
    have hsq : a * a ≤ amax * amax := Nat.mul_le_mul ha ha
    have hVD : VD = 10000000 := rfl
    rw [hVD]
    have hmul : 10000000 * a * a ≤ 10000000 * (amax * amax) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 10000000 hsq
    omega

private theorem needAt_spec {ρ a cn e vn : ℕ} (hρ : 0 < ρ) (hcn : cn ≤ 2 * ρ)
    (he2 : 2 ≤ e) (hR : (e - 1) * a < ρ) (hvn : needAt ρ a cn e ≤ vn) :
    0 ≤ (10000000 : ℚ) * (2 * (ρ : ℚ) - (cn : ℚ)) * ((ρ : ℚ) - ((e : ℚ) - 1) * (a : ℚ)) ^ 2 +
        10000000 * (cn : ℚ) * (ρ : ℚ) * (e : ℚ) * ((ρ : ℚ) - ((e : ℚ) - 1) * (a : ℚ)) +
        2 * (ρ : ℚ) * ((vn : ℚ) * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) - 10000000 * (ρ : ℚ) ^ 2) ∧
    0 ≤ (10000000 : ℚ) * (ρ : ℚ) * (e : ℚ) * ((ρ : ℚ) - ((e : ℚ) - 1) * (a : ℚ)) +
        (vn : ℚ) * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) - 10000000 * (ρ : ℚ) ^ 2 := by
  unfold needAt at hvn
  set R : ℕ := ρ - (e - 1) * a
  set ρ2 : ℕ := ρ * ρ
  set ρ3 : ℕ := ρ2 * ρ
  set ee : ℕ := e * (e - 1)
  set d1 : ℕ := 2 * ρ3 * ee
  set lhs1 : ℕ := 10000000 * (2 * ρ - cn) * R * R + 10000000 * cn * ρ * e * R
  set d2 : ℕ := ρ2 * ee
  set lhs2 : ℕ := 10000000 * ρ * e * R
  have hq1_le : ceilDiv0 (20000000 * ρ3 - lhs1) d1 ≤ vn := (le_max_left _ _).trans hvn
  have hq2_le : ceilDiv0 (10000000 * ρ2 - lhs2) d2 ≤ vn := (le_max_right _ _).trans hvn
  have hρ2 : 0 < ρ2 := Nat.mul_pos hρ hρ
  have hρ3 : 0 < ρ3 := Nat.mul_pos hρ2 hρ
  have hee : 0 < ee := Nat.mul_pos (by omega) (by omega)
  have hRq : (R : ℚ) = (ρ : ℚ) - ((e : ℚ) - 1) * (a : ℚ) := by
    change ((ρ - (e - 1) * a : ℕ) : ℚ) = _
    rw [Nat.cast_sub hR.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ e)]
    push_cast; ring
  have hcnq : ((2 * ρ - cn : ℕ) : ℚ) = 2 * (ρ : ℚ) - (cn : ℚ) := by
    rw [Nat.cast_sub hcn]; push_cast; ring
  have heeq : (ee : ℚ) = (e : ℚ) * ((e : ℚ) - 1) := by
    change ((e * (e - 1) : ℕ) : ℚ) = _
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ e)]; push_cast; ring
  have hρ2q : (ρ2 : ℚ) = (ρ : ℚ) ^ 2 := by change ((ρ * ρ : ℕ) : ℚ) = _; push_cast; ring
  have hρ3q : (ρ3 : ℚ) = (ρ : ℚ) ^ 3 := by
    change ((ρ * ρ * ρ : ℕ) : ℚ) = _; push_cast; ring
  constructor
  · have hd1_pos : 0 < d1 := Nat.mul_pos (Nat.mul_pos (by decide) hρ3) hee
    have hnat1 : 20000000 * ρ3 ≤ lhs1 + vn * d1 := by
      have h : 20000000 * ρ3 - lhs1 ≤ vn * d1 := ceilDiv0_spec hd1_pos hq1_le
      omega
    have hq1 : ((20000000 * ρ3 : ℕ) : ℚ) ≤ ((lhs1 + vn * d1 : ℕ) : ℚ) := by exact_mod_cast hnat1
    have hlhs1q : (lhs1 : ℚ) = 10000000 * (2 * (ρ : ℚ) - cn) * (R : ℚ) ^ 2 +
        10000000 * cn * ρ * e * R := by
      change ((10000000 * (2 * ρ - cn) * R * R + 10000000 * cn * ρ * e * R : ℕ) : ℚ) = _
      push_cast; rw [hcnq]; ring
    have hd1q : (d1 : ℚ) = 2 * (ρ : ℚ) ^ 3 * ((e : ℚ) * ((e : ℚ) - 1)) := by
      change ((2 * ρ3 * ee : ℕ) : ℚ) = _
      push_cast; rw [hρ3q, heeq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq1
    rw [hlhs1q, hd1q, hρ3q, hRq] at hq1
    linarith
  · have hd2_pos : 0 < d2 := Nat.mul_pos hρ2 hee
    have hnat2 : 10000000 * ρ2 ≤ lhs2 + vn * d2 := by
      have h : 10000000 * ρ2 - lhs2 ≤ vn * d2 := ceilDiv0_spec hd2_pos hq2_le
      omega
    have hq2 : ((10000000 * ρ2 : ℕ) : ℚ) ≤ ((lhs2 + vn * d2 : ℕ) : ℚ) := by exact_mod_cast hnat2
    have hlhs2q : (lhs2 : ℚ) = 10000000 * (ρ : ℚ) * e * R := by
      change ((10000000 * ρ * e * R : ℕ) : ℚ) = _; push_cast; ring
    have hd2q : (d2 : ℚ) = (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) := by
      change ((ρ2 * ee : ℕ) : ℚ) = _; push_cast; rw [hρ2q, heeq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq2
    rw [hlhs2q, hd2q, hρ2q, hRq] at hq2
    linarith

private theorem P0_linear_factor (ρ a cn vn e : ℚ) :
    10000000 * (2 * ρ - cn) * (ρ - (e - 1) * a) ^ 2 +
      10000000 * cn * ρ * e * (ρ - (e - 1) * a) +
      2 * ρ * (vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2) =
    (e - 1) *
      (10000000 * (2 * ρ - cn) * (-2 * ρ * a + (e - 1) * a ^ 2) +
       10000000 * cn * ρ * (ρ - e * a) +
       2 * vn * ρ ^ 3 * e) := by
  ring

private theorem P1_linear_factor (ρ a vn e : ℚ) :
    10000000 * ρ * e * (ρ - (e - 1) * a) +
      vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2 =
    (e - 1) * (10000000 * ρ * (ρ - e * a) + vn * ρ ^ 2 * e) := by
  ring

private theorem affine_nonneg_of_endpoints {A B e m : ℚ} (hlo : 2 ≤ e) (hhi : e ≤ m)
    (h2 : 0 ≤ A * 2 + B) (hm : 0 ≤ A * m + B) :
    0 ≤ A * e + B := by
  by_cases h2m : m = 2
  · have : e = 2 := by linarith
    subst this; exact h2
  · have hpos : 0 < m - 2 := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) (Ne.symm h2m))
    have hid : (m - 2) * (A * e + B) = (m - e) * (A * 2 + B) + (e - 2) * (A * m + B) := by ring
    have hnn : 0 ≤ (m - 2) * (A * e + B) := by
      rw [hid]
      exact add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg (by linarith) hm)
    nlinarith

theorem minVn_classCert {r a k : ℕ} (ha1 : 1 ≤ a) (har : a < r) :
    ClassCert r a (((min (2 * (r - a)) (k * a) : ℕ) : ℚ) / (2 * ((r - a : ℕ) : ℚ)))
      ((minVn r a k : ℚ) / 10000000) := by
  set ρ : ℕ := r - a with hρdef
  set cn : ℕ := min (2 * ρ) (k * a) with hcndef
  set e0 : ℕ := (ρ + a - 1) / a + 1 with he0def
  set vn : ℕ := minVn r a k with hvndef
  have hρ : 0 < ρ := Nat.sub_pos_of_lt har
  have hρq : (ρ : ℚ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρpos : (0 : ℚ) < ρ := by exact_mod_cast hρ
  have hcn : cn ≤ 2 * ρ := Nat.min_le_left _ _
  have he0_ge2 : 2 ≤ e0 := by
    rw [he0def]
    have : 1 ≤ (ρ + a - 1) / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hv0_le : (10000000 + e0 * (e0 - 1) - 1) / (e0 * (e0 - 1)) ≤ vn := by
    rw [hvndef]; unfold minVn
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  apply classCert_of_checks r a har.le _ _ (by positivity) (by positivity)
  · intro e he1 hlt
    have hlt' : (e - 1) * a < ρ := by
      have : (((e - 1 : ℕ) : ℚ)) * a < ρ := by
        rw [Nat.cast_sub he1]; push_cast; exact hlt
      exact_mod_cast this
    have hea : e * a ≤ ρ + a - 1 := by
      have : e * a = (e - 1) * a + a := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        simp [Nat.succ_mul]
      omega
    have hel : e ≤ (ρ + a - 1) / a := (Nat.le_div_iff_mul_le (by omega)).mpr hea
    have he_lt : e < e0 := by omega
    by_cases heq1 : e = 1
    · subst heq1
      constructor
      · rw [P0_scaled (ρ : ℚ) a cn vn hρq]
        have hz : (10000000 : ℚ) * (2 * (ρ : ℚ) - (cn : ℚ)) * ((ρ : ℚ) - (1 - 1) * (a : ℚ)) ^ 2 +
            10000000 * (cn : ℚ) * (ρ : ℚ) * 1 * ((ρ : ℚ) - (1 - 1) * (a : ℚ)) +
            2 * (ρ : ℚ) * ((vn : ℚ) * (ρ : ℚ) ^ 2 * (1 * (1 - 1)) - 10000000 * (ρ : ℚ) ^ 2) = 0 := by ring
        push_cast; rw [hz]; norm_num
      · rw [P1_scaled (ρ : ℚ) a vn]
        have hz : (10000000 : ℚ) * (ρ : ℚ) * 1 * ((ρ : ℚ) - (1 - 1) * (a : ℚ)) +
            (vn : ℚ) * (ρ : ℚ) ^ 2 * (1 * (1 - 1)) - 10000000 * (ρ : ℚ) ^ 2 = 0 := by ring
        push_cast; rw [hz]; norm_num
    · have he2 : 2 ≤ e := by omega
      have he0_not_le : ¬ e0 ≤ 2 := by omega
      have hvn_ge : max (needAt ρ a cn 2) (needAt ρ a cn (e0 - 1)) ≤ vn := by
        rw [hvndef]; unfold minVn
        dsimp only
        rw [ite_eq_right he0_not_le]
        exact le_max_right _ _
      have hvn2 : needAt ρ a cn 2 ≤ vn := (le_max_left _ _).trans hvn_ge
      have hvnM : needAt ρ a cn (e0 - 1) ≤ vn := (le_max_right _ _).trans hvn_ge
      have hR2 : (2 - 1) * a < ρ := by
        have hle2 : 1 * a ≤ (e - 1) * a := Nat.mul_le_mul_right a (by omega)
        omega
      have hRM : (e0 - 1 - 1) * a < ρ := by
        have h1 : (e0 - 1) = (ρ + a - 1) / a := by omega
        have h2 : ((ρ + a - 1) / a) * a ≤ ρ + a - 1 := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        have h3 : (e0 - 1 - 1) * a + a = (e0 - 1) * a := by
          have : e0 - 1 = (e0 - 1 - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
        rw [← h1] at h2
        omega
      have hsp2 := needAt_spec hρ hcn le_rfl hR2 hvn2
      have hspM := needAt_spec hρ hcn (by omega : 2 ≤ e0 - 1) hRM hvnM
      have heq_pos : (0 : ℚ) < (e : ℚ) - 1 := by
        have : (2 : ℚ) ≤ e := by exact_mod_cast he2
        linarith
      have hM_pos : (0 : ℚ) < ((e0 - 1 : ℕ) : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (e0 - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ e0 - 1)
        linarith
      constructor
      · rw [P0_scaled (ρ : ℚ) a cn vn hρq]
        apply div_nonneg _ (by positivity)
        rw [P0_linear_factor]
        apply mul_nonneg heq_pos.le
        set A0 : ℚ := 10000000 * (2 * (ρ : ℚ) - cn) * (a : ℚ) ^ 2 -
            10000000 * cn * ρ * a + 2 * vn * (ρ : ℚ) ^ 3
        set B0 : ℚ := 10000000 * (2 * (ρ : ℚ) - cn) * (-2 * ρ * a - (a : ℚ) ^ 2) +
            10000000 * cn * (ρ : ℚ) ^ 2
        have hL0 (t : ℚ) : 10000000 * (2 * (ρ : ℚ) - cn) * (-2 * ρ * a + (t - 1) * (a : ℚ) ^ 2) +
            10000000 * cn * ρ * (ρ - t * a) + 2 * vn * (ρ : ℚ) ^ 3 * t = A0 * t + B0 := by
          dsimp only [A0, B0]; ring
        rw [hL0]
        have h2' : 0 ≤ A0 * 2 + B0 := by
          have h := hsp2.1; rw [P0_linear_factor, hL0] at h; push_cast at h; linarith
        have hM' : 0 ≤ A0 * ((e0 - 1 : ℕ) : ℚ) + B0 := by
          have h := hspM.1; rw [P0_linear_factor, hL0] at h
          exact nonneg_of_mul_nonneg_right h hM_pos
        exact affine_nonneg_of_endpoints (by exact_mod_cast he2)
          (by exact_mod_cast (by omega : e ≤ e0 - 1)) h2' hM'
      · rw [P1_scaled (ρ : ℚ) a vn]
        apply div_nonneg _ (by positivity)
        rw [P1_linear_factor]
        apply mul_nonneg heq_pos.le
        set A1 : ℚ := (vn : ℚ) * (ρ : ℚ) ^ 2 - 10000000 * ρ * a
        set B1 : ℚ := 10000000 * (ρ : ℚ) ^ 2
        have hL1 (t : ℚ) : 10000000 * (ρ : ℚ) * (ρ - t * a) + vn * (ρ : ℚ) ^ 2 * t =
            A1 * t + B1 := by
          dsimp only [A1, B1]; ring
        rw [hL1]
        have h2' : 0 ≤ A1 * 2 + B1 := by
          have h := hsp2.2; rw [P1_linear_factor, hL1] at h; push_cast at h; linarith
        have hM' : 0 ≤ A1 * ((e0 - 1 : ℕ) : ℚ) + B1 := by
          have h := hspM.2; rw [P1_linear_factor, hL1] at h
          exact nonneg_of_mul_nonneg_right h hM_pos
        exact affine_nonneg_of_endpoints (by exact_mod_cast he2)
          (by exact_mod_cast (by omega : e ≤ e0 - 1)) h2' hM'
  · intro e he1 hge
    have hge' : ρ ≤ (e - 1) * a := by
      have : (ρ : ℚ) ≤ (((e - 1 : ℕ) : ℚ)) * a := by
        rw [Nat.cast_sub he1]; push_cast; exact hge
      exact_mod_cast this
    have he0le : e0 ≤ e := by
      have : (ρ + a - 1) / a ≤ e - 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have : (e - 1) * a + (a - 1) ≥ ρ + a - 1 := by omega
        nlinarith
      omega
    have hd0 : 0 < e0 * (e0 - 1) := Nat.mul_pos (by omega) (by omega)
    have hcm := ceil_mul 10000000 (e0 * (e0 - 1)) hd0
    have hnat : 10000000 ≤ vn * (e * (e - 1)) := by
      have h1 : e0 * (e0 - 1) ≤ e * (e - 1) := Nat.mul_le_mul he0le (by omega)
      calc 10000000 ≤ ((10000000 + e0 * (e0 - 1) - 1) / (e0 * (e0 - 1))) * (e0 * (e0 - 1)) := hcm
        _ ≤ vn * (e0 * (e0 - 1)) := Nat.mul_le_mul_right _ hv0_le
        _ ≤ vn * (e * (e - 1)) := Nat.mul_le_mul_left _ h1
    have hq : (10000000 : ℚ) ≤ (vn : ℚ) * ((e : ℚ) * ((e : ℚ) - 1)) := by
      have hcast : ((10000000 : ℕ) : ℚ) ≤ ((vn * (e * (e - 1)) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he1] at hcast
      push_cast at hcast; linarith
    have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg (ρ : ℚ))
    show (ρ : ℚ) ^ 2 ≤ (vn : ℚ) / 10000000 * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))
    linarith

theorem certK_class (ws : List ℕ) {r a : ℕ} (ha : a < r) :
    ClassCert r a (certK ws r a).1 (certK ws r a).2 := by
  unfold certK wsCV wordCV2276 cvOfK
  by_cases ha0 : a = 0
  · subst ha0
    rw [ite_eq_left (Or.inl rfl)]
    simp only [Nat.cast_zero, zero_div]
    intro e m he
    have hρ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast ha
    simp only [Nat.sub_zero, mul_zero, sub_zero, zero_mul, one_mul, add_zero]
    have he1 : (1 : ℚ) ≤ e := by exact_mod_cast he
    by_cases hmr : m ≤ r
    · have hsub : ((r - m : ℕ) : ℚ) = (r : ℚ) - (m : ℚ) := Nat.cast_sub hmr
      rw [hsub]
      have h1 : (0 : ℚ) ≤ (r : ℚ) * ((e : ℚ) - 1) * (m : ℚ) := by
        exact mul_nonneg (mul_nonneg hρ.le (by linarith)) (Nat.cast_nonneg m)
      nlinarith
    · have hrm : r ≤ m := by omega
      have hm' : (r : ℚ) ≤ m := by exact_mod_cast hrm
      have hsq : (0 : ℚ) ≤ (((r - m : ℕ) : ℚ)) * (((r - m : ℕ) : ℚ)) := mul_self_nonneg _
      have hterm : (0 : ℚ) ≤ (m : ℚ) * (((r - m : ℕ) : ℚ)) := by positivity
      have hem : (m : ℚ) ≤ (e : ℚ) * (m : ℚ) := by nlinarith [Nat.cast_nonneg (α := ℚ) m]
      have hrem : (r : ℚ) ^ 2 ≤ (r : ℚ) * ((e : ℚ) * (m : ℚ)) := by nlinarith
      linarith
  · have hnot : ¬ (a = 0 ∨ r ≤ a) := by omega
    rw [ite_eq_right hnot]
    set k := decodeK (ws.getD (r - 1) 0) a
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      dsimp only
      have hρ : 0 < r - a := Nat.sub_pos_of_lt ha
      have hρq : (2 * ((r - a : ℕ) : ℚ)) ≠ 0 := by
        have : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast hρ
        linarith
      have hdiv1 : ((2 * (r - a) : ℕ) : ℚ) / (2 * ((r - a : ℕ) : ℚ)) = 1 := by
        rw [Nat.cast_mul]; push_cast; exact div_self hρq
      rw [hdiv1]
      apply cf_sound r a ha
      have hcm := ceil_mul (10000000 * a * a) ((r - a) * (r - a)) (Nat.mul_pos hρ hρ)
      have hq : ((10000000 * a * a : ℕ) : ℚ) ≤
          ((((10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a))) : ℕ) : ℚ) *
            (((r - a) * (r - a) : ℕ) : ℚ) := by
        exact_mod_cast hcm
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hq
      change (a : ℚ) ^ 2 ≤
        ((((10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a))) : ℕ) : ℚ) / 10000000 *
          ((r - a : ℕ) : ℚ) ^ 2
      linarith
    · rw [ite_eq_right hk0]
      exact minVn_classCert (by omega) ha

/-! ### 2. Dual-Bank Tail Bound and Fast Row Checker (`B = 4024` and `B = 12072`) -/

theorem hullP_gen (l : Bool) {B0 B1 B2 : ℕ} (h01 : B1 ≤ B0) (h12 : 3 * B2 ≤ B1)
    (h1 : 3 ≤ B1) (h2 : 1 ≤ B2) :
    hB l B0 B1 = B0 ∧ hJ l B1 = B1 ∧ hT l B1 B2 = B2 := by
  have hdiv : B2 ≤ B1 / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  cases l
  · simp only [hB, hJ, hT, Bool.cond_false, mx_eq, mn_eq]
    exact ⟨max_eq_left h01, trivial, min_eq_left hdiv⟩
  · simp only [hB, hJ, hT, Bool.cond_true, mx_eq, mn_eq]
    rw [max_eq_left h01, max_eq_left h1, max_eq_left h01, min_eq_left hdiv, max_eq_left h2]
    exact ⟨rfl, rfl, rfl⟩

theorem tail_ok_gen (G : Gt) (hG : G.Ok) (hx : 3 * G.xt ≤ G.xj)
    (B0 B1 B2 : ℕ) (h01 : B1 ≤ B0) (h12 : 3 * B2 ≤ B1) (h1 : 3 ≤ B1) (h2 : 1 ≤ B2)
    (ρ cn vn a amax ρ0 : ℕ)
    (hρ0 : ρ0 ≤ ρ) (_hρ1 : 0 < ρ0) (hcn : cn ≤ 2 * ρ)
    (hvn : vn * (ρ * ρ) ≤ VD * (amax * amax) + ρ * ρ) (_ha : a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt B0 B1 B2 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt B0 B1 B2 * ρ0 +
        VD * (2 * TT G B0 B1 B2 B0 B1 B2 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    {yb yj yt hb hj ht : ℕ} (a0 : yb ≤ B0) (a1 : yj ≤ B1) (a2 : yt ≤ B2)
    (b0 : hb ≤ B0) (b1 : hj ≤ B1) (b2 : ht ≤ B2) :
    LS G ρ cn vn yb yj yt hb hj ht ≤ G.sc * G.A * (2 * ρ * ρ * ρ) * VD := by
  have hP := hullP_gen G.lift h01 h12 h1 h2
  have m := LS_mono G hG hx ρ cn vn (yb := yb) (yj := yj) (yt := yt)
    (hb := hb) (hj := hj) (ht := ht)
    (yb' := B0) (yj' := B1) (yt' := B2) (hb' := B0) (hj' := B1) (ht' := B2) a0 a1 a2 b0 b1 b2
  refine m.trans ?_
  unfold LS
  rw [hP.1, hP.2.1, hP.2.2]
  set TPP := TT G B0 B1 B2 B0 B1 B2
  set TXP := TT G (mx G.xb G.xj) G.xj G.xt B0 B1 B2
  have e1 : (2 * ρ - cn) * VD * TPP ≤ 2 * ρ * VD * TPP :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le (2 * ρ) cn))
  have e2 : cn * ρ * VD * TXP ≤ 2 * ρ * ρ * VD * TXP := by
    have : cn * ρ ≤ 2 * ρ * ρ := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have e3 : 2 * vn * ρ * ρ * ρ * G.tsep ≤ 2 * ρ * (VD * (amax * amax) + ρ * ρ) * G.tsep := by
    have : 2 * vn * ρ * ρ * ρ = 2 * ρ * (vn * (ρ * ρ)) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvn)
  have key : 2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) ≤
      (G.sc * G.A * VD - G.tsep) * (ρ * ρ) :=
    quad _ _ _ ρ0 ρ hρ0 hS1 hS2
  have hX : 2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) + G.tsep * (ρ * ρ) ≤
      G.sc * G.A * VD * (ρ * ρ) := by
    have h3 : (G.sc * G.A * VD - G.tsep) * (ρ * ρ) + G.tsep * (ρ * ρ) =
        G.sc * G.A * VD * (ρ * ρ) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hS0]
    linarith [key, h3]
  have h2 := Nat.mul_le_mul_left (2 * ρ) hX
  calc (2 * ρ - cn) * VD * TPP + 2 * ρ * VD * TPP + 2 * ρ * ρ * VD * TXP + cn * ρ * VD * TXP +
        2 * vn * ρ * ρ * ρ * G.tsep
      ≤ 2 * ρ * VD * TPP + 2 * ρ * VD * TPP + 2 * ρ * ρ * VD * TXP + 2 * ρ * ρ * VD * TXP +
        2 * ρ * (VD * (amax * amax) + ρ * ρ) * G.tsep := by linarith [e1, e2, e3]
    _ = 2 * ρ * (2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) + G.tsep * (ρ * ρ)) := by ring
    _ ≤ 2 * ρ * (G.sc * G.A * VD * (ρ * ρ)) := h2
    _ = G.sc * G.A * (2 * ρ * ρ * ρ) * VD := by ring

def dfltRow (B0 B1 B2 : ℕ) : ℕ × ℕ × ℕ × ℕ := (B0, B1, B2, 0)

def BofGen (B0 B1 B2 : ℕ) (lv : Lv) (i : ℕ) : Fin 3 → ℕ :=
  let r := lv.getD i (dfltRow B0 B1 B2)
  ![r.1, r.2.1, r.2.2.1]

def WofGen (B0 B1 B2 : ℕ) (lv : Lv) (i : ℕ) : ℕ :=
  (lv.getD i (dfltRow B0 B1 B2)).2.2.2

def rowG2276 (G : Gt) (r word : ℕ) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (b, j, t, w) := row
  levelG G r w b j t 80 (fun a => some (wordCV2276 word r a))

def runG2276 (G : Gt) (B0 B1 B2 : ℕ) : ℕ → ℕ → List ℕ → Lv → Bool
  | 0, _, _, _ => true
  | n + 1, r, ws, lv =>
    rowG2276 G r (ws.getD 0 0) (lv.getD 0 (dfltRow B0 B1 B2)) &&
      runG2276 G B0 B1 B2 n (r + 1) ws.tail lv.tail

def scanG2276 (G : Gt) (B0 B1 B2 : ℕ) (ws : List ℕ) (lv : Lv) (lo n : ℕ) : Bool :=
  runG2276 G B0 B1 B2 n (lo + 1) (ws.drop lo) (lv.drop lo)

private theorem runG2276_get (G : Gt) (B0 B1 B2 : ℕ) :
    ∀ (n r : ℕ) (ws : List ℕ) (lv : Lv),
      runG2276 G B0 B1 B2 n r ws lv = true →
      ∀ j, j < n → rowG2276 G (r + j) (ws.getD j 0) (lv.getD j (dfltRow B0 B1 B2)) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j hj; omega
  | succ n ih =>
    intro r ws lv h j hj
    simp only [runG2276, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hrec := ih (r + 1) ws.tail lv.tail h.2 j (by omega)
      have hws : ws.tail.getD j 0 = ws.getD (j + 1) 0 := by
        cases ws <;> simp [List.getD]
      have hlv : lv.tail.getD j (dfltRow B0 B1 B2) = lv.getD (j + 1) (dfltRow B0 B1 B2) := by
        cases lv <;> simp [List.getD]
      rw [hws, hlv] at hrec
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrec

theorem scanG2276_get (G : Gt) (B0 B1 B2 : ℕ) (ws : List ℕ) (lv : Lv) (lo n : ℕ)
    (h : scanG2276 G B0 B1 B2 ws lv lo n = true) (i : ℕ) (hlo : lo ≤ i) (hhi : i < lo + n) :
    rowG2276 G (i + 1) (ws.getD i 0) (lv.getD i (dfltRow B0 B1 B2)) = true := by
  have h1 := runG2276_get G B0 B1 B2 n (lo + 1) (ws.drop lo) (lv.drop lo) h (i - lo) (by omega)
  have hr : lo + 1 + (i - lo) = i + 1 := by omega
  have hws : (ws.drop lo).getD (i - lo) 0 = ws.getD i 0 := by
    simp only [List.getD, List.getElem?_drop, show lo + (i - lo) = i by omega]
  have hlv : (lv.drop lo).getD (i - lo) (dfltRow B0 B1 B2) = lv.getD i (dfltRow B0 B1 B2) := by
    simp only [List.getD, List.getElem?_drop, show lo + (i - lo) = i by omega]
  rw [hr, hws, hlv] at h1
  exact h1

theorem rowG2276_levelOK (G : Gt) (r word b j t w : ℕ)
    (h : rowG2276 G r word (b, j, t, w) = true) :
    levelOK G r w b j t 80 (fun a => some (wordCV2276 word r a)) = true := by
  unfold rowG2276 at h
  dsimp only at h
  rw [levelG_eq, Gate6966Cell.levelOKF_eq] at h
  exact h

theorem hI_of_free_gen (G : Gt) (hG : G.Ok) (hx : 3 * G.xt ≤ G.xj)
    (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (B0 B1 B2 : ℕ) (h01 : B1 ≤ B0) (h12 : 3 * B2 ≤ B1) (h1 : 3 ≤ B1) (h2 : 1 ≤ B2)
    (ws : List ℕ) (lv : Lv) (n : ℕ) (hn : n = lv.length) (hws : ws.length ≤ n)
    (hall : ∀ i < n, rowG2276 G (i + 1) (ws.getD i 0) (lv.getD i (dfltRow B0 B1 B2)) = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ B0 → a * G.lj ≤ B1 → a * G.lt ≤ B2 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt B0 B1 B2 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt B0 B1 B2 * ρ0 +
        VD * (2 * TT G B0 B1 B2 B0 B1 B2 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (i : ℕ) (x : Fin 3 → ℕ) (hxl : G.lb ≤ x 0 ∧ G.lj ≤ x 1 ∧ G.lt ≤ x 2) (a : ℕ) (η : Fin 3 → ℕ)
    (hfit : ∀ k, a * x k + η k ≤ BofGen B0 B1 B2 lv i k)
    (hv : η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2)
    (hfree : WofGen B0 B1 B2 lv i < Low6969GateShape.free (fun k => BofGen B0 B1 B2 lv i k - (a * x k + η k))) :
    a < i + 1 ∧
      lhsV (mkPr G (i + 1) a (wsCV ws (i + 1) a).1 (wsCV ws (i + 1) a).2
          (WofGen B0 B1 B2 lv i) (BofGen B0 B1 B2 lv i 0) (BofGen B0 B1 B2 lv i 1)
          (BofGen B0 B1 B2 lv i 2))
        (BofGen B0 B1 B2 lv i 0 - a * G.lb - η 0) (BofGen B0 B1 B2 lv i 1 - a * G.lj - η 1)
        (BofGen B0 B1 B2 lv i 2 - a * G.lt - η 2) (η 0) (η 1) (η 2) ≤
      (mkPr G (i + 1) a (wsCV ws (i + 1) a).1 (wsCV ws (i + 1) a).2
        (WofGen B0 B1 B2 lv i) (BofGen B0 B1 B2 lv i 0) (BofGen B0 B1 B2 lv i 1)
        (BofGen B0 B1 B2 lv i 2)).rhs := by
  by_cases hi : i < n
  · have hok := rowG2276_levelOK G (i + 1) (ws.getD i 0)
      (lv.getD i (dfltRow B0 B1 B2)).1 (lv.getD i (dfltRow B0 B1 B2)).2.1
      (lv.getD i (dfltRow B0 B1 B2)).2.2.1 (lv.getD i (dfltRow B0 B1 B2)).2.2.2 (hall i hi)
    have hB0 : BofGen B0 B1 B2 lv i 0 = (lv.getD i (dfltRow B0 B1 B2)).1 := rfl
    have hB1 : BofGen B0 B1 B2 lv i 1 = (lv.getD i (dfltRow B0 B1 B2)).2.1 := rfl
    have hB2 : BofGen B0 B1 B2 lv i 2 = (lv.getD i (dfltRow B0 B1 B2)).2.2.1 := rfl
    obtain ⟨hlt, c, hc, hle⟩ := level_sound G hG hx hpos (i + 1) _ _ _ _ 80
      (fun a => some (wordCV2276 (ws.getD i 0) (i + 1) a))
      (fun a c hc => by simp only [Option.some.injEq] at hc; subst hc; exact cvOfK_le _ _ _)
      hok x hxl a η hfit hv hfree
    simp only [Option.some.injEq] at hc
    subst hc
    have hcv : wordCV2276 (ws.getD i 0) (i + 1) a = wsCV ws (i + 1) a := rfl
    rw [hcv] at hle
    exact ⟨hlt, by simpa only [WofGen, hB0, hB1, hB2] using hle⟩
  · have hge : n ≤ i := by omega
    have hd : lv.getD i (dfltRow B0 B1 B2) = dfltRow B0 B1 B2 := by
      rw [List.getD_eq_default]; omega
    have hB0 : BofGen B0 B1 B2 lv i 0 = B0 := by unfold BofGen; simp only [hd]; rfl
    have hB1 : BofGen B0 B1 B2 lv i 1 = B1 := by unfold BofGen; simp only [hd]; rfl
    have hB2 : BofGen B0 B1 B2 lv i 2 = B2 := by unfold BofGen; simp only [hd]; rfl
    have hW0 : WofGen B0 B1 B2 lv i = 0 := by unfold WofGen; simp only [hd]; rfl
    have f0 := hfit 0; have f1 := hfit 1; have f2 := hfit 2
    rw [hB0] at f0; rw [hB1] at f1; rw [hB2] at f2
    have l0 := Nat.mul_le_mul_left a hxl.1
    have l1 := Nat.mul_le_mul_left a hxl.2.1
    have l2 := Nat.mul_le_mul_left a hxl.2.2
    have ha : a ≤ amax := hamax a (by nlinarith) (by nlinarith) (by nlinarith)
    have hlt : a < i + 1 := by omega
    refine ⟨hlt, ?_⟩
    rw [hB0, hB1, hB2, hW0]
    have hρ : ρ0 ≤ i + 1 - a := by omega
    have key := tail_ok_gen G hG hx B0 B1 B2 h01 h12 h1 h2
      (i + 1 - a) (wsCV ws (i + 1) a).1 (wsCV ws (i + 1) a).2 a amax ρ0 hρ hρ0
      (by have := wsCV_le ws (i + 1) a; omega)
      (wsCV_tail ws (i + 1) a amax (by omega) ha hlt) ha hS0 hS1 hS2
      (yb := B0 - a * G.lb - η 0) (yj := B1 - a * G.lj - η 1) (yt := B2 - a * G.lt - η 2)
      (hb := η 0) (hj := η 1) (ht := η 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [lhsV_eq]
    exact key

/-! ### 3. Bit-Exact O(1) Loss Sums (`Left2276ExactAmb`) -/

def rowLoss4 (row : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  bif Nat.beq row.1 4024 && Nat.beq row.2.1 1679 && Nat.beq row.2.2.1 500 then row.2.2.2
  else Nat.add (Nat.sub Low6969Prices.symbolCount (ambCount4S row.1 row.2.1 row.2.2.1)) row.2.2.2

def sumLoss4Acc : Lv → ℕ → ℕ
  | [], acc => acc
  | r :: rs, acc => strictN (Nat.add acc (rowLoss4 r)) fun acc' => sumLoss4Acc rs acc'

def sumLoss4 (lv : Lv) : ℕ := sumLoss4Acc lv 0

private theorem sumLoss4Acc_eq (lv : Lv) (acc : ℕ) :
    sumLoss4Acc lv acc = acc + ∑ i ∈ Finset.range lv.length,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 lv i 0)
          (BofGen 4024 1679 500 lv i 1) (BofGen 4024 1679 500 lv i 2) +
        WofGen 4024 1679 500 lv i) := by
  induction lv generalizing acc with
  | nil => simp [sumLoss4Acc]
  | cons r rs ih =>
    unfold sumLoss4Acc
    rw [strictN_eq, ih, List.length_cons, Finset.sum_range_succ']
    have hhead : rowLoss4 r =
        Low6969Prices.symbolCount -
          Low6969GateBox.ambCount (BofGen 4024 1679 500 (r :: rs) 0 0)
            (BofGen 4024 1679 500 (r :: rs) 0 1) (BofGen 4024 1679 500 (r :: rs) 0 2) +
          WofGen 4024 1679 500 (r :: rs) 0 := by
      unfold rowLoss4 BofGen WofGen
      simp only [List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases h : (Nat.beq r.1 4024 && Nat.beq r.2.1 1679 && Nat.beq r.2.2.1 500)
      · simp only [Bool.cond_false, Nat.add_eq, Nat.sub_eq, ambCount4S_eq]
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h
        rw [h.1.1, h.1.2, h.2, Low6969GateAmb.amb_full 4024 1679 500 le_rfl le_rfl le_rfl]
        simp
    change acc + rowLoss4 r + _ = _
    have hrest : ∑ k ∈ Finset.range rs.length,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 (r :: rs) (k + 1) 0)
          (BofGen 4024 1679 500 (r :: rs) (k + 1) 1) (BofGen 4024 1679 500 (r :: rs) (k + 1) 2) +
        WofGen 4024 1679 500 (r :: rs) (k + 1)) =
      ∑ i ∈ Finset.range rs.length,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 rs i 0)
          (BofGen 4024 1679 500 rs i 1) (BofGen 4024 1679 500 rs i 2) +
        WofGen 4024 1679 500 rs i) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hhead, hrest]; omega

theorem sumLoss4_eq (lv : Lv) :
    sumLoss4 lv = ∑ i ∈ Finset.range lv.length,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 lv i 0)
          (BofGen 4024 1679 500 lv i 1) (BofGen 4024 1679 500 lv i 2) +
        WofGen 4024 1679 500 lv i) := by
  unfold sumLoss4; rw [sumLoss4Acc_eq, Nat.zero_add]

theorem hsum4_of_exact (lv : Lv) (hL : lv.length ≤ layerCount4) (hs : sumLoss4 lv < layerNeed4) :
    ∑ i ∈ Finset.range layerCount4,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 lv i 0)
          (BofGen 4024 1679 500 lv i 1) (BofGen 4024 1679 500 lv i 2) +
        WofGen 4024 1679 500 lv i) < layerNeed4 := by
  have htail : ∑ i ∈ Finset.range layerCount4,
      (Low6969Prices.symbolCount -
        Low6969GateBox.ambCount (BofGen 4024 1679 500 lv i 0)
          (BofGen 4024 1679 500 lv i 1) (BofGen 4024 1679 500 lv i 2) +
        WofGen 4024 1679 500 lv i) =
      ∑ i ∈ Finset.range lv.length,
        (Low6969Prices.symbolCount -
          Low6969GateBox.ambCount (BofGen 4024 1679 500 lv i 0)
            (BofGen 4024 1679 500 lv i 1) (BofGen 4024 1679 500 lv i 2) +
          WofGen 4024 1679 500 lv i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hL)
    intro i _ hi
    have hge : lv.length ≤ i := by simpa [Finset.mem_range] using hi
    have hd : lv.getD i (dfltRow 4024 1679 500) = dfltRow 4024 1679 500 := by
      rw [List.getD_eq_default]; omega
    have h0 : BofGen 4024 1679 500 lv i 0 = 4024 := by unfold BofGen; rw [hd]; rfl
    have h1 : BofGen 4024 1679 500 lv i 1 = 1679 := by unfold BofGen; rw [hd]; rfl
    have h2 : BofGen 4024 1679 500 lv i 2 = 500 := by unfold BofGen; rw [hd]; rfl
    have hW : WofGen 4024 1679 500 lv i = 0 := by unfold WofGen; rw [hd]; rfl
    rw [h0, h1, h2, hW, Low6969GateAmb.amb_full 4024 1679 500 le_rfl le_rfl le_rfl]
    simp
  rw [htail, ← sumLoss4_eq]
  exact hs

def rowLoss12 (row : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  bif Nat.beq row.1 12072 && Nat.beq row.2.1 5179 && Nat.beq row.2.2.1 1726 then row.2.2.2
  else Nat.add (Nat.sub 37092968269485 (ambCount12S row.1 row.2.1 row.2.2.1)) row.2.2.2

def sumLoss12Acc : Lv → ℕ → ℕ
  | [], acc => acc
  | r :: rs, acc => strictN (Nat.add acc (rowLoss12 r)) fun acc' => sumLoss12Acc rs acc'

def sumLoss12 (lv : Lv) : ℕ := sumLoss12Acc lv 0

private theorem sumLoss12Acc_eq (lv : Lv) (acc : ℕ) :
    sumLoss12Acc lv acc = acc + ∑ i ∈ Finset.range lv.length,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 lv i 0)
          (BofGen 12072 5179 1726 lv i 1) (BofGen 12072 5179 1726 lv i 2) +
        WofGen 12072 5179 1726 lv i) := by
  induction lv generalizing acc with
  | nil => simp [sumLoss12Acc]
  | cons r rs ih =>
    unfold sumLoss12Acc
    rw [strictN_eq, ih, List.length_cons, Finset.sum_range_succ']
    have hhead : rowLoss12 r =
        37092968269485 -
          Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 (r :: rs) 0 0)
            (BofGen 12072 5179 1726 (r :: rs) 0 1) (BofGen 12072 5179 1726 (r :: rs) 0 2) +
          WofGen 12072 5179 1726 (r :: rs) 0 := by
      unfold rowLoss12 BofGen WofGen
      simp only [List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases h : (Nat.beq r.1 12072 && Nat.beq r.2.1 5179 && Nat.beq r.2.2.1 1726)
      · simp only [Bool.cond_false, Nat.add_eq, Nat.sub_eq, ambCount12S_eq]
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h
        rw [h.1.1, h.1.2, h.2, ambCount12_full le_rfl le_rfl le_rfl]
        simp
    change acc + rowLoss12 r + _ = _
    have hrest : ∑ k ∈ Finset.range rs.length,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 (r :: rs) (k + 1) 0)
          (BofGen 12072 5179 1726 (r :: rs) (k + 1) 1) (BofGen 12072 5179 1726 (r :: rs) (k + 1) 2) +
        WofGen 12072 5179 1726 (r :: rs) (k + 1)) =
      ∑ i ∈ Finset.range rs.length,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 rs i 0)
          (BofGen 12072 5179 1726 rs i 1) (BofGen 12072 5179 1726 rs i 2) +
        WofGen 12072 5179 1726 rs i) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hhead, hrest]; omega

theorem sumLoss12_eq (lv : Lv) :
    sumLoss12 lv = ∑ i ∈ Finset.range lv.length,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 lv i 0)
          (BofGen 12072 5179 1726 lv i 1) (BofGen 12072 5179 1726 lv i 2) +
        WofGen 12072 5179 1726 lv i) := by
  unfold sumLoss12; rw [sumLoss12Acc_eq, Nat.zero_add]

theorem hsum12_of_exact (lv : Lv) (hL : lv.length ≤ layerCount12) (hs : sumLoss12 lv < layerNeed12) :
    ∑ i ∈ Finset.range layerCount12,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 lv i 0)
          (BofGen 12072 5179 1726 lv i 1) (BofGen 12072 5179 1726 lv i 2) +
        WofGen 12072 5179 1726 lv i) < layerNeed12 := by
  have htail : ∑ i ∈ Finset.range layerCount12,
      (37092968269485 -
        Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 lv i 0)
          (BofGen 12072 5179 1726 lv i 1) (BofGen 12072 5179 1726 lv i 2) +
        WofGen 12072 5179 1726 lv i) =
      ∑ i ∈ Finset.range lv.length,
        (37092968269485 -
          Left2276Bank12072.ambCount12 (BofGen 12072 5179 1726 lv i 0)
            (BofGen 12072 5179 1726 lv i 1) (BofGen 12072 5179 1726 lv i 2) +
          WofGen 12072 5179 1726 lv i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hL)
    intro i _ hi
    have hge : lv.length ≤ i := by simpa [Finset.mem_range] using hi
    have hd : lv.getD i (dfltRow 12072 5179 1726) = dfltRow 12072 5179 1726 := by
      rw [List.getD_eq_default]; omega
    have h0 : BofGen 12072 5179 1726 lv i 0 = 12072 := by unfold BofGen; rw [hd]; rfl
    have h1 : BofGen 12072 5179 1726 lv i 1 = 5179 := by unfold BofGen; rw [hd]; rfl
    have h2 : BofGen 12072 5179 1726 lv i 2 = 1726 := by unfold BofGen; rw [hd]; rfl
    have hW : WofGen 12072 5179 1726 lv i = 0 := by unfold WofGen; rw [hd]; rfl
    rw [h0, h1, h2, hW, ambCount12_full le_rfl le_rfl le_rfl]
    simp
  rw [htail, ← sumLoss12_eq]
  exact hs

/-! ### 4. Exact Rational Ray Scaling and Dual-Bank Pricing Theorems -/

def rayT2276 (x : Shape) : Fin 3 → Fin 3 → ℤ :=
  (tpOf x 133375 (Low6969Prices.bentLift 133375 x).2 (Low6969Prices.bentLift 133376 x).2).ray

def rayO2276 (x : Shape) : Fin 3 → Fin 3 → ℤ :=
  (opOf (K1_13.chart 133380 x.chamber) (K1_13.chart 133381 x.chamber)).ray

def ratioStep (acc : ℕ × ℕ) (a b : ℤ) : ℕ × ℕ :=
  if b ≤ 0 then acc
  else if a ≤ 0 then acc
  else
    let an := a.toNat
    let bn := b.toNat
    if an * acc.2 > acc.1 * bn then (an, bn) else acc

def ratioPair (mx mX : Fin 3 → Fin 3 → ℤ) : ℕ × ℕ :=
  let s0 := ratioStep (0, 1) (mx 0 0) (mX 0 0)
  let s1 := ratioStep s0 (mx 0 1) (mX 0 1)
  let s2 := ratioStep s1 (mx 0 2) (mX 0 2)
  let s3 := ratioStep s2 (mx 1 1) (mX 1 1)
  let s4 := ratioStep s3 (mx 1 2) (mX 1 2)
  ratioStep s4 (mx 2 2) (mX 2 2)

theorem ratioStep_pos (acc : ℕ × ℕ) (h : 0 < acc.2) (a b : ℤ) : 0 < (ratioStep acc a b).2 := by
  unfold ratioStep
  by_cases h1 : b ≤ 0
  · rw [ite_eq_left h1]; exact h
  · rw [ite_eq_right h1]
    by_cases h2 : a ≤ 0
    · rw [ite_eq_left h2]; exact h
    · rw [ite_eq_right h2]
      dsimp only
      by_cases h3 : a.toNat * acc.2 > acc.1 * b.toNat
      · rw [ite_eq_left h3]; dsimp only; omega
      · rw [ite_eq_right h3]; exact h

theorem ratioPair_pos (mx mX : Fin 3 → Fin 3 → ℤ) : 0 < (ratioPair mx mX).2 := by
  unfold ratioPair
  exact ratioStep_pos _ (ratioStep_pos _ (ratioStep_pos _ (ratioStep_pos _ (ratioStep_pos _
    (ratioStep_pos _ (by decide) _ _) _ _) _ _) _ _) _ _) _ _

def ratioOK (mx mX : Fin 3 → Fin 3 → ℤ) : Bool :=
  let p := ratioPair mx mX
  let num : ℤ := p.1
  let den : ℤ := p.2
  decide (den * mx 0 0 ≤ num * mX 0 0) &&
  decide (den * mx 0 1 ≤ num * mX 0 1) &&
  decide (den * mx 0 2 ≤ num * mX 0 2) &&
  decide (den * mx 1 0 ≤ num * mX 1 0) &&
  decide (den * mx 1 1 ≤ num * mX 1 1) &&
  decide (den * mx 1 2 ≤ num * mX 1 2) &&
  decide (den * mx 2 0 ≤ num * mX 2 0) &&
  decide (den * mx 2 1 ≤ num * mX 2 1) &&
  decide (den * mx 2 2 ≤ num * mX 2 2)

theorem ratioOK_spec {mx mX : Fin 3 → Fin 3 → ℤ} (h : ratioOK mx mX = true) :
    ∀ i k : Fin 3, ((ratioPair mx mX).2 : ℤ) * mx i k ≤ ((ratioPair mx mX).1 : ℤ) * mX i k := by
  unfold ratioOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  intro i k
  fin_cases i <;> fin_cases k
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

def inBoxG (G : Gt) (x : Shape) : Bool :=
  decide (G.lb ≤ x.b ∧ G.lj ≤ x.j ∧ G.lt ≤ x.t ∧ x.b ≤ G.xb ∧ x.j ≤ G.xj ∧ x.t ≤ G.xt)

theorem inBoxG_spec {G : Gt} {x : Shape} (h : inBoxG G x = true) :
    (G.lb ≤ x.b ∧ G.lj ≤ x.j ∧ G.lt ≤ x.t) ∧ (x.b ≤ G.xb ∧ x.j ≤ G.xj ∧ x.t ≤ G.xt) := by
  unfold inBoxG at h
  simp only [decide_eq_true_eq] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

def tfBool (x : Shape) : Bool :=
  decide (3 * x.t + 3 ≤ x.j ∧ x.j + 1 ≤ x.b)

theorem tfBool_spec {x : Shape} (h : tfBool x = true) :
    3 * x.t + 3 ≤ x.j ∧ x.j + 1 ≤ x.b := by
  unfold tfBool at h; simpa using h

def quote2276 (G : Gt) (x : Shape) : ℕ :=
  let mx := if G.lift then rayO2276 x else rayT2276 x
  let p := ratioPair mx (Low6969GateCell.Gt.mat G)
  ceilDiv (p.1 * G.A) p.2

theorem mul_le_mul_ceilDiv (n d : ℕ) (hd : 0 < d) : n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have h := ceil_mul n d hd
  linarith

noncomputable section

private theorem count₂_4_2276 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages2276 w Γ s) (f : Row 4) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (l : ℕ) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (A : ℕ)
    (hmarks : ∀ (Q : Row 4) (_input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l)
      (data : Data Γ s f Q l {P | PersistentBox Γ s P}), tally data data.branches ≤ A) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox4 l + A := by
  classical
  obtain ⟨Q, hQprop, hbox, hweight, hcontact⟩ := hproper
  have input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hf, hon, hl, hQprop, hbox, hweight,
      by decide, hcontact⟩
  let data : Data Γ s f Q l {P | PersistentBox Γ s P} := Low6969SharedTally.build _
  obtain ⟨a, c, d, hCard, ha, hc, hd⟩ := cover_counts_4_2276 hm input data
  have hG := hmarks Q input data
  have hbase := additive_le_gen hl ha hc hd
  omega

private theorem count₂_12_2276 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages2276 w Γ s) (f : Row 4) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (l : ℕ) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (A : ℕ)
    (hmarks : ∀ (Q : Row 4) (_input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l)
      (data : Data Γ s f Q l {P | PersistentBox12 Γ s P}), tally data data.branches ≤ A) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + A := by
  classical
  obtain ⟨Q, hQprop, hbox, hweight, hcontact⟩ := hproper
  have input : CutInput2276 Γ s f Q primaryBox4 weightCutoff4 l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hf, hon, hl, hQprop, hbox, hweight,
      by decide, hcontact⟩
  let data : Data Γ s f Q l {P | PersistentBox12 Γ s P} := Low6969SharedTally.build _
  obtain ⟨a, c, d, hCard, ha, hc, hd⟩ := cover_counts_12_2276 hm input
    ⟨⟨by decide, by decide⟩, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide) data
  have hG := hmarks Q input data
  have hbase := additive_le_gen hl ha hc hd
  omega

private theorem two_cut_price_tilted_4_2276 {w : P3.I → K} {Γ : Finset K}
    {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < layerCount4 → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) →
      (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ Low6969GateFinal.GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range layerCount4,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) <
      layerNeed4) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox4 l + A := by
  classical
  refine count₂_4_2276 hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface
  have hpers : ∀ P ∈ S, PersistentBox Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := bank_layers_box_4 hm S hpers
  refine @Low6969GateGate.gate₂_of_need GenericField (↥ambient) ℕ inferInstance inferInstance
    inferInstance inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range layerCount4)
    (fun i => contactSpace S (i + 1)) (fun i => Low6969GateBox.boxSpace (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      Low6969GateFinal.GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    layerNeed4 ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ :=
      level_dichotomy_4 hf data' input' htilt qs hbs hcs hnd A (i + 1) (B i)
        (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range layerCount4,
          (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Low6969SharedShapeRank.ambient_dim, Low6969GateBox.boxSpace_dim]
      _ < _ := hsum

private theorem two_cut_price_tilted_12_2276 {w : P3.I → K} {Γ : Finset K}
    {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < layerCount12 → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) →
      (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ Low6969GateFinal.GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range layerCount12,
      (37092968269485 - Left2276Bank12072.ambCount12 (B i 0) (B i 1) (B i 2) + W i) <
      layerNeed12) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + A := by
  classical
  refine count₂_12_2276 hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface
  have hpers : ∀ P ∈ S, PersistentBox12 Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := bank_layers_box_12 hm S hpers
  refine @Low6969GateGate.gate₂_of_need GenericField (↥ambient12) ℕ inferInstance inferInstance
    inferInstance inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range layerCount12)
    (fun i => contactSpace12 S (i + 1)) (fun i => boxSpace12 (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      Low6969GateFinal.GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    layerNeed12 ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ :=
      level_dichotomy_12 hf data' input' htilt qs hbs hcs hnd A (i + 1) (B i)
        (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range layerCount12,
          (37092968269485 - Left2276Bank12072.ambCount12 (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [ambient12_dim, boxSpace12_dim]
      _ < _ := hsum

private theorem two_cut_price_ordinary_12_2276 {w : P3.I → K} {Γ : Finset K}
    {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < layerCount12 → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) →
      (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ Low2307GateFinalOrd.GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range layerCount12,
      (37092968269485 - Left2276Bank12072.ambCount12 (B i 0) (B i 1) (B i 2) + W i) <
      layerNeed12) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + A := by
  classical
  refine count₂_12_2276 hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface
  have hpers : ∀ P ∈ S, PersistentBox12 Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := bank_layers_box_12 hm S hpers
  refine @Low6969GateGate.gate₂_of_need GenericField (↥ambient12) ℕ inferInstance inferInstance
    inferInstance inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range layerCount12)
    (fun i => contactSpace12 S (i + 1)) (fun i => boxSpace12 (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      Low2307GateFinalOrd.GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    layerNeed12 ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ :=
      level_dichotomy_ord_12 hf data' input' qs hbs hcs hnd A (i + 1) (B i)
        (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range layerCount12,
          (37092968269485 - Left2276Bank12072.ambCount12 (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [ambient12_dim, boxSpace12_dim]
      _ < _ := hsum

theorem price_T_4_2276 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = false) (hsc : G.sc = 1920)
    (hxt : 3 * G.xt ≤ G.xj) (hbh : G.xj + 1 ≤ G.xb) (hjh : 2 ≤ G.xj)
    (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (hM : ∀ i k', rayT2276 ⟨G.xb, G.xj, G.xt⟩ i k' = Low6969GateCell.Gt.mat G i k')
    (ws : List ℕ) (lv : Lv) (n : ℕ) (hn : n = lv.length) (hws : ws.length ≤ n)
    (hL : n ≤ layerCount4)
    (hall : ∀ i < n, rowG2276 G (i + 1) (ws.getD i 0) (lv.getD i (dfltRow 4024 1679 500)) = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : sumLoss4 lv < layerNeed4)
    (hin : inBoxG G (shape f) = true) (ht : tfBool (shape f) = true)
    (hth : ratioOK (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G) = true) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox4 l + quote2276 G (shape f) := by
  obtain ⟨hlo, hhi⟩ := inBoxG_spec hin
  have htf := tfBool_spec ht
  have hθ := ratioOK_spec hth
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf.1.ne_zero hf.2.1 hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (G.xb - 1) (G.xj - 3), G.xj - 3, mn (G.xt - 1) ((G.xj - 3) / 3)) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_false]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1; simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans (le_max_left _ _))
    · have := sb.2.1; simp only [hqs, hsep]
      exact this.trans (Nat.sub_le_sub_right hhi.2.1 3)
    · have := sb.2.2; simp only [hqs, hsep, mn_eq]
      refine this.trans (le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_)
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      have h5 := htf.1; have h6 := hhi.2.1; show ((shape f).t - 1) * 3 ≤ G.xj - 3; omega
  have hcs : Low48BentLattice.Chamber (qs, 0) := by
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · simp only [hqs, hsep, mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, mn_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      omega
  have hq_eq : quote2276 G (shape f) =
      ceilDiv ((ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)).1 * G.A)
        (ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)).2 := by
    unfold quote2276; rw [hlift]; rfl
  rw [hq_eq]
  set rp := ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)
  have hden : 0 < rp.2 := ratioPair_pos _ _
  refine two_cut_price_tilted_4_2276 hm hf hon hl hproper ⟨htf.1, htf.2⟩ qs hbs hcs hnd
    (ceilDiv (rp.1 * G.A) rp.2) (BofGen 4024 1679 500 lv) (WofGen 4024 1679 500 lv)
    (certK ws) (fun r a => (certK_bounds ws r a).1) (fun r a => (certK_bounds ws r a).2.1)
    (fun r a => (certK_bounds ws r a).2.2) ?_ (hsum4_of_exact lv (hn ▸ hL) hsum)
  intro i _ a η hfit hv hng
  by_contra hfree
  push Not at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free_gen G hG hxt hpos 4024 1679 500 (by decide) (by decide)
    (by decide) (by decide) ws lv n hn hws hall ρ0 amax hρ0 hru hamax hS0 hS1 hS2
    i (fun k => coord (shape f) k) hlo a η hfit hv hfree
  have hc : (wsCV ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := wsCV_le ws (i + 1) a
  have hr := rhs_le_tilted_exact f G hG hlift hsc hxt hbh hjh hlo hhi htf
    133375 133375
    (Low6969Prices.bentLift 133375 ⟨G.xb, G.xj, G.xt⟩).2
    (Low6969Prices.bentLift 133376 ⟨G.xb, G.xj, G.xt⟩).2
    (Low6969Prices.bentLift 133375 (shape f)).2
    (Low6969Prices.bentLift 133376 (shape f)).2
    rfl rfl rfl rfl rfl hM rp.1 rp.2 (ceilDiv (rp.1 * G.A) rp.2) hden
    (fun ii kk => by have h := hθ ii kk; rw [← hM ii kk] at h; exact h)
    (mul_le_mul_ceilDiv _ _ hden) qs hqs (i + 1) a _ _
    (WofGen 4024 1679 500 lv i) (BofGen 4024 1679 500 lv i) η hlt hc hI
  exact hng ⟨hlt, certK_class ws hlt, hr⟩

theorem price_T_12_2276 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = false) (hsc : G.sc = 1920)
    (hxt : 3 * G.xt ≤ G.xj) (hbh : G.xj + 1 ≤ G.xb) (hjh : 2 ≤ G.xj)
    (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (hM : ∀ i k', rayT2276 ⟨G.xb, G.xj, G.xt⟩ i k' = Low6969GateCell.Gt.mat G i k')
    (ws : List ℕ) (lv : Lv) (n : ℕ) (hn : n = lv.length) (hws : ws.length ≤ n)
    (hL : n ≤ layerCount12)
    (hall : ∀ i < n, rowG2276 G (i + 1) (ws.getD i 0) (lv.getD i (dfltRow 12072 5179 1726)) = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 12072 → a * G.lj ≤ 5179 → a * G.lt ≤ 1726 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 12072 5179 1726 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 12072 5179 1726 * ρ0 +
        VD * (2 * TT G 12072 5179 1726 12072 5179 1726 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : sumLoss12 lv < layerNeed12)
    (hin : inBoxG G (shape f) = true) (ht : tfBool (shape f) = true)
    (hth : ratioOK (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G) = true) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + quote2276 G (shape f) := by
  obtain ⟨hlo, hhi⟩ := inBoxG_spec hin
  have htf := tfBool_spec ht
  have hθ := ratioOK_spec hth
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf.1.ne_zero hf.2.1 hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (G.xb - 1) (G.xj - 3), G.xj - 3, mn (G.xt - 1) ((G.xj - 3) / 3)) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_false]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1; simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans (le_max_left _ _))
    · have := sb.2.1; simp only [hqs, hsep]
      exact this.trans (Nat.sub_le_sub_right hhi.2.1 3)
    · have := sb.2.2; simp only [hqs, hsep, mn_eq]
      refine this.trans (le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_)
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      have h5 := htf.1; have h6 := hhi.2.1; show ((shape f).t - 1) * 3 ≤ G.xj - 3; omega
  have hcs : Low48BentLattice.Chamber (qs, 0) := by
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · simp only [hqs, hsep, mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, mn_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      omega
  have hq_eq : quote2276 G (shape f) =
      ceilDiv ((ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)).1 * G.A)
        (ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)).2 := by
    unfold quote2276; rw [hlift]; rfl
  rw [hq_eq]
  set rp := ratioPair (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G)
  have hden : 0 < rp.2 := ratioPair_pos _ _
  refine two_cut_price_tilted_12_2276 hm hf hon hl hproper ⟨htf.1, htf.2⟩ qs hbs hcs hnd
    (ceilDiv (rp.1 * G.A) rp.2) (BofGen 12072 5179 1726 lv) (WofGen 12072 5179 1726 lv)
    (certK ws) (fun r a => (certK_bounds ws r a).1) (fun r a => (certK_bounds ws r a).2.1)
    (fun r a => (certK_bounds ws r a).2.2) ?_ (hsum12_of_exact lv (hn ▸ hL) hsum)
  intro i _ a η hfit hv hng
  by_contra hfree
  push Not at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free_gen G hG hxt hpos 12072 5179 1726 (by decide) (by decide)
    (by decide) (by decide) ws lv n hn hws hall ρ0 amax hρ0 hru hamax hS0 hS1 hS2
    i (fun k => coord (shape f) k) hlo a η hfit hv hfree
  have hc : (wsCV ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := wsCV_le ws (i + 1) a
  have hr := rhs_le_tilted_exact f G hG hlift hsc hxt hbh hjh hlo hhi htf
    133375 133375
    (Low6969Prices.bentLift 133375 ⟨G.xb, G.xj, G.xt⟩).2
    (Low6969Prices.bentLift 133376 ⟨G.xb, G.xj, G.xt⟩).2
    (Low6969Prices.bentLift 133375 (shape f)).2
    (Low6969Prices.bentLift 133376 (shape f)).2
    rfl rfl rfl rfl rfl hM rp.1 rp.2 (ceilDiv (rp.1 * G.A) rp.2) hden
    (fun ii kk => by have h := hθ ii kk; rw [← hM ii kk] at h; exact h)
    (mul_le_mul_ceilDiv _ _ hden) qs hqs (i + 1) a _ _
    (WofGen 12072 5179 1726 lv i) (BofGen 12072 5179 1726 lv i) η hlt hc hI
  exact hng ⟨hlt, certK_class ws hlt, hr⟩

theorem price_O_12_2276 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = true) (hsc : G.sc = 32)
    (hxt : 3 * G.xt ≤ G.xj) (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt) (hxj : 3 ≤ G.xj)
    (hM : ∀ i k', rayO2276 ⟨G.xb, G.xj, G.xt⟩ i k' = Low6969GateCell.Gt.mat G i k')
    (ws : List ℕ) (lv : Lv) (n : ℕ) (hn : n = lv.length) (hws : ws.length ≤ n)
    (hL : n ≤ layerCount12)
    (hall : ∀ i < n, rowG2276 G (i + 1) (ws.getD i 0) (lv.getD i (dfltRow 12072 5179 1726)) = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 12072 → a * G.lj ≤ 5179 → a * G.lt ≤ 1726 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 12072 5179 1726 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 12072 5179 1726 * ρ0 +
        VD * (2 * TT G 12072 5179 1726 12072 5179 1726 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : sumLoss12 lv < layerNeed12)
    (hin : inBoxG G (shape f) = true)
    (hth : ratioOK (rayO2276 (shape f)) (Low6969GateCell.Gt.mat G) = true) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + quote2276 G (shape f) := by
  obtain ⟨hlo, hhi⟩ := inBoxG_spec hin
  have hθ := ratioOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf.1.ne_zero hf.2.1 hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (mx (G.xb - 1) (G.xj - 3)) (mx (G.xj - 3) 3), mx (G.xj - 3) 3,
      mx (mn (G.xt - 1) ((G.xj - 3) / 3)) 1) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_true]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1; simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · have := sb.2.1; simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.2.1 3).trans (le_max_left _ _))
    · have := sb.2.2; simp only [hqs, hsep, mn_eq, mx_eq]
      refine this.trans (le_trans ?_ (le_max_left _ _))
      refine le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      show ((shape f).t - 1) * 3 ≤ G.xj - 3
      omega
  have hcs : K1_13_6_2_3.ChamberBox qs := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hqs, hsep, mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, mn_eq, mx_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      rcases le_total (min (G.xt - 1) ((G.xj - 3) / 3)) 1 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · simp only [hqs, hsep, mx_eq]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hq_eq : quote2276 G (shape f) =
      ceilDiv ((ratioPair (rayO2276 (shape f)) (Low6969GateCell.Gt.mat G)).1 * G.A)
        (ratioPair (rayO2276 (shape f)) (Low6969GateCell.Gt.mat G)).2 := by
    unfold quote2276; rw [hlift]; rfl
  rw [hq_eq]
  set rp := ratioPair (rayO2276 (shape f)) (Low6969GateCell.Gt.mat G)
  have hden : 0 < rp.2 := ratioPair_pos _ _
  refine two_cut_price_ordinary_12_2276 hm hf hon hl hproper qs hbs hcs hnd
    (ceilDiv (rp.1 * G.A) rp.2) (BofGen 12072 5179 1726 lv) (WofGen 12072 5179 1726 lv)
    (certK ws) (fun r a => (certK_bounds ws r a).1) (fun r a => (certK_bounds ws r a).2.1)
    (fun r a => (certK_bounds ws r a).2.2) ?_ (hsum12_of_exact lv (hn ▸ hL) hsum)
  intro i _ a η hfit hv hng
  by_contra hfree
  push Not at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free_gen G hG hxt hpos 12072 5179 1726 (by decide) (by decide)
    (by decide) (by decide) ws lv n hn hws hall ρ0 amax hρ0 hru hamax hS0 hS1 hS2
    i (fun k => coord (shape f) k) hlo a η hfit hv hfree
  have hc : (wsCV ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := wsCV_le ws (i + 1) a
  have hr := rhs_le_ord_2298 f G hG hlift hsc hxt hlo hhi hcx
    (K1_13.chart 133380 (Shape.mk G.xb G.xj G.xt).chamber)
    (K1_13.chart 133381 (Shape.mk G.xb G.xj G.xt).chamber)
    hM rp.1 rp.2 (ceilDiv (rp.1 * G.A) rp.2) hden
    (fun ii kk => by have h := hθ ii kk; rw [← hM ii kk] at h; exact h)
    (mul_le_mul_ceilDiv _ _ hden) qs hqs (i + 1) a _ _
    (WofGen 12072 5179 1726 lv i) (BofGen 12072 5179 1726 lv i) η hlt hc hI
  exact hng ⟨hlt, certK_class ws hlt, hr⟩

end

end Koala6974.Left2276GateCore
