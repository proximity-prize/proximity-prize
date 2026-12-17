import ProximityPrize.SubmissionLower.Plucker25P
import ProximityPrize.SubmissionLower.Far7000Chart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Middle-Band Donor Banks for KoalaBear 70.22 Bits (`MiddleBanks7000.lean`)

Covers every integer overhead `h ∈ [1101, 3578]` at `T = 179225` (`radius = 254/803`)
across 25 windows (10 one-pole rows plus 2 two-pole symmetric rows per window = 300 rows total).

1. Fast pure-`Nat` kernel evaluators (`triStatsFast`, `triRankFastB`, `pluckerUGFast`) proved
   exactly equal to `triCount`/`triDegreeSum`/`triIndexSum`, `triRank`, and `(pluckerU, pluckerG)`.
2. Per-window `decide +kernel` certificates (`win0_ok`..`win23_ok`) verifying strictly positive
   Plucker surplus at both window endpoints (hence throughout `[lo, hi]` by affine linearity in `h`),
   together with `A < K1.p` and `0 < S * 179225 + l * h * (D + w) < K1.p`.
3. Top-level instantiation `middle_banks_7000` producing genuine nonzero postgraph 1-pole and
   2-pole donors vanishing on all retained shifts `γ ∈ Γ` and all active Hasse shifts `r ≤ g`.
-/

namespace Koala7000.MiddleBanks

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6971.Order2 (Source2 physical2 sourceHasse2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triLayerRank triRank triLayerFast triRankFast triRank_eq_fast)
open Koala7000.Plucker (cCount rCount uCount gradeU gradeNum gradeG pluckerU pluckerG
  triSum cCountNat rCountNat uCountNat gradeUNat gradeNumNat gradeGNat pluckerUNat pluckerGNat
  cCount_eq_nat rCount_eq_nat pluckerU_eq_nat pluckerG_eq_nat greedyFill greedyFillGo
  TriWeightedAmbient singleBlockPoleSliceSpace triWeightedAmbient_le_rect
  exists_one_pole_donor exists_two_pole_donor evalAt2_zero_of_one_pole evalAt2_zero_of_two_pole
  postgraph2 postgraph2_ne_zero)
open scoped Polynomial BigOperators

/-! ### 1. Pure-`Nat` Kernel Evaluators and Exact Equivalence Proofs -/

def nmin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b
private def nmax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
private def ntri (a b : ℕ) : ℕ := match Nat.ble a b with | true => (b - a + 1) * (a + b) / 2 | false => 0

private lemma ble_match_eq {α : Type*} (a b : ℕ) (x y : α) :
    (match Nat.ble a b with | true => x | false => y) = if a ≤ b then x else y := by
  by_cases hle : a ≤ b
  · rw [Nat.ble_eq.mpr hle, if_pos hle]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact (hle (Nat.ble_eq.mp hb)).elim
    rw [hf, if_neg hle]

private lemma ble_match_eq' {α : Type*} (a b : ℕ) (x y : α) :
    (match Nat.ble a b with | false => y | true => x) = if a ≤ b then x else y := by
  by_cases hle : a ≤ b
  · rw [Nat.ble_eq.mpr hle, if_pos hle]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact (hle (Nat.ble_eq.mp hb)).elim
    rw [hf, if_neg hle]

private lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; rw [ble_match_eq]; split_ifs <;> omega

private lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; rw [ble_match_eq]; split_ifs <;> omega

private lemma ntri_eq (a b : ℕ) : ntri a b = triSum a b := by
  unfold ntri triSum; rw [ble_match_eq]

/-- Pure-`Nat` `cCountNat`. -/
def cFastB (w t u L q k : ℕ) : ℕ :=
  match Nat.ble (w + L) k with
  | true => 0
  | false =>
    let lo := w - k
    let hi := nmin w (w + L - 1 - k)
    match Nat.ble lo hi with
    | false => 0
    | true =>
      let q0 := nmin q t
      let iLo := lo - q0
      let iHi := nmin q0 (nmin u (hi / 2))
      match Nat.ble iLo iHi with
      | false => 0
      | true =>
        let sHi :=
          match Nat.ble q0 hi with
          | true =>
            let b1 := nmin iHi (hi - q0)
            let a2 := nmax iLo (hi - q0 + 1)
            (match Nat.ble iLo b1 with | true => (b1 - iLo + 1) * q0 | false => 0) +
            (match Nat.ble a2 iHi with | true => (iHi - a2 + 1) * hi - ntri a2 iHi | false => 0)
          | false => (iHi - iLo + 1) * hi - ntri iLo iHi
        let sLo :=
          match Nat.ble 1 lo with
          | true =>
            let m := (lo - 1) / 2
            let d1 := nmin iHi m
            let c2 := nmax iLo (m + 1)
            (match Nat.ble iLo d1 with | true => (d1 - iLo + 1) * lo - ntri iLo d1 | false => 0) +
            (match Nat.ble c2 iHi with | true => ntri c2 iHi | false => 0)
          | false => ntri iLo iHi
        sHi + (iHi - iLo + 1) - sLo

/-- Pure-`Nat` `rCountNat`. -/
def rFastB (w L g q k : ℕ) : ℕ :=
  let P := w + L
  let Qk := q + k
  let h1Hi := nmin q g
  let h1Lo := match Nat.ble (Qk + 1) P with | true => 0 | false => Qk + 1 - P
  let part1 :=
    match Nat.ble h1Lo h1Hi with
    | false => 0
    | true =>
      match Nat.ble (P + 1) (q + 1 + Qk) with
      | true =>
        let cut := (q + Qk - P) / 2
        let b1 := nmin h1Hi cut
        let a2 := nmax h1Lo (cut + 1)
        (match Nat.ble h1Lo b1 with | true => (b1 - h1Lo + 1) * P + ntri h1Lo b1 - (b1 - h1Lo + 1) * Qk | false => 0) +
        (match Nat.ble a2 h1Hi with | true => (h1Hi - a2 + 1) * (q + 1) - ntri a2 h1Hi | false => 0)
      | false => (h1Hi - h1Lo + 1) * (q + 1) - ntri h1Lo h1Hi
  let part2 :=
    match Nat.ble (Qk + 1) (P + 3 * g) with
    | false => 0
    | true =>
      let R2 := P + 3 * g - Qk
      let h2Lo := g + 1
      let h2Hi := nmin q ((R2 - 1) / 2)
      match Nat.ble h2Lo h2Hi with
      | false => 0
      | true =>
        match Nat.ble (q + 1) R2 with
        | true =>
          let d1 := nmin h2Hi (R2 - q - 1)
          let c2 := nmax h2Lo (R2 - q)
          (match Nat.ble h2Lo d1 with | true => (d1 - h2Lo + 1) * (q + 1) - ntri h2Lo d1 | false => 0) +
          (match Nat.ble c2 h2Hi with | true => (h2Hi - c2 + 1) * R2 - 2 * ntri c2 h2Hi | false => 0)
        | false => (h2Hi - h2Lo + 1) * R2 - 2 * ntri h2Lo h2Hi
  part1 + part2

private lemma cFastB_eq (w t u L q k : ℕ) : cFastB w t u L q k = cCount w t u L q k := by
  rw [cCount_eq_nat]
  unfold cFastB cCountNat
  dsimp only
  simp only [ble_match_eq, ble_match_eq', nmin_eq, nmax_eq, ntri_eq]
  by_cases h1 : w + L ≤ k
  · simp only [h1, show k ≥ w + L by omega, ↓reduceIte]
  · simp only [h1, show ¬(k ≥ w + L) by omega, ↓reduceIte]
    by_cases h2 : w - k ≤ min w (w + L - 1 - k)
    · simp only [h2, show ¬(w - k > min w (w + L - 1 - k)) by omega, ↓reduceIte]
      by_cases h3 : w - k - min q t ≤ min (min q t) (min u (min w (w + L - 1 - k) / 2))
      · simp only [h3, show ¬(w - k - min q t > min (min q t) (min u (min w (w + L - 1 - k) / 2))) by omega, ↓reduceIte]
        have hHi :
            (if min q t ≤ min w (w + L - 1 - k) then
              (if w - k - min q t ≤ min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) (min w (w + L - 1 - k) - min q t)
                then (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) (min w (w + L - 1 - k) - min q t) - (w - k - min q t) + 1) * min q t else 0) +
              (if max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1) ≤ min (min q t) (min u (min w (w + L - 1 - k) / 2))
                then (min (min q t) (min u (min w (w + L - 1 - k) / 2)) - max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1) + 1) * min w (w + L - 1 - k) -
                  triSum (max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1)) (min (min q t) (min u (min w (w + L - 1 - k) / 2))) else 0)
            else (min (min q t) (min u (min w (w + L - 1 - k) / 2)) - (w - k - min q t) + 1) * min w (w + L - 1 - k) -
              triSum (w - k - min q t) (min (min q t) (min u (min w (w + L - 1 - k) / 2)))) =
            (if min w (w + L - 1 - k) ≥ min q t then
              (if w - k - min q t ≤ min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) (min w (w + L - 1 - k) - min q t)
                then (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) (min w (w + L - 1 - k) - min q t) - (w - k - min q t) + 1) * min q t else 0) +
              (if max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1) ≤ min (min q t) (min u (min w (w + L - 1 - k) / 2))
                then (min (min q t) (min u (min w (w + L - 1 - k) / 2)) - max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1) + 1) * min w (w + L - 1 - k) -
                  triSum (max (w - k - min q t) (min w (w + L - 1 - k) - min q t + 1)) (min (min q t) (min u (min w (w + L - 1 - k) / 2))) else 0)
            else (min (min q t) (min u (min w (w + L - 1 - k) / 2)) - (w - k - min q t) + 1) * min w (w + L - 1 - k) -
              triSum (w - k - min q t) (min (min q t) (min u (min w (w + L - 1 - k) / 2)))) := by
          by_cases h4 : min q t ≤ min w (w + L - 1 - k)
          · simp only [h4, show min w (w + L - 1 - k) ≥ min q t by omega, ↓reduceIte]
          · simp only [h4, show ¬(min w (w + L - 1 - k) ≥ min q t) by omega, ↓reduceIte]
        have hLo :
            (if 1 ≤ w - k then
              (if w - k - min q t ≤ min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2)
                then (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2) - (w - k - min q t) + 1) * (w - k) -
                  triSum (w - k - min q t) (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2)) else 0) +
              (if max (w - k - min q t) ((w - k - 1) / 2 + 1) ≤ min (min q t) (min u (min w (w + L - 1 - k) / 2))
                then triSum (max (w - k - min q t) ((w - k - 1) / 2 + 1)) (min (min q t) (min u (min w (w + L - 1 - k) / 2))) else 0)
            else triSum (w - k - min q t) (min (min q t) (min u (min w (w + L - 1 - k) / 2)))) =
            (if w - k > 0 then
              (if w - k - min q t ≤ min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2)
                then (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2) - (w - k - min q t) + 1) * (w - k) -
                  triSum (w - k - min q t) (min (min (min q t) (min u (min w (w + L - 1 - k) / 2))) ((w - k - 1) / 2)) else 0) +
              (if max (w - k - min q t) ((w - k - 1) / 2 + 1) ≤ min (min q t) (min u (min w (w + L - 1 - k) / 2))
                then triSum (max (w - k - min q t) ((w - k - 1) / 2 + 1)) (min (min q t) (min u (min w (w + L - 1 - k) / 2))) else 0)
            else triSum (w - k - min q t) (min (min q t) (min u (min w (w + L - 1 - k) / 2)))) := by
          by_cases h5 : 1 ≤ w - k
          · simp only [h5, show w - k > 0 by omega, ↓reduceIte]
          · simp only [h5, show ¬(w - k > 0) by omega, ↓reduceIte]
        rw [hHi, hLo]
      · simp only [h3, show w - k - min q t > min (min q t) (min u (min w (w + L - 1 - k) / 2)) by omega, ↓reduceIte]
    · simp only [h2, show w - k > min w (w + L - 1 - k) by omega, ↓reduceIte]

private lemma rFastB_eq (w L g q k : ℕ) : rFastB w L g q k = rCount w L g q k := by
  rw [rCount_eq_nat]
  unfold rFastB rCountNat
  dsimp only
  simp only [ble_match_eq, ble_match_eq', nmin_eq, nmax_eq, ntri_eq]
  congr 1

/-- Closed-form asymptotic rank `rInf g M = #{(y, h) : y + 2h < M - g + 3 min(h, g)}`. -/
def rInf (g M : ℕ) : ℕ :=
  let p1 :=
    match Nat.ble g M with
    | true => (g + 1) * (M - g) + g * (g + 1) / 2
    | false => M * (M + 1) / 2
  let p2 :=
    match Nat.ble 3 M with
    | false => 0
    | true =>
      let m := (M - 1) / 2
      m * (M - m - 1)
  p1 + p2

private lemma rInf_mono (g : ℕ) {M1 M2 : ℕ} (h : M1 ≤ M2) : rInf g M1 ≤ rInf g M2 := by
  have hstep : ∀ M : ℕ, rInf g M ≤ rInf g (M + 1) := by
    intro M
    unfold rInf
    dsimp only
    simp only [ble_match_eq, ble_match_eq']
    have hp1 : (if g ≤ M then (g + 1) * (M - g) + g * (g + 1) / 2 else M * (M + 1) / 2) ≤
        (if g ≤ M + 1 then (g + 1) * (M + 1 - g) + g * (g + 1) / 2 else (M + 1) * (M + 2) / 2) := by
      by_cases h1 : g ≤ M
      · rw [if_pos h1, if_pos (by omega)]
        have hsub : M + 1 - g = (M - g) + 1 := by omega
        rw [hsub, mul_add, mul_one]; linarith
      · by_cases h2 : g ≤ M + 1
        · have hg : g = M + 1 := by omega
          subst hg
          rw [if_neg h1, if_pos le_rfl, Nat.sub_self, mul_zero, zero_add]
          have : M * (M + 1) ≤ (M + 1) * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
          exact Nat.div_le_div_right this
        · rw [if_neg h1, if_neg h2]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have hp2 : (if 3 ≤ M then (M - 1) / 2 * (M - (M - 1) / 2 - 1) else 0) ≤
        (if 3 ≤ M + 1 then (M + 1 - 1) / 2 * (M + 1 - (M + 1 - 1) / 2 - 1) else 0) := by
      simp only [Nat.add_sub_cancel]
      by_cases h3 : 3 ≤ M
      · rw [if_pos h3, if_pos (by omega)]
        have hd1 : (M - 1) / 2 ≤ M / 2 := Nat.div_le_div_right (by omega)
        have hd2 : M - (M - 1) / 2 - 1 ≤ M + 1 - M / 2 - 1 := by omega
        exact Nat.mul_le_mul hd1 hd2
      · rw [if_neg h3]; exact Nat.zero_le _
    exact Nat.add_le_add hp1 hp2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc]; exact le_trans (ih (by omega)) (hstep (M1 + d))

private lemma cCount_q_min (w t u L q k : ℕ) :
    cCount w t u L q k = cCount w t u L (min q t) k := by
  unfold cCount; simp [min_self]

private lemma cCount_mid_eq {w t u L q k : ℕ} (hk1 : w ≤ k) (hk2 : k < L) :
    cCount w t u L q k = cCount w t u L q w := by
  unfold cCount
  congr 1; ext ji
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor <;> rintro ⟨hmem, h1, h2, h3, h4⟩ <;> exact ⟨hmem, h1, h2, by omega, by omega⟩

private lemma cCount_le_mid {w t u L q k : ℕ} (hL : w < L) :
    cCount w t u L q k ≤ cCount w t u L t w := by
  unfold cCount
  apply Finset.card_le_card
  intro ji hji
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji ⊢
  exact ⟨⟨by omega, hji.1.2⟩, hji.2.1, hji.2.2.1, by omega, by omega⟩

private lemma rCount_eq_zero_of_ge {w L g q k : ℕ} (hge : w + L + g ≤ q + k) :
    rCount w L g q k = 0 := by
  unfold rCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro yh _; omega

private lemma rCount_ge_sq (w L g q k : ℕ) (hkl : q + k < w + L) :
    let m := min (q / 2) ((w + L - 1 - q - k) / 3)
    (m + 1) * (m + 1) ≤ rCount w L g q k := by
  intro m
  unfold rCount
  have hsub : (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ⊆
      ((Finset.range (q + 1)) ×ˢ (Finset.range (q + 1))).filter
        (fun yh => yh.1 + yh.2 ≤ q ∧ yh.1 + q + k + 2 * yh.2 < w + L + 3 * min yh.2 g) := by
    intro yh hyh
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hyh ⊢
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_product, Finset.card_range] using hcard

private lemma cCount_le_rCount_of_three_q {w t u L g q k : ℕ} (h3 : 3 * q + k < w + L) :
    cCount w t u L q k ≤ rCount w L g q k := by
  unfold cCount rCount
  let f : ℕ × ℕ → ℕ × ℕ := fun ji => (ji.1 - ji.2, ji.2)
  have hsub : (((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)).image f ⊆
      ((Finset.range (q + 1)) ×ˢ (Finset.range (q + 1))).filter
        (fun yh => yh.1 + yh.2 ≤ q ∧ yh.1 + q + k + 2 * yh.2 < w + L + 3 * min yh.2 g) := by
    intro yh hyh
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hyh ⊢
    rcases hyh with ⟨⟨j, i⟩, ⟨⟨hj, hi⟩, h1, h2, h3', h4⟩, rfl⟩
    simp only [f]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hinj : Set.InjOn f (((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L) : Set (ℕ × ℕ)) := by
    rintro ⟨j1, i1⟩ h1 ⟨j2, i2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

private lemma rCount_eq_rInf {w L g q k : ℕ} (hbound : w + L + 3 * g ≤ 2 * q + k)
    (hlt : q + k < w + L + g) :
    rCount w L g q k = rInf g (w + L + g - (q + k)) := by
  set M := w + L + g - (q + k)
  have hM_pos : 0 < M := by omega
  have hq_ge : M + 2 * g ≤ q := by omega
  rw [rCount_eq_nat]
  unfold rCountNat rInf
  simp only [ble_match_eq, ble_match_eq']
  have hP : w + L + g = q + k + M := by omega
  have h1Hi : min q g = g := Nat.min_eq_right (by omega)
  have hp1 :
      (let P := w + L
       let Qk := q + k
       let h1Hi := min q g
       let h1Lo := if P > Qk then 0 else Qk + 1 - P
       if h1Lo ≤ h1Hi then
         if q + 1 + Qk > P then
           let cut := (q + Qk - P) / 2
           let b1 := min h1Hi cut
           let a2 := max h1Lo (cut + 1)
           (if h1Lo ≤ b1 then (b1 - h1Lo + 1) * P + triSum h1Lo b1 - (b1 - h1Lo + 1) * Qk else 0) +
           (if a2 ≤ h1Hi then (h1Hi - a2 + 1) * (q + 1) - triSum a2 h1Hi else 0)
         else (h1Hi - h1Lo + 1) * (q + 1) - triSum h1Lo h1Hi
       else 0) =
      (if g ≤ M then (g + 1) * (M - g) + g * (g + 1) / 2 else M * (M + 1) / 2) := by
    dsimp only
    rw [h1Hi]
    have hgt : q + 1 + (q + k) > w + L := by omega
    have hcut : g ≤ (q + (q + k) - (w + L)) / 2 := by omega
    have hb1 : min g ((q + (q + k) - (w + L)) / 2) = g := Nat.min_eq_left hcut
    by_cases hgm : g ≤ M
    · have hPQ : w + L > q + k ∨ (w + L = q + k ∧ g = M) := by omega
      have h1Lo : (if w + L > q + k then 0 else q + k + 1 - (w + L)) = if g = M then 1 else 0 := by
        split_ifs <;> omega
      rw [if_pos hgm, if_pos hgt, hb1]
      by_cases heq : g = M
      · rw [if_neg (by omega : ¬(w + L > q + k))]
        have hlo1 : q + k + 1 - (w + L) = 1 := by omega
        rw [hlo1]
        by_cases hg0 : g = 0
        · omega
        · rw [if_pos (by omega : 1 ≤ g), if_pos (by omega : 1 ≤ g),
            if_neg (by omega : ¬(max 1 ((q + (q + k) - (w + L)) / 2 + 1) ≤ g)), add_zero,
            show M - g = 0 by omega, mul_zero, zero_add]
          unfold triSum; rw [if_pos (by omega : 1 ≤ g)]
          have hsub : g - 1 + 1 = g := by omega
          have hPQeq : w + L = q + k := by omega
          rw [hsub, hPQeq, show g * (q + k) + g * (1 + g) / 2 - g * (q + k) = g * (1 + g) / 2 by omega]
          congr 1; ring
      · rw [if_pos (by omega : w + L > q + k), if_pos (Nat.zero_le g), if_pos (Nat.zero_le g),
          if_neg (by omega : ¬(max 0 ((q + (q + k) - (w + L)) / 2 + 1) ≤ g)), add_zero]
        unfold triSum; rw [if_pos (Nat.zero_le g)]
        have hPQ2 : w + L - (q + k) = M - g := by omega
        have hmul : (g + 1) * (w + L) + (g - 0 + 1) * (0 + g) / 2 - (g + 1) * (q + k) =
            (g + 1) * (M - g) + g * (g + 1) / 2 := by
          have hmul1 : (g + 1) * (w + L) = (g + 1) * (q + k) + (g + 1) * (M - g) := by
            rw [← mul_add]; congr 1; omega
          have hmul2 : (g - 0 + 1) * (0 + g) = g * (g + 1) := by simp [Nat.sub_zero, mul_comm]
          rw [hmul1, hmul2]
          omega
        exact hmul
    · rw [if_neg hgm, if_neg (by omega : ¬(w + L > q + k)), if_pos hgt, hb1]
      have hlo : q + k + 1 - (w + L) = g + 1 - M := by omega
      rw [hlo, if_pos (by omega : g + 1 - M ≤ g), if_pos (by omega : g + 1 - M ≤ g),
        if_neg (by omega : ¬(max (g + 1 - M) ((q + (q + k) - (w + L)) / 2 + 1) ≤ g)), add_zero]
      unfold triSum; rw [if_pos (by omega : g + 1 - M ≤ g)]
      have hlen : g - (g + 1 - M) + 1 = M := by omega
      have hsum : g + 1 - M + g = 2 * g + 1 - M := by omega
      rw [hlen, hsum]
      have h2div : 2 * (M * (2 * g + 1 - M) / 2) = M * (2 * g + 1 - M) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (2 * g + 1 - (r + r)), by rw [hr]; ring⟩
        · have hsub : 2 * g + 1 - (2 * r + 1) = 2 * (g - r) := by omega
          exact ⟨(2 * r + 1) * (g - r), by rw [hr, hsub]; ring⟩
      have h2div2 : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (r + r + 1), by rw [hr]; ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
      have hEq : M * (w + L) + M * (2 * g + 1 - M) / 2 = M * (q + k) + M * (M + 1) / 2 := by
        have h2 : 2 * (M * (w + L)) + 2 * (M * (2 * g + 1 - M) / 2) =
            2 * (M * (q + k)) + 2 * (M * (M + 1) / 2) := by
          rw [h2div, h2div2]
          zify [show M ≤ 2 * g + 1 by omega]
          have hPz : (w + L : ℤ) + g = q + k + M := by omega
          nlinarith
        omega
      omega
  have hp2 :
      (let P := w + L
       let Qk := q + k
       if P + 3 * g > Qk then
         let R2 := P + 3 * g - Qk
         let h2Lo := g + 1
         let h2Hi := min q ((R2 - 1) / 2)
         if h2Lo ≤ h2Hi then
           if R2 ≥ q + 1 then
             let d1 := min h2Hi (R2 - q - 1)
             let c2 := max h2Lo (R2 - q)
             (if h2Lo ≤ d1 then (d1 - h2Lo + 1) * (q + 1) - triSum h2Lo d1 else 0) +
             (if c2 ≤ h2Hi then (h2Hi - c2 + 1) * R2 - 2 * triSum c2 h2Hi else 0)
           else (h2Hi - h2Lo + 1) * R2 - 2 * triSum h2Lo h2Hi
         else 0
       else 0) =
      (if 3 ≤ M then (M - 1) / 2 * (M - (M - 1) / 2 - 1) else 0) := by
    dsimp only
    have hgt : w + L + 3 * g > q + k := by omega
    rw [if_pos hgt]
    have hR2 : w + L + 3 * g - (q + k) = M + 2 * g := by omega
    rw [hR2]
    have hltq : ¬(M + 2 * g ≥ q + 1) := by omega
    have hhi : min q ((M + 2 * g - 1) / 2) = g + (M - 1) / 2 := by omega
    rw [hhi]
    by_cases h3 : 3 ≤ M
    · rw [if_pos h3, if_pos (by omega : g + 1 ≤ g + (M - 1) / 2), if_neg hltq]
      unfold triSum; rw [if_pos (by omega : g + 1 ≤ g + (M - 1) / 2)]
      set m := (M - 1) / 2
      have hlen : g + m - (g + 1) + 1 = m := by omega
      have hsum : g + 1 + (g + m) = 2 * g + m + 1 := by omega
      rw [hlen, hsum]
      have h2div : 2 * (m * (2 * g + m + 1) / 2) = m * (2 * g + m + 1) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (2 * g + (r + r) + 1), by rw [hr]; ring⟩
        · exact ⟨(2 * r + 1) * (g + r + 1), by rw [hr]; ring⟩
      rw [h2div]
      have hsub1 : m * (M + 2 * g) - m * (2 * g + m + 1) = m * (M - m - 1) := by
        zify [show m ≤ M by omega, show 1 ≤ M - m by omega,
          show m * (2 * g + m + 1) ≤ m * (M + 2 * g) by exact Nat.mul_le_mul_left m (by omega)]
        ring
      exact hsub1
    · rw [if_neg h3, if_neg (by omega : ¬(g + 1 ≤ g + (M - 1) / 2))]
  rw [hp1, hp2]

/-- Precomputed `cCount` table for `k ∈ [w, L - 1]` and `q < min (D + 1) t`. -/
def buildCMid (w t u L : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | rem + 1, q => cFastB w t u L q w :: buildCMid w t u L rem (q + 1)

/-- Precomputed `rInf g M` table for `M = 1, 2, ...` while `rInf g M < cMax`. -/
def buildRInf (g cMax : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, M =>
    let r := rInf g M
    match Nat.ble cMax r with
    | true => []
    | false => r :: buildRInf g cMax fuel (M + 1)

/-- Closed-form greedy fill for constant capacity `cFull` on `q ∈ [t, D]`. -/
def greedyTailB (cFull t D z : ℕ) : ℕ :=
  match cFull with
  | 0 => 0
  | _ =>
    match z with
    | 0 => 0
    | _ =>
      match Nat.ble t D with
      | false => 0
      | true =>
        let len := D - t + 1
        let nFull := nmin len (z / cFull)
        let fullSum := cFull * (nFull * t + nFull * (nFull - 1) / 2)
        let rem := z - nFull * cFull
        match Nat.ble (nFull + 1) len with
        | true => fullSum + (t + nFull) * rem
        | false => fullSum

def greedyFromList (cFull D : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], q, z, acc => acc + greedyTailB cFull q D z
  | c :: cs, q, z, acc =>
    match z with
    | 0 => acc
    | _ =>
      let take := nmin z c
      greedyFromList cFull D cs (q + 1) (z - take) (acc + q * take)

def greedyHeadB (w t u L k cFull D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, q, z, acc => acc + greedyTailB cFull q D z
  | rem + 1, q, z, acc =>
    match z with
    | 0 => acc
    | _ =>
      let c := cFastB w t u L q k
      let take := nmin z c
      greedyHeadB w t u L k cFull D rem (q + 1) (z - take) (acc + q * take)

def sumRInfBand (base qInfMin D cFull : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, az, an => (az, an)
  | r :: rs, M, az, an =>
    match Nat.ble M base with
    | false => (az, an)
    | true =>
      let q := base - M
      match Nat.ble qInfMin q with
      | false => (az, an)
      | true =>
        match Nat.ble q D with
        | true =>
          let av := cFull - r
          sumRInfBand base qInfMin D cFull rs (M + 1) (az + av) (an + q * av)
        | false => sumRInfBand base qInfMin D cFull rs (M + 1) az an

def loopRangeQ (w t u L g k cFull : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, az, an => (az, an)
  | rem + 1, q, az, an =>
    let c := match Nat.ble t q with | true => cFull | false => cFastB w t u L q k
    let av :=
      match c with
      | 0 => 0
      | _ =>
        match Nat.ble (w + L + g) (q + k) with
        | true => c
        | false =>
          match Nat.ble (q + k + 1) (w + L) with
          | true =>
            let m := nmin (q / 2) ((w + L - 1 - q - k) / 3)
            match Nat.ble c ((m + 1) * (m + 1)) with
            | true => 0
            | false => c - rFastB w L g q k
          | false => c - rFastB w L g q k
    loopRangeQ w t u L g k cFull rem (q + 1) (az + av) (an + q * av)

def gradeUGFast (D w t u L g sBound : ℕ) (cMidList rInfList : List ℕ) (cMidFull : ℕ) (k : ℕ) : ℕ × ℕ :=
  let isMid := Nat.ble w k && Nat.ble (k + 1) L
  let cFull := match isMid with | true => cMidFull | false => cFastB w t u L t k
  let base := w + L + g - k
  let qTail := nmin (D + 1) (nmax t base)
  let tailCnt := D + 1 - qTail
  let zTail := tailCnt * cFull
  let numTail := cFull * (tailCnt * qTail + tailCnt * (tailCnt - 1) / 2)
  let qInfMin := nmin qTail (nmax t ((w + L + 3 * g - k + 1) / 2))
  let (zMid, numMid) := sumRInfBand base qInfMin D cFull rInfList 1 zTail numTail
  let qLo := nmin qInfMin ((w + L - k) / 3)
  let qSkipA := nmin qInfMin (nmax qLo (2 * sBound))
  let qSkipB := nmin qInfMin (nmax qSkipA (w + L - k - 3 * sBound))
  let (z1, num1) := loopRangeQ w t u L g k cFull (qSkipA - qLo) qLo zMid numMid
  let (z, num) := loopRangeQ w t u L g k cFull (qInfMin - qSkipB) qSkipB z1 num1
  let gfill :=
    match z with
    | 0 => 0
    | _ =>
      match isMid with
      | true => greedyFromList cFull D cMidList 0 z 0
      | false => greedyHeadB w t u L k cFull D (nmin (D + 1) t) 0 z 0
  (z, num - gfill)

def pluckerUGFast (D w t u L g : ℕ) : ℕ × ℕ :=
  let cMidFull := cFastB w t u L t w
  let sBound := Nat.sqrt cMidFull
  let cMidList := buildCMid w t u L (nmin (D + 1) t) 0
  let rInfList := buildRInf g cMidFull 200 1
  let rec loopK : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, accU, accG => (accU, accG)
    | k + 1, accU, accG =>
      let (z, gr) := gradeUGFast D w t u L g sBound cMidList rInfList cMidFull k
      loopK k (accU + z) (accG + gr)
  loopK (w + L) 0 0

private lemma greedyFillGo_zero (c : ℕ → ℕ) (rem q : ℕ) :
    greedyFillGo c rem q 0 = 0 := by
  induction rem generalizing q with
  | zero => rfl
  | succ rem ih => simp [greedyFillGo, ih]

private lemma greedyFillGo_const (c : ℕ → ℕ) (cFull : ℕ) (rem q z : ℕ)
    (hc : ∀ i < rem, c (q + i) = cFull) :
    greedyFillGo c rem q z =
      if rem = 0 then 0 else greedyTailB cFull q (q + rem - 1) z := by
  induction rem generalizing q z with
  | zero => simp [greedyFillGo]
  | succ rem ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hc0 : c q = cFull := by simpa using hc 0 (Nat.zero_lt_succ rem)
    have hcrest : ∀ i < rem, c (q + 1 + i) = cFull := fun i hi => by
      have := hc (i + 1) (by omega)
      rwa [show q + (i + 1) = q + 1 + i by omega] at this
    rw [greedyFillGo, hc0, ih (q + 1) (z - min z cFull) hcrest]
    cases cFull with
    | zero => simp [greedyTailB, greedyFillGo_zero]
    | succ cf =>
      cases z with
      | zero => simp [greedyTailB]
      | succ z0 =>
        set cF := cf + 1
        set zv := z0 + 1
        simp only [greedyTailB, ble_match_eq, ble_match_eq', nmin_eq]
        have hqle : q ≤ q + (rem + 1) - 1 := by omega
        have hlen : q + (rem + 1) - 1 - q + 1 = rem + 1 := by omega
        rw [if_pos hqle, hlen]
        cases rem with
        | zero =>
          simp only [↓reduceIte, add_zero, zero_add]
          by_cases hcz : zv < cF
          · have hdiv : zv / cF = 0 := Nat.div_eq_of_lt hcz
            rw [hdiv, Nat.min_eq_right (Nat.zero_le 1), Nat.min_eq_left (by omega)]
            simp
          · have hdiv : 1 ≤ zv / cF := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            rw [Nat.min_eq_left hdiv, Nat.min_eq_right (by omega)]
            simp [mul_comm]
        | succ r1 =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          by_cases hcz : zv < cF
          · have hdiv : zv / cF = 0 := Nat.div_eq_of_lt hcz
            have hmin : min zv cF = zv := Nat.min_eq_left (by omega)
            rw [hmin, Nat.sub_self, hdiv, Nat.min_eq_right (Nat.zero_le _)]
            simp
          · have hmin : min zv cF = cF := Nat.min_eq_right (by omega)
            rw [hmin]
            by_cases hz_eq : zv - cF = 0
            · have hzc : zv = cF := by omega
              rw [hz_eq]
              have hdiv : zv / cF = 1 := by rw [hzc, Nat.div_self (by omega)]
              rw [hdiv, Nat.min_eq_right (by omega : 1 ≤ r1 + 1 + 1)]
              simp [hzc, mul_comm]
            · obtain ⟨z', hz'⟩ := Nat.exists_eq_succ_of_ne_zero hz_eq
              rw [hz']
              simp only [ble_match_eq, ble_match_eq', nmin_eq]
              have hq1le : q + 1 ≤ q + 1 + (r1 + 1) - 1 := by omega
              have hlen1 : q + 1 + (r1 + 1) - 1 - (q + 1) + 1 = r1 + 1 := by omega
              rw [if_pos hq1le, hlen1]
              have hdiv_step : zv / cF = (z' + 1) / cF + 1 := by
                have h1 : zv = (z' + 1) + cF := by omega
                rw [h1, Nat.add_div_right _ (by omega)]
              rw [hdiv_step, show min (r1 + 1 + 1) ((z' + 1) / cF + 1) = min (r1 + 1) ((z' + 1) / cF) + 1 by omega]
              set nf := min (r1 + 1) ((z' + 1) / cF)
              have htri_step : (nf + 1) * q + (nf + 1) * nf / 2 =
                  q + (nf * (q + 1) + nf * (nf - 1) / 2) := by
                cases nf with
                | zero => simp
                | succ m =>
                  have h2a : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) := by
                    apply Nat.mul_div_cancel'
                    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
                    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
                    · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
                  have h2b : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
                    apply Nat.mul_div_cancel'
                    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
                    · exact ⟨(2 * k + 1) * k, by ring⟩
                    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
                  have h2eq : 2 * ((m + 1 + 1) * q + (m + 1 + 1) * (m + 1) / 2) =
                      2 * (q + ((m + 1) * (q + 1) + (m + 1) * m / 2)) := by
                    rw [show m + 1 + 1 = m + 2 by omega, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, h2a, h2b]
                    ring
                  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
              have hrem : zv - (nf + 1) * cF = (z' + 1) - nf * cF := by
                have h1 : zv = (z' + 1) + cF := by omega
                rw [h1, Nat.add_mul, one_mul]; omega
              have hsub1 : nf + 1 - 1 = nf := Nat.add_sub_cancel nf 1
              by_cases hlt : nf + 1 ≤ r1 + 1
              · rw [if_pos hlt, if_pos (by omega : nf + 1 + 1 ≤ r1 + 1 + 1), hrem, hsub1, htri_step, mul_add]
                dsimp only [cF, zv]
                change q * cf + q * 1 + ((cf + 1) * (nf * (q + 1) + nf * (nf - 1) / 2) +
                    (q + 1 + nf) * (z' + 1 - nf * (cf + 1))) =
                  (cf + 1) * (q + (nf * (q + 1) + nf * (nf - 1) / 2)) +
                    (q + (nf + 1)) * (z' + 1 - nf * (cf + 1))
                ring
              · rw [if_neg hlt, if_neg (by omega : ¬(nf + 1 + 1 ≤ r1 + 1 + 1)), hsub1, htri_step, mul_add]
                dsimp only [cF, zv]
                change q * cf + q * 1 + (cf + 1) * (nf * (q + 1) + nf * (nf - 1) / 2) =
                  (cf + 1) * (q + (nf * (q + 1) + nf * (nf - 1) / 2))
                ring

private lemma greedyHeadB_eq (w t u L k D : ℕ) (rem q z acc : ℕ)
    (hq : q + rem = min (D + 1) t) :
    greedyHeadB w t u L k (cFastB w t u L t k) D rem q z acc =
      acc + greedyFillGo (fun j => cCount w t u L j k) (D + 1 - q) q z := by
  induction rem generalizing q z acc with
  | zero =>
    unfold greedyHeadB
    have hqeq : q = min (D + 1) t := by omega
    rw [greedyFillGo_const _ (cFastB w t u L t k) (D + 1 - q) q z]
    · congr 1
      by_cases hrem0 : D + 1 - q = 0
      · rw [if_pos hrem0]
        unfold greedyTailB
        cases cFastB w t u L t k <;> cases z <;> simp [ble_match_eq, ble_match_eq', show ¬(q ≤ D) by omega]
      · rw [if_neg hrem0, show q + (D + 1 - q) - 1 = D by omega]
    · intro i _
      rw [cFastB_eq, cCount_q_min w t u L (q + i) k, Nat.min_eq_right (by omega)]
  | succ rem ih =>
    cases z with
    | zero => simp [greedyHeadB, greedyFillGo_zero]
    | succ z0 =>
      have hstep : greedyHeadB w t u L k (cFastB w t u L t k) D (rem + 1) q (z0 + 1) acc =
          greedyHeadB w t u L k (cFastB w t u L t k) D rem (q + 1)
            (z0 + 1 - nmin (z0 + 1) (cFastB w t u L q k)) (acc + q * nmin (z0 + 1) (cFastB w t u L q k)) := rfl
      have hsub : D + 1 - q = (D + 1 - (q + 1)) + 1 := by omega
      rw [hstep, hsub, greedyFillGo, ih (q + 1) _ _ (by omega), cFastB_eq w t u L q k, nmin_eq]
      ring

private lemma greedyFromList_eq (w t u L k D : ℕ) (hk1 : w ≤ k) (hk2 : k < L)
    (rem q z acc : ℕ) (hq : q + rem = min (D + 1) t) :
    greedyFromList (cFastB w t u L t w) D (buildCMid w t u L rem q) q z acc =
      acc + greedyFillGo (fun j => cCount w t u L j k) (D + 1 - q) q z := by
  induction rem generalizing q z acc with
  | zero =>
    unfold buildCMid greedyFromList
    rw [greedyFillGo_const _ (cFastB w t u L t w) (D + 1 - q) q z]
    · congr 1
      by_cases hrem0 : D + 1 - q = 0
      · rw [if_pos hrem0]
        unfold greedyTailB
        cases cFastB w t u L t w <;> cases z <;> simp [ble_match_eq, ble_match_eq', show ¬(q ≤ D) by omega]
      · rw [if_neg hrem0, show q + (D + 1 - q) - 1 = D by omega]
    · intro i _
      rw [cFastB_eq, cCount_mid_eq hk1 hk2, cCount_q_min w t u L (q + i) w, Nat.min_eq_right (by omega)]
  | succ rem ih =>
    cases z with
    | zero => simp [buildCMid, greedyFromList, greedyFillGo_zero]
    | succ z0 =>
      have hstep : greedyFromList (cFastB w t u L t w) D (buildCMid w t u L (rem + 1) q) q (z0 + 1) acc =
          greedyFromList (cFastB w t u L t w) D (buildCMid w t u L rem (q + 1)) (q + 1)
            (z0 + 1 - nmin (z0 + 1) (cFastB w t u L q w)) (acc + q * nmin (z0 + 1) (cFastB w t u L q w)) := rfl
      have hsub : D + 1 - q = (D + 1 - (q + 1)) + 1 := by omega
      rw [hstep, hsub, greedyFillGo, ih (q + 1) _ _ (by omega), cFastB_eq w t u L q w, cCount_mid_eq hk1 hk2, nmin_eq]
      ring

private lemma loopRangeQ_eq (w t u L g k : ℕ) (rem q az an : ℕ) :
    loopRangeQ w t u L g k (cFastB w t u L t k) rem q az an =
      (az + ∑ j ∈ Finset.Ico q (q + rem), uCount w t u L g j k,
       an + ∑ j ∈ Finset.Ico q (q + rem), j * uCount w t u L g j k) := by
  induction rem generalizing q az an with
  | zero => simp [loopRangeQ]
  | succ rem ih =>
    unfold loopRangeQ
    have hc_eq : (match Nat.ble t q with | true => cFastB w t u L t k | false => cFastB w t u L q k) =
        cCount w t u L q k := by
      rw [ble_match_eq, cFastB_eq, cFastB_eq]
      split_ifs with hq
      · rw [cCount_q_min w t u L q k, Nat.min_eq_right hq]
      · rfl
    have hav_eq :
        (let c := match Nat.ble t q with | true => cFastB w t u L t k | false => cFastB w t u L q k
         match c with
         | 0 => 0
         | _ =>
           match Nat.ble (w + L + g) (q + k) with
           | true => c
           | false =>
             match Nat.ble (q + k + 1) (w + L) with
             | true =>
               let m := nmin (q / 2) ((w + L - 1 - q - k) / 3)
               match Nat.ble c ((m + 1) * (m + 1)) with
               | true => 0
               | false => c - rFastB w L g q k
             | false => c - rFastB w L g q k) = uCount w t u L g q k := by
      dsimp only
      rw [hc_eq]
      unfold uCount
      cases hc0 : cCount w t u L q k with
      | zero => simp
      | succ c1 =>
        simp only [ble_match_eq, nmin_eq, rFastB_eq]
        split_ifs with hge hlt hsq
        · rw [rCount_eq_zero_of_ge hge, Nat.sub_zero]
        · have hge_r := rCount_ge_sq w L g q k (by omega)
          have hle : c1 + 1 ≤ rCount w L g q k := hsq.trans (by simpa using hge_r)
          exact (Nat.sub_eq_zero_of_le hle).symm
        · rfl
        · rfl
    dsimp only
    rw [hav_eq, ih (q + 1) _ _]
    have hIco : Finset.Ico q (q + (rem + 1)) = insert q (Finset.Ico (q + 1) (q + 1 + rem)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : q ∉ Finset.Ico (q + 1) (q + 1 + rem) := by simp
    rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot]
    ext <;> ring

private lemma sumRInfBand_eq (D w t u L g k : ℕ) (hL : w < L)
    (qInfMin : ℕ) (hqInf_t : t ≤ qInfMin) (hqInf_bnd : ∀ q, qInfMin ≤ q → w + L + 3 * g ≤ 2 * q + k)
    (hqInf_le : qInfMin ≤ min (D + 1) (max t (w + L + g - k)))
    (fuel M az an : ℕ) (hM_pos : 0 < M)
    (hfuel : cFastB w t u L t w ≤ rInf g (M + fuel)) :
    let base := w + L + g - k
    let cFull := cFastB w t u L t k
    let hi := min (D + 1) (base + 1 - M)
    sumRInfBand base qInfMin D cFull (buildRInf g (cFastB w t u L t w) fuel M) M az an =
      (az + ∑ j ∈ Finset.Ico qInfMin hi, uCount w t u L g j k,
       an + ∑ j ∈ Finset.Ico qInfMin hi, j * uCount w t u L g j k) := by
  induction fuel generalizing M az an with
  | zero =>
    unfold buildRInf sumRInfBand
    dsimp only
    have hzero : ∀ j ∈ Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - M)),
        uCount w t u L g j k = 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      unfold uCount
      have hcle : cCount w t u L j k ≤ cFastB w t u L t w := by
        rw [cFastB_eq]; exact cCount_le_mid hL
      have hjlt : j + k < w + L + g := by omega
      rw [rCount_eq_rInf (hqInf_bnd j hj.1) hjlt]
      have hMle : M ≤ w + L + g - (j + k) := by omega
      have hle : cCount w t u L j k ≤ rInf g (w + L + g - (j + k)) :=
        hcle.trans ((by simpa using hfuel : cFastB w t u L t w ≤ rInf g M).trans (rInf_mono g hMle))
      exact Nat.sub_eq_zero_of_le hle
    rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, mul_zero]), add_zero, add_zero]
  | succ fuel ih =>
    unfold buildRInf
    dsimp only
    simp only [ble_match_eq, ble_match_eq']
    by_cases hstop : cFastB w t u L t w ≤ rInf g M
    · rw [if_pos hstop]
      unfold sumRInfBand
      have hzero : ∀ j ∈ Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - M)),
          uCount w t u L g j k = 0 := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        unfold uCount
        have hcle : cCount w t u L j k ≤ cFastB w t u L t w := by
          rw [cFastB_eq]; exact cCount_le_mid hL
        have hjlt : j + k < w + L + g := by omega
        rw [rCount_eq_rInf (hqInf_bnd j hj.1) hjlt]
        have hMle : M ≤ w + L + g - (j + k) := by omega
        exact Nat.sub_eq_zero_of_le (hcle.trans (hstop.trans (rInf_mono g hMle)))
      rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, mul_zero]), add_zero, add_zero]
    · rw [if_neg hstop]
      unfold sumRInfBand
      dsimp only
      simp only [ble_match_eq, ble_match_eq']
      by_cases hMb : M ≤ w + L + g - k
      · rw [if_pos hMb]
        set q := w + L + g - k - M
        by_cases hqq : qInfMin ≤ q
        · rw [if_pos hqq]
          have hfuel' : cFastB w t u L t w ≤ rInf g (M + 1 + fuel) := by
            rwa [show M + 1 + fuel = M + (fuel + 1) by omega]
          by_cases hqD : q ≤ D
          · rw [if_pos hqD, ih (M + 1) _ _ (by omega) hfuel']
            have hav : cFastB w t u L t k - rInf g M = uCount w t u L g q k := by
              unfold uCount
              rw [cFastB_eq, cCount_q_min w t u L q k, Nat.min_eq_right (by omega),
                rCount_eq_rInf (hqInf_bnd q hqq) (by omega), show w + L + g - (q + k) = M by omega]
            rw [hav]
            have hIco : Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - M)) =
                insert q (Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - (M + 1)))) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hnot : q ∉ Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - (M + 1))) := by
              simp only [Finset.mem_Ico]; omega
            rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot]
            ext <;> ring
          · rw [if_neg hqD, ih (M + 1) _ _ (by omega) hfuel']
            have heq : min (D + 1) (w + L + g - k + 1 - (M + 1)) =
                min (D + 1) (w + L + g - k + 1 - M) := by omega
            rw [heq]
        · rw [if_neg hqq]
          have hemp : Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - M)) = ∅ := by
            ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; dsimp only [q] at hqq; omega
          simp [hemp]
      · rw [if_neg hMb]
        have hemp : Finset.Ico qInfMin (min (D + 1) (w + L + g - k + 1 - M)) = ∅ := by
          ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        simp [hemp]

private lemma gradeUGFast_eq (D w t u L g : ℕ) (hL : w < L)
    (hfuel : cFastB w t u L t w ≤ rInf g 200) (k : ℕ) :
    let cMidFull := cFastB w t u L t w
    let sBound := Nat.sqrt cMidFull
    let cMidList := buildCMid w t u L (nmin (D + 1) t) 0
    let rInfList := buildRInf g cMidFull 200 1
    gradeUGFast D w t u L g sBound cMidList rInfList cMidFull k =
      (gradeU D w t u L g k, gradeG D w t u L g k) := by
  dsimp only
  unfold gradeUGFast
  simp only [nmin_eq, nmax_eq]
  set cMidFull := cFastB w t u L t w
  set sBound := Nat.sqrt cMidFull
  have hisMid : (Nat.ble w k && Nat.ble (k + 1) L) = true ↔ (w ≤ k ∧ k < L) := by
    simp [Bool.and_eq_true, Nat.ble_eq]
  have hcFull_eq : (match (Nat.ble w k && Nat.ble (k + 1) L) with | true => cMidFull | false => cFastB w t u L t k) =
      cFastB w t u L t k := by
    cases hm : (Nat.ble w k && Nat.ble (k + 1) L)
    · rfl
    · obtain ⟨hk1, hk2⟩ := hisMid.mp hm
      dsimp only [cMidFull]
      rw [cFastB_eq, cFastB_eq, cCount_mid_eq hk1 hk2]
  rw [hcFull_eq]
  set isMid := Nat.ble w k && Nat.ble (k + 1) L
  set base := w + L + g - k
  set qTail := min (D + 1) (max t base)
  set qInfMin := min qTail (max t ((w + L + 3 * g - k + 1) / 2))
  set qLo := min qInfMin ((w + L - k) / 3)
  set qSkipA := min qInfMin (max qLo (2 * sBound))
  set qSkipB := min qInfMin (max qSkipA (w + L - k - 3 * sBound))
  have hTail :
      ((D + 1 - qTail) * cFastB w t u L t k,
       cFastB w t u L t k * ((D + 1 - qTail) * qTail + (D + 1 - qTail) * (D + 1 - qTail - 1) / 2)) =
      (∑ j ∈ Finset.Ico qTail (D + 1), uCount w t u L g j k,
       ∑ j ∈ Finset.Ico qTail (D + 1), j * uCount w t u L g j k) := by
    have hu_tail : ∀ j ∈ Finset.Ico qTail (D + 1), uCount w t u L g j k = cFastB w t u L t k := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      unfold uCount
      rw [cFastB_eq, cCount_q_min w t u L j k, Nat.min_eq_right (by omega),
        rCount_eq_zero_of_ge (by omega), Nat.sub_zero]
    rw [Finset.sum_congr rfl hu_tail, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    ext
    · rfl
    · have h2 : ∑ j ∈ Finset.Ico qTail (D + 1), j * uCount w t u L g j k =
          cFastB w t u L t k * ∑ j ∈ Finset.Ico qTail (D + 1), j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [hu_tail j hj, mul_comm]
      rw [h2]; congr 1
      set len := D + 1 - qTail
      have hIco : ∑ j ∈ Finset.Ico qTail (D + 1), j = ∑ i ∈ Finset.range len, (qTail + i) := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hIco, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      congr 1
      have hs := Finset.sum_range_id_mul_two len
      rw [← hs, Nat.mul_div_cancel _ (by decide)]
  have hRInf :
      sumRInfBand base qInfMin D (cFastB w t u L t k) (buildRInf g cMidFull 200 1) 1
        ((D + 1 - qTail) * cFastB w t u L t k)
        (cFastB w t u L t k * ((D + 1 - qTail) * qTail + (D + 1 - qTail) * (D + 1 - qTail - 1) / 2)) =
      (∑ j ∈ Finset.Ico qInfMin (D + 1), uCount w t u L g j k,
       ∑ j ∈ Finset.Ico qInfMin (D + 1), j * uCount w t u L g j k) := by
    by_cases hqt : qInfMin = qTail
    · rw [hqt]
      have hsr' : sumRInfBand base qTail D (cFastB w t u L t k) (buildRInf g cMidFull 200 1) 1
          ((D + 1 - qTail) * cFastB w t u L t k)
          (cFastB w t u L t k * ((D + 1 - qTail) * qTail + (D + 1 - qTail) * (D + 1 - qTail - 1) / 2)) =
          ((D + 1 - qTail) * cFastB w t u L t k,
           cFastB w t u L t k * ((D + 1 - qTail) * qTail + (D + 1 - qTail) * (D + 1 - qTail - 1) / 2)) := by
        by_cases hbase : qTail = D + 1
        · have h1 : ∀ rs M az an, sumRInfBand base (D + 1) D (cFastB w t u L t k) rs M az an = (az, an) := by
            intro rs; induction rs with
            | nil => intros; rfl
            | cons r rs ihr =>
              intro M az an; unfold sumRInfBand; simp only [ble_match_eq, ble_match_eq']
              split_ifs with h1 h2 h3
              · omega
              · exact ihr _ _ _
              · rfl
              · rfl
          rw [hbase]; exact h1 _ _ _ _
        · have h1 : ∀ rs M az an, 1 ≤ M → sumRInfBand base qTail D (cFastB w t u L t k) rs M az an = (az, an) := by
            intro rs; induction rs with
            | nil => intros; rfl
            | cons r rs ihr =>
              intro M az an hM; unfold sumRInfBand; simp only [ble_match_eq, ble_match_eq']
              split_ifs with h1 h2 h3
              · omega
              · omega
              · rfl
              · rfl
          exact h1 _ 1 _ _ le_rfl
      rw [hsr', hTail]
    · have hqInf_lt : qInfMin < qTail := by omega
      have hsr := sumRInfBand_eq D w t u L g k hL qInfMin (by omega)
        (fun q hq => by omega) (by omega) 200 1
        ((D + 1 - qTail) * cFastB w t u L t k)
        (cFastB w t u L t k * ((D + 1 - qTail) * qTail + (D + 1 - qTail) * (D + 1 - qTail - 1) / 2))
        (by omega) (hfuel.trans (rInf_mono g (by omega)))
      dsimp only at hsr
      have hhi : min (D + 1) (w + L + g - k + 1 - 1) = qTail := by omega
      rw [hhi] at hsr
      have hT1 := (Prod.ext_iff.mp hTail).1
      have hT2 := (Prod.ext_iff.mp hTail).2
      dsimp only at hT1 hT2
      rw [hsr, hT1, hT2]
      apply Prod.ext
      · dsimp only
        rw [add_comm, Finset.sum_Ico_consecutive (fun j => uCount w t u L g j k) (by omega) (by omega)]
      · dsimp only
        rw [add_comm, Finset.sum_Ico_consecutive (fun j => j * uCount w t u L g j k) (by omega) (by omega)]
  rw [hRInf]
  rw [loopRangeQ_eq, loopRangeQ_eq]
  have hzero_lo : ∀ j ∈ Finset.Ico 0 qLo, uCount w t u L g j k = 0 := by
    intro j hj; rw [Finset.mem_Ico] at hj
    unfold uCount
    exact Nat.sub_eq_zero_of_le (cCount_le_rCount_of_three_q (by omega))
  have hzero_mid : ∀ j ∈ Finset.Ico qSkipA qSkipB, uCount w t u L g j k = 0 := by
    intro j hj; rw [Finset.mem_Ico] at hj
    unfold uCount
    have hcle : cCount w t u L j k ≤ cMidFull := by dsimp only [cMidFull]; rw [cFastB_eq]; exact cCount_le_mid hL
    have hsqrt : cMidFull < (sBound + 1) * (sBound + 1) := Nat.lt_succ_sqrt cMidFull
    have hrge := rCount_ge_sq w L g j k (by omega)
    have hmge : sBound ≤ min (j / 2) ((w + L - 1 - j - k) / 3) := by omega
    have hsqle : (sBound + 1) * (sBound + 1) ≤ rCount w L g j k :=
      (Nat.mul_le_mul (by omega) (by omega)).trans hrge
    exact Nat.sub_eq_zero_of_le (hcle.trans (hsqrt.le.trans hsqle))
  have hZ : (∑ j ∈ Finset.Ico qInfMin (D + 1), uCount w t u L g j k) +
      (∑ j ∈ Finset.Ico qLo (qLo + (qSkipA - qLo)), uCount w t u L g j k) +
      (∑ j ∈ Finset.Ico qSkipB (qSkipB + (qInfMin - qSkipB)), uCount w t u L g j k) =
      gradeU D w t u L g k := by
    rw [show qLo + (qSkipA - qLo) = qSkipA by omega,
        show qSkipB + (qInfMin - qSkipB) = qInfMin by omega]
    unfold gradeU
    rw [show Finset.range (D + 1) = Finset.Ico 0 (D + 1) by ext x; simp]
    have h1 := Finset.sum_Ico_consecutive (fun j => uCount w t u L g j k) (by omega : 0 ≤ qLo) (by omega : qLo ≤ qSkipA)
    have h2 := Finset.sum_Ico_consecutive (fun j => uCount w t u L g j k) (by omega : 0 ≤ qSkipA) (by omega : qSkipA ≤ qSkipB)
    have h3 := Finset.sum_Ico_consecutive (fun j => uCount w t u L g j k) (by omega : 0 ≤ qSkipB) (by omega : qSkipB ≤ qInfMin)
    have h4 := Finset.sum_Ico_consecutive (fun j => uCount w t u L g j k) (by omega : 0 ≤ qInfMin) (by omega : qInfMin ≤ D + 1)
    rw [Finset.sum_eq_zero hzero_lo, zero_add] at h1
    rw [Finset.sum_eq_zero hzero_mid, add_zero] at h2
    omega
  have hNum : (∑ j ∈ Finset.Ico qInfMin (D + 1), j * uCount w t u L g j k) +
      (∑ j ∈ Finset.Ico qLo (qLo + (qSkipA - qLo)), j * uCount w t u L g j k) +
      (∑ j ∈ Finset.Ico qSkipB (qSkipB + (qInfMin - qSkipB)), j * uCount w t u L g j k) =
      gradeNum D w t u L g k := by
    rw [show qLo + (qSkipA - qLo) = qSkipA by omega,
        show qSkipB + (qInfMin - qSkipB) = qInfMin by omega]
    unfold gradeNum
    rw [show Finset.range (D + 1) = Finset.Ico 0 (D + 1) by ext x; simp]
    have h1 := Finset.sum_Ico_consecutive (fun j => j * uCount w t u L g j k) (by omega : 0 ≤ qLo) (by omega : qLo ≤ qSkipA)
    have h2 := Finset.sum_Ico_consecutive (fun j => j * uCount w t u L g j k) (by omega : 0 ≤ qSkipA) (by omega : qSkipA ≤ qSkipB)
    have h3 := Finset.sum_Ico_consecutive (fun j => j * uCount w t u L g j k) (by omega : 0 ≤ qSkipB) (by omega : qSkipB ≤ qInfMin)
    have h4 := Finset.sum_Ico_consecutive (fun j => j * uCount w t u L g j k) (by omega : 0 ≤ qInfMin) (by omega : qInfMin ≤ D + 1)
    have hzl : ∑ j ∈ Finset.Ico 0 qLo, j * uCount w t u L g j k = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero_lo j hj, mul_zero]
    have hzm : ∑ j ∈ Finset.Ico qSkipA qSkipB, j * uCount w t u L g j k = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero_mid j hj, mul_zero]
    rw [hzl, zero_add] at h1
    rw [hzm, add_zero] at h2
    omega
  rw [hZ, hNum]
  dsimp only
  apply Prod.ext
  · rfl
  · unfold gradeG greedyFill
    apply congrArg (gradeNum D w t u L g k - ·)
    cases hz : gradeU D w t u L g k with
    | zero => exact (greedyFillGo_zero _ _ _).symm
    | succ z0 =>
      cases hm : isMid
      · simpa using greedyHeadB_eq w t u L k D (min (D + 1) t) 0 (z0 + 1) 0 (by omega)
      · obtain ⟨hk1, hk2⟩ := hisMid.mp hm
        have hce : cFastB w t u L t k = cMidFull := by
          dsimp only [cMidFull]; rw [cFastB_eq, cFastB_eq, cCount_mid_eq hk1 hk2]
        rw [hce]
        simpa using greedyFromList_eq w t u L k D hk1 hk2 (min (D + 1) t) 0 (z0 + 1) 0 (by omega)

theorem pluckerUGFast_eq (D w t u L g : ℕ) (hL : w < L)
    (hfuel : cFastB w t u L t w ≤ rInf g 200) :
    pluckerUGFast D w t u L g = (pluckerU D w t u L g, pluckerG D w t u L g) := by
  unfold pluckerUGFast pluckerU pluckerG
  have hloop : ∀ m accU accG,
      pluckerUGFast.loopK D w t u L g (cFastB w t u L t w) (Nat.sqrt (cFastB w t u L t w))
        (buildCMid w t u L (nmin (D + 1) t) 0) (buildRInf g (cFastB w t u L t w) 200 1) m accU accG =
      (accU + ∑ k ∈ Finset.range m, gradeU D w t u L g k,
       accG + ∑ k ∈ Finset.range m, gradeG D w t u L g k) := by
    intro m
    induction m with
    | zero => intros; simp [pluckerUGFast.loopK]
    | succ m ih =>
      intro accU accG
      unfold pluckerUGFast.loopK
      dsimp only
      rw [gradeUGFast_eq D w t u L g hL hfuel m, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ext <;> ring
  simpa using hloop (w + L) 0 0

/-- Pure-`Nat` single-pass `(triCount, triDegreeSum, triIndexSum)`. -/
def triStatsFast (D w t u : ℕ) : ℕ × ℕ × ℕ :=
  let rec loopI (e w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, accC, accI => (accC, accI)
    | i + 1, accC, accI =>
      let m := nmin (e - i) (w - 2 * i)
      loopI e w i (accC + (m + 1)) (accI + (m * (m + 1) / 2 + 2 * i * (m + 1)))
  let rec loopQ : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
    | 0, accC, accD, accI => (accC, accD, accI)
    | q + 1, accC, accD, accI =>
      let e := nmin q t
      let iMax := nmin e (nmin (w / 2) u)
      let (lc, li) := loopI e w (iMax + 1) 0 0
      loopQ q (accC + lc) (accD + q * lc) (accI + li)
  loopQ (D + 1) 0 0 0

theorem triStatsFast_eq (D w t u : ℕ) :
    triStatsFast D w t u = (triCount D w t u, triDegreeSum D w t u, triIndexSum D w t u) := by
  have hI : ∀ e w m accC accI,
      triStatsFast.loopI e w m accC accI =
      (accC + ∑ i ∈ Finset.range m, (min (e - i) (w - 2 * i) + 1),
       accI + ∑ i ∈ Finset.range m,
         (min (e - i) (w - 2 * i) * (min (e - i) (w - 2 * i) + 1) / 2 +
           2 * i * (min (e - i) (w - 2 * i) + 1))) := by
    intro e w m
    induction m with
    | zero => intros; simp [triStatsFast.loopI]
    | succ m ih =>
      intro accC accI
      unfold triStatsFast.loopI
      rw [nmin_eq, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ext <;> ring
  have hQ : ∀ m accC accD accI,
      triStatsFast.loopQ w t u m accC accD accI =
      (accC + ∑ q ∈ Finset.range m, triLayerCount q w t u,
       accD + ∑ q ∈ Finset.range m, q * triLayerCount q w t u,
       accI + ∑ q ∈ Finset.range m, triLayerIndex q w t u) := by
    intro m
    induction m with
    | zero => intros; simp [triStatsFast.loopQ]
    | succ m ih =>
      intro accC accD accI
      unfold triStatsFast.loopQ
      dsimp only
      rw [nmin_eq, nmin_eq, nmin_eq, hI, zero_add, zero_add]
      change triStatsFast.loopQ w t u m (accC + triLayerCount m w t u)
        (accD + m * triLayerCount m w t u) (accI + triLayerIndex m w t u) = _
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  unfold triStatsFast triCount triDegreeSum triIndexSum
  simpa using hQ (D + 1) 0 0 0

/-- Pure-`Nat` version of `triRankFast`. -/
def triRankFastB (S D w t u : ℕ) : ℕ :=
  let rec loopA (S q q0 w u : ℕ) : ℕ → ℕ → ℕ
    | 0, acc => acc
    | a + 1, acc =>
      let r := nmin a (nmin (w - a) u)
      let pos := S + w + r
      let neg := q + 2 * a
      let cut := match Nat.ble w (q0 + r) with | true => nmin (q0 + r - w + 1) (r + 1) | false => 0
      let x := match Nat.ble neg pos with | true => nmin cut ((pos - neg + 1) / 2) | false => 0
      let pos2 := pos + q0 + r
      let neg2 := neg + w
      let y := match Nat.ble neg2 pos2 with | true => nmin (r + 1) (nmax cut ((pos2 - neg2 + 2) / 3)) | false => cut
      let dy := y - cut
      let term1 := x * (pos + 1) - x * (neg + x)
      let term2 := dy * pos2 - dy * neg2 - 3 * dy * (y + cut - 1) / 2
      loopA S q q0 w u a (acc + term1 + term2)
  let rec loopQ : ℕ → ℕ → ℕ
    | 0, acc => acc
    | q + 1, acc =>
      let q0 := nmin q t
      loopQ q (loopA S q q0 w u (nmin q0 w + 1) acc)
  loopQ (D + 1) 0

theorem triRankFastB_eq (S D w t u : ℕ) :
    triRankFastB S D w t u = triRank S D w t u := by
  rw [triRank_eq_fast]
  have hA : ∀ q q0 m acc,
      triRankFastB.loopA S q q0 w u m acc =
      acc + ∑ a ∈ Finset.range m,
        let r := min a (min (w - a) u)
        let z : ℤ := (S : ℤ) - q + w - 2 * a + r
        let cut : ℤ := max 0 (min ((q0 : ℤ) + r - w + 1) (r + 1))
        let x : ℤ := min cut (max 0 ((z + 1) / 2))
        let y : ℤ := min (r + 1) (max cut ((z + q0 + r - w + 2) / 3))
        (x * (z - x + 1) + (y - cut) * (z + q0 + r - w) - 3 * (y - cut) * (y + cut - 1) / 2).toNat := by
    intro q q0 m
    induction m with
    | zero => intros; simp [triRankFastB.loopA]
    | succ m ih =>
      intro acc
      unfold triRankFastB.loopA
      dsimp only
      rw [ih, Finset.sum_range_succ]
      simp only [ble_match_eq, ble_match_eq', nmin_eq, nmax_eq]
      set r := min m (min (w - m) u)
      set pos := S + w + r
      set neg := q + 2 * m
      set cutN := if w ≤ q0 + r then min (q0 + r - w + 1) (r + 1) else 0
      set xN := if neg ≤ pos then min cutN ((pos - neg + 1) / 2) else 0
      set pos2 := pos + q0 + r
      set neg2 := neg + w
      set yN := if neg2 ≤ pos2 then min (r + 1) (max cutN ((pos2 - neg2 + 2) / 3)) else cutN
      suffices hterm :
          xN * (pos + 1) - xN * (neg + xN) +
            ((yN - cutN) * pos2 - (yN - cutN) * neg2 - 3 * (yN - cutN) * (yN + cutN - 1) / 2) =
          (let z : ℤ := (S : ℤ) - q + w - 2 * m + r
           let cut : ℤ := max 0 (min ((q0 : ℤ) + r - w + 1) (r + 1))
           let x : ℤ := min cut (max 0 ((z + 1) / 2))
           let y : ℤ := min ((r : ℤ) + 1) (max cut ((z + q0 + r - w + 2) / 3))
           (x * (z - x + 1) + (y - cut) * (z + q0 + r - w) - 3 * (y - cut) * (y + cut - 1) / 2).toNat) by
        change acc + (xN * (pos + 1) - xN * (neg + xN)) +
            ((yN - cutN) * pos2 - (yN - cutN) * neg2 - 3 * (yN - cutN) * (yN + cutN - 1) / 2) + _ = _
        rw [add_assoc acc, hterm]; ring
      dsimp only
      have hcutZ : (cutN : ℤ) = max 0 (min ((q0 : ℤ) + r - w + 1) (r + 1)) := by
        dsimp only [cutN]; split_ifs <;> omega
      have hxZ : (xN : ℤ) = min (cutN : ℤ) (max 0 ((((S : ℤ) - q + w - 2 * m + r) + 1) / 2)) := by
        dsimp only [xN, pos, neg]; split_ifs <;> omega
      have hyZ : (yN : ℤ) = min ((r : ℤ) + 1) (max (cutN : ℤ) (((((S : ℤ) - q + w - 2 * m + r) + q0 + r - w) + 2) / 3)) := by
        dsimp only [yN, pos2, neg2, pos, neg]; split_ifs <;> omega
      rw [← hcutZ, ← hxZ, ← hyZ]
      have hcut_le_y : cutN ≤ yN := by dsimp only [yN, cutN]; split_ifs <;> omega
      have h1 : xN * (neg + xN) ≤ xN * (pos + 1) := by
        by_cases hx0 : xN = 0
        · simp [hx0]
        · apply Nat.mul_le_mul_left
          have hnp : neg ≤ pos := by dsimp only [xN] at hx0; split_ifs at hx0 <;> omega
          have hxle : xN ≤ (pos - neg + 1) / 2 := by dsimp only [xN]; rw [if_pos hnp]; exact Nat.min_le_right _ _
          omega
      have h2_le : (yN - cutN) * neg2 + 3 * (yN - cutN) * (yN + cutN - 1) / 2 ≤ (yN - cutN) * pos2 := by
        by_cases hdy0 : yN = cutN
        · simp [hdy0]
        · have hle2 : neg2 ≤ pos2 := by dsimp only [yN] at hdy0; split_ifs at hdy0 <;> omega
          have hy_le : yN ≤ (pos2 - neg2 + 2) / 3 := by
            dsimp only [yN] at hdy0 ⊢
            rw [if_pos hle2] at hdy0 ⊢
            have h1' : cutN < max cutN ((pos2 - neg2 + 2) / 3) := by omega
            have h2' : max cutN ((pos2 - neg2 + 2) / 3) = (pos2 - neg2 + 2) / 3 := by omega
            rw [h2']; exact Nat.min_le_right _ _
          have h3y : 3 * (yN + cutN - 1) ≤ 2 * (pos2 - neg2) := by omega
          have hmul := Nat.mul_le_mul_left (yN - cutN) h3y
          have hdiv : 3 * (yN - cutN) * (yN + cutN - 1) / 2 ≤ (yN - cutN) * (pos2 - neg2) := by
            rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; linarith
          have hsub : (yN - cutN) * pos2 = (yN - cutN) * neg2 + (yN - cutN) * (pos2 - neg2) := by
            rw [← mul_add, Nat.add_sub_of_le hle2]
          omega
      have h2_even : 2 ∣ 3 * (yN - cutN) * (yN + cutN - 1) := by
        rcases Nat.even_or_odd (yN - cutN) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨3 * k * (yN + cutN - 1), by rw [hk]; ring⟩
        · by_cases hdy0 : yN = cutN
          · simp [hdy0]
          · have hev : Even (yN + cutN - 1) := by
              refine ⟨cutN + k, ?_⟩; omega
            rcases hev with ⟨k2, hk2⟩
            exact ⟨3 * (yN - cutN) * k2, by rw [hk2]; ring⟩
      have hZeq :
          (((xN * (pos + 1) - xN * (neg + xN) + ((yN - cutN) * pos2 - (yN - cutN) * neg2 - 3 * (yN - cutN) * (yN + cutN - 1) / 2) : ℕ) : ℤ)) =
          (xN : ℤ) * (((S : ℤ) - q + w - 2 * m + r) - xN + 1) +
            ((yN : ℤ) - cutN) * (((S : ℤ) - q + w - 2 * m + r) + q0 + r - w) -
            3 * ((yN : ℤ) - cutN) * ((yN : ℤ) + cutN - 1) / 2 := by
        have hdivZ : ((3 * (yN - cutN) * (yN + cutN - 1) / 2 : ℕ) : ℤ) =
            3 * ((yN : ℤ) - cutN) * ((yN : ℤ) + cutN - 1) / 2 := by
          rcases h2_even with ⟨c, hc⟩
          rw [hc, Nat.mul_div_right _ (by omega)]
          have hcZ : (3 * ((yN : ℤ) - cutN) * ((yN : ℤ) + cutN - 1)) = 2 * (c : ℤ) := by
            by_cases hdy0 : yN = cutN
            · have hc0 : c = 0 := by simp [hdy0] at hc; omega
              simp [hdy0, hc0]
            · have hc' : (((3 * (yN - cutN) * (yN + cutN - 1) : ℕ) : ℤ)) = ((2 * c : ℕ) : ℤ) :=
                congrArg Nat.cast hc
              push_cast [hcut_le_y, show 1 ≤ yN + cutN by omega] at hc'
              exact hc'
          rw [hcZ, Int.mul_ediv_cancel_left _ (by decide)]
        have hneg2 : (yN - cutN) * neg2 ≤ (yN - cutN) * pos2 := by
          by_cases hdy0 : yN = cutN
          · simp [hdy0]
          · exact Nat.mul_le_mul_left _ (by dsimp only [yN] at hdy0; split_ifs at hdy0 <;> omega)
        rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub (by omega), Nat.cast_sub hneg2, hdivZ]
        push_cast [hcut_le_y, pos, neg, pos2, neg2]
        ring
      rw [← hZeq, Int.toNat_natCast]
  have hQ : ∀ m acc, triRankFastB.loopQ S w t u m acc = acc + ∑ q ∈ Finset.range m, triLayerFast S q w t u := by
    intro m
    induction m with
    | zero => intros; simp [triRankFastB.loopQ]
    | succ m ih =>
      intro acc
      unfold triRankFastB.loopQ
      dsimp only
      rw [nmin_eq, nmin_eq, hA, ih]
      have hlayer : (∑ a ∈ Finset.range (min (min m t) w + 1),
          let r := min a (min (w - a) u)
          let z : ℤ := (S : ℤ) - m + w - 2 * a + r
          let cut : ℤ := max 0 (min (((min m t : ℕ) : ℤ) + r - w + 1) (r + 1))
          let x : ℤ := min cut (max 0 ((z + 1) / 2))
          let y : ℤ := min ((r : ℤ) + 1) (max cut ((z + ((min m t : ℕ) : ℤ) + r - w + 2) / 3))
          (x * (z - x + 1) + (y - cut) * (z + ((min m t : ℕ) : ℤ) + r - w) - 3 * (y - cut) * (y + cut - 1) / 2).toNat) =
          triLayerFast S m w t u := rfl
      rw [hlayer, Finset.sum_range_succ]; ring
  unfold triRankFastB triRankFast
  simpa using hQ (D + 1) 0

/-! ### 2. Window Certificate Table (`h ∈ [1101, 3578]`) -/

structure BankRow where
  S : ℕ
  D : ℕ
  w : ℕ
  t : ℕ
  u : ℕ
  g : ℕ
  A : ℕ

structure WindowCert where
  lo : ℕ
  hi : ℕ
  ones : Fin 10 → BankRow
  h0 : BankRow
  h1 : BankRow
  s0 : BankRow := h0
  s1 : BankRow := h1
  swap : Bool := false
  tierCount : ℕ := 0
  tierHeavy : ℕ := 0
  tight : Bool := false

def T7000 : ℕ := 179225
def b7000 : ℕ := 131071
def n7000 : ℕ := 262144
def p7000 : ℕ := 2130706433

/-- Pure-`Nat` single-row Plucker certificate checker (zero `Int` coercions in kernel). -/
def rowCheck (lo hi l : ℕ) (r : BankRow) : Bool :=
  let (tc, td, ti) := triStatsFast r.D r.w r.t r.u
  let tr := triRankFastB r.S r.D r.w r.t r.u
  let (U, G) := pluckerUGFast r.D r.w r.t r.u (r.D + r.w) r.g
  let cMidFull := cFastB r.w r.t r.u (r.D + r.w) r.t r.w
  let posSide (h : ℕ) : ℕ :=
    (r.A + 1) * (r.S * T7000 * tc + ti) + l * h * ((r.A + 1) * U)
  let negSide (h : ℕ) : ℕ :=
    (r.A + 1) * ((b7000 + h) * td + n7000 * tr) + l * h * G
  Nat.ble 1 r.D &&
  Nat.ble cMidFull (rInf r.g 200) &&
  Nat.ble (r.A + 1) p7000 &&
  Nat.ble 1 (r.S * T7000 + l * lo * (r.D + r.w)) &&
  Nat.ble (r.S * T7000 + l * hi * (r.D + r.w) + 1) p7000 &&
  Nat.ble (negSide lo + 1) (posSide lo) &&
  Nat.ble (negSide hi + 1) (posSide hi)

def windowCheck (W : WindowCert) : Bool :=
  decide (0 < W.lo) &&
  decide (W.lo ≤ W.hi) &&
  decide (W.hi < p7000) &&
  rowCheck W.lo W.hi 1 (W.ones 0) &&
  rowCheck W.lo W.hi 1 (W.ones 1) &&
  rowCheck W.lo W.hi 1 (W.ones 2) &&
  rowCheck W.lo W.hi 1 (W.ones 3) &&
  rowCheck W.lo W.hi 1 (W.ones 4) &&
  rowCheck W.lo W.hi 1 (W.ones 5) &&
  rowCheck W.lo W.hi 1 (W.ones 6) &&
  rowCheck W.lo W.hi 1 (W.ones 7) &&
  rowCheck W.lo W.hi 1 (W.ones 8) &&
  rowCheck W.lo W.hi 1 (W.ones 9) &&
  rowCheck W.lo W.hi 2 W.h0 &&
  rowCheck W.lo W.hi 2 W.h1

def win0 : WindowCert :=
  { lo := 1101, hi := 1200
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 29085⟩,
    ⟨117, 159, 50, 50, 24, 1, 101439⟩,
    ⟨122, 166, 53, 53, 24, 2, 29085⟩,
    ⟨126, 171, 55, 55, 26, 3, 21880⟩,
    ⟨131, 178, 57, 57, 26, 4, 13714⟩,
    ⟨140, 190, 61, 61, 29, 5, 1712⟩,
    ⟨140, 191, 60, 60, 28, 6, 47606⟩,
    ⟨147, 200, 64, 64, 27, 7, 7082⟩,
    ⟨148, 201, 67, 66, 31, 8, 18616⟩,
    ⟨125, 170, 55, 55, 25, 1, 795⟩
    ]
    h0 := ⟨70, 95, 30, 30, 14, 1, 89⟩
    h1 := ⟨139, 189, 60, 60, 28, 20, 167⟩ }

def win1 : WindowCert :=
  { lo := 1201, hi := 1275
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 30992⟩,
    ⟨116, 158, 51, 51, 24, 1, 102362⟩,
    ⟨135, 184, 56, 56, 22, 2, 30992⟩,
    ⟨128, 174, 55, 55, 25, 3, 23634⟩,
    ⟨142, 193, 61, 61, 29, 4, 1064⟩,
    ⟨147, 200, 64, 64, 29, 5, 1027⟩,
    ⟨151, 205, 66, 66, 30, 6, 1120⟩,
    ⟨158, 216, 65, 65, 32, 7, 3594⟩,
    ⟨155, 210, 71, 71, 32, 8, 3524⟩,
    ⟨133, 180, 61, 60, 26, 1, 738⟩
    ]
    h0 := ⟨68, 92, 29, 29, 14, 1, 87⟩
    h1 := ⟨141, 191, 62, 62, 29, 20, 167⟩ }

def win2 : WindowCert :=
  { lo := 1276, hi := 1400
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 34195⟩,
    ⟨117, 159, 51, 51, 24, 1, 25455⟩,
    ⟨123, 167, 54, 54, 25, 2, 18805⟩,
    ⟨129, 175, 56, 56, 26, 3, 23271⟩,
    ⟨144, 196, 63, 63, 29, 4, 1082⟩,
    ⟨149, 203, 64, 64, 30, 5, 1335⟩,
    ⟨154, 209, 67, 67, 32, 6, 1288⟩,
    ⟨165, 226, 67, 67, 33, 7, 7150⟩,
    ⟨160, 217, 73, 73, 31, 8, 5784⟩,
    ⟨128, 174, 56, 56, 26, 1, 786⟩
    ]
    h0 := ⟨63, 86, 27, 27, 12, 1, 92⟩
    h1 := ⟨144, 195, 64, 64, 30, 22, 182⟩ }

def win3 : WindowCert :=
  { lo := 1401, hi := 1480
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 36261⟩,
    ⟨118, 160, 51, 51, 24, 1, 26840⟩,
    ⟨125, 170, 54, 54, 24, 2, 14241⟩,
    ⟨130, 177, 56, 56, 26, 3, 66131⟩,
    ⟨147, 200, 63, 63, 30, 4, 1172⟩,
    ⟨151, 205, 66, 66, 30, 5, 1278⟩,
    ⟨163, 223, 66, 66, 29, 6, 10354⟩,
    ⟨158, 214, 72, 72, 30, 7, 11106⟩,
    ⟨163, 220, 74, 74, 32, 8, 5102⟩,
    ⟨130, 177, 56, 56, 27, 1, 797⟩
    ]
    h0 := ⟨64, 87, 27, 27, 13, 1, 83⟩
    h1 := ⟨133, 181, 59, 59, 27, 16, 152⟩ }

def win4 : WindowCert :=
  { lo := 1481, hi := 1560
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 38341⟩,
    ⟨119, 162, 51, 50, 24, 1, 76493⟩,
    ⟨130, 176, 56, 56, 23, 2, 38246⟩,
    ⟨131, 178, 57, 57, 26, 3, 22788⟩,
    ⟨147, 200, 64, 64, 29, 4, 1279⟩,
    ⟨153, 208, 66, 66, 31, 5, 1412⟩,
    ⟨158, 215, 69, 69, 31, 6, 1532⟩,
    ⟨160, 216, 72, 72, 32, 7, 3356⟩,
    ⟨166, 224, 75, 75, 32, 8, 5817⟩,
    ⟨136, 184, 59, 59, 25, 1, 746⟩
    ]
    h0 := ⟨61, 83, 26, 26, 12, 1, 83⟩
    h1 := ⟨136, 184, 60, 60, 28, 16, 152⟩ }

def win5 : WindowCert :=
  { lo := 1561, hi := 1660
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 40958⟩,
    ⟨119, 162, 51, 51, 24, 1, 35925⟩,
    ⟨127, 173, 55, 54, 24, 2, 53607⟩,
    ⟨142, 193, 62, 62, 29, 3, 1250⟩,
    ⟨149, 203, 64, 64, 30, 4, 1472⟩,
    ⟨155, 211, 67, 67, 32, 5, 1523⟩,
    ⟨160, 217, 70, 70, 33, 6, 1690⟩,
    ⟨167, 227, 72, 72, 34, 7, 1798⟩,
    ⟨170, 231, 75, 75, 34, 8, 2171⟩,
    ⟨136, 185, 59, 59, 25, 1, 781⟩
    ]
    h0 := ⟨58, 79, 24, 24, 11, 1, 87⟩
    h1 := ⟨133, 181, 58, 58, 27, 18, 170⟩ }

def win6 : WindowCert :=
  { lo := 1661, hi := 1780
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 44126⟩,
    ⟨119, 162, 52, 51, 24, 1, 96587⟩,
    ⟨130, 176, 56, 56, 24, 2, 44126⟩,
    ⟨144, 195, 63, 63, 29, 3, 1394⟩,
    ⟨150, 204, 65, 65, 30, 4, 1656⟩,
    ⟨158, 215, 68, 68, 32, 5, 1701⟩,
    ⟨164, 223, 71, 71, 33, 6, 1828⟩,
    ⟨171, 233, 73, 73, 34, 7, 2214⟩,
    ⟨172, 233, 77, 77, 36, 8, 3139⟩,
    ⟨136, 185, 59, 59, 26, 1, 785⟩
    ]
    h0 := ⟨55, 75, 23, 23, 11, 1, 87⟩
    h1 := ⟨136, 185, 59, 59, 27, 18, 170⟩ }

def win7 : WindowCert :=
  { lo := 1781, hi := 1940
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 48398⟩,
    ⟨121, 164, 52, 51, 24, 1, 175521⟩,
    ⟨128, 174, 56, 56, 25, 2, 64324⟩,
    ⟨145, 197, 63, 63, 29, 3, 1698⟩,
    ⟨153, 208, 67, 67, 31, 4, 1715⟩,
    ⟨160, 217, 70, 70, 33, 5, 1969⟩,
    ⟨167, 227, 73, 73, 33, 6, 2218⟩,
    ⟨174, 237, 75, 75, 35, 7, 2594⟩,
    ⟨174, 235, 79, 79, 35, 8, 96000⟩,
    ⟨150, 204, 65, 65, 31, 1, 558⟩
    ]
    h0 := ⟨53, 72, 22, 22, 10, 1, 85⟩
    h1 := ⟨139, 189, 61, 61, 29, 18, 170⟩ }

def win8 : WindowCert :=
  { lo := 1941, hi := 2110
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 52995⟩,
    ⟨121, 165, 52, 52, 24, 1, 45242⟩,
    ⟨130, 177, 56, 56, 26, 2, 29319⟩,
    ⟨147, 200, 63, 63, 29, 3, 2225⟩,
    ⟨156, 212, 68, 68, 32, 4, 1957⟩,
    ⟨164, 223, 71, 71, 33, 5, 2296⟩,
    ⟨172, 234, 74, 74, 35, 6, 2636⟩,
    ⟨169, 230, 74, 74, 34, 7, 47889⟩,
    ⟨177, 240, 78, 77, 35, 8, 222733⟩,
    ⟨154, 209, 67, 67, 32, 1, 574⟩
    ]
    h0 := ⟨50, 68, 21, 21, 9, 1, 84⟩
    h1 := ⟨140, 190, 61, 61, 28, 20, 188⟩ }

def win9 : WindowCert :=
  { lo := 2111, hi := 2280
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 57656⟩,
    ⟨121, 164, 53, 53, 25, 1, 91021⟩,
    ⟨131, 178, 57, 57, 26, 2, 48393⟩,
    ⟨148, 201, 64, 63, 30, 3, 2709⟩,
    ⟨159, 216, 69, 69, 32, 4, 2284⟩,
    ⟨167, 227, 73, 73, 34, 5, 2546⟩,
    ⟨175, 238, 76, 76, 36, 6, 3054⟩,
    ⟨175, 238, 76, 76, 34, 7, 95389⟩,
    ⟨184, 250, 79, 78, 38, 8, 285156⟩,
    ⟨157, 213, 69, 69, 32, 1, 597⟩
    ]
    h0 := ⟨48, 65, 20, 20, 9, 1, 80⟩
    h1 := ⟨144, 195, 63, 63, 30, 20, 188⟩ }

def win10 : WindowCert :=
  { lo := 2281, hi := 2365
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 60010⟩,
    ⟨122, 166, 53, 52, 25, 1, 41625⟩,
    ⟨132, 180, 57, 57, 26, 2, 103887⟩,
    ⟨148, 201, 64, 63, 30, 3, 3318⟩,
    ⟨161, 219, 70, 70, 32, 4, 2297⟩,
    ⟨169, 230, 73, 73, 35, 5, 2913⟩,
    ⟨177, 241, 77, 77, 36, 6, 3264⟩,
    ⟨176, 239, 78, 78, 37, 7, 73721⟩,
    ⟨187, 255, 80, 80, 38, 8, 196925⟩,
    ⟨159, 216, 69, 69, 33, 1, 618⟩
    ]
    h0 := ⟨45, 61, 19, 19, 9, 1, 79⟩
    h1 := ⟨122, 166, 54, 54, 25, 16, 169⟩ }

def win11 : WindowCert :=
  { lo := 2366, hi := 2450
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 62380⟩,
    ⟨122, 166, 53, 53, 24, 1, 88052⟩,
    ⟨133, 181, 58, 57, 26, 2, 81334⟩,
    ⟨148, 201, 64, 63, 30, 3, 4196⟩,
    ⟨161, 219, 70, 70, 32, 4, 2764⟩,
    ⟨171, 233, 74, 74, 35, 5, 2989⟩,
    ⟨179, 243, 78, 78, 37, 6, 3532⟩,
    ⟨179, 243, 78, 78, 37, 7, 293699⟩,
    ⟨188, 256, 82, 81, 38, 8, 148227⟩,
    ⟨152, 207, 65, 65, 29, 1, 790⟩
    ]
    h0 := ⟨44, 60, 18, 18, 8, 1, 80⟩
    h1 := ⟨125, 169, 55, 55, 26, 16, 168⟩ }

def win12 : WindowCert :=
  { lo := 2451, hi := 2550
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 65189⟩,
    ⟨123, 167, 53, 53, 24, 1, 171261⟩,
    ⟨138, 188, 59, 56, 28, 2, 65189⟩,
    ⟨148, 201, 64, 64, 30, 3, 5241⟩,
    ⟨161, 219, 70, 70, 33, 4, 3423⟩,
    ⟨172, 234, 75, 74, 35, 5, 3477⟩,
    ⟨182, 247, 79, 79, 37, 6, 3823⟩,
    ⟨182, 247, 80, 79, 38, 7, 131225⟩,
    ⟨191, 259, 84, 84, 39, 8, 161890⟩,
    ⟨160, 218, 68, 67, 29, 1, 795⟩
    ]
    h0 := ⟨44, 60, 18, 18, 8, 1, 76⟩
    h1 := ⟨125, 170, 55, 55, 25, 16, 168⟩ }

def win13 : WindowCert :=
  { lo := 2551, hi := 2700
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 69447⟩,
    ⟨124, 169, 53, 53, 25, 1, 69313⟩,
    ⟨137, 186, 59, 57, 28, 2, 50636⟩,
    ⟨149, 202, 65, 64, 31, 3, 7512⟩,
    ⟨164, 223, 71, 70, 33, 4, 4032⟩,
    ⟨176, 239, 76, 76, 36, 5, 3818⟩,
    ⟨186, 253, 80, 80, 38, 6, 4605⟩,
    ⟨194, 263, 85, 84, 39, 7, 5855⟩,
    ⟨197, 267, 86, 85, 41, 8, 198838⟩,
    ⟨162, 219, 73, 69, 33, 1, 789⟩
    ]
    h0 := ⟨42, 57, 17, 17, 8, 1, 78⟩
    h1 := ⟨125, 170, 55, 55, 25, 16, 169⟩ }

def win14 : WindowCert :=
  { lo := 2701, hi := 2830
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 73179⟩,
    ⟨124, 169, 54, 53, 25, 1, 67835⟩,
    ⟨136, 185, 59, 59, 28, 2, 35068⟩,
    ⟨152, 207, 65, 64, 31, 3, 8582⟩,
    ⟨165, 224, 72, 71, 34, 4, 4731⟩,
    ⟨177, 241, 77, 76, 36, 5, 4764⟩,
    ⟨188, 255, 82, 82, 38, 6, 5113⟩,
    ⟨191, 260, 83, 82, 39, 7, 138549⟩,
    ⟨202, 275, 87, 87, 41, 8, 295157⟩,
    ⟨163, 221, 73, 70, 33, 1, 775⟩
    ]
    h0 := ⟨42, 57, 17, 17, 8, 1, 72⟩
    h1 := ⟨126, 171, 55, 55, 26, 16, 169⟩ }

def win15 : WindowCert :=
  { lo := 2831, hi := 2960
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 76951⟩,
    ⟨125, 170, 54, 53, 25, 1, 83774⟩,
    ⟨138, 188, 60, 59, 27, 2, 41887⟩,
    ⟨152, 207, 66, 66, 31, 3, 8302⟩,
    ⟨169, 230, 73, 72, 34, 4, 4546⟩,
    ⟨181, 246, 79, 79, 36, 5, 4381⟩,
    ⟨192, 261, 83, 83, 40, 6, 5502⟩,
    ⟨194, 263, 86, 86, 40, 7, 194945⟩,
    ⟨205, 279, 90, 89, 42, 8, 147738⟩,
    ⟨163, 221, 72, 70, 33, 1, 797⟩
    ]
    h0 := ⟨39, 53, 16, 16, 7, 1, 75⟩
    h1 := ⟨109, 148, 48, 48, 22, 12, 142⟩ }

def win16 : WindowCert :=
  { lo := 2961, hi := 3080
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 80469⟩,
    ⟨125, 170, 54, 54, 25, 1, 90122⟩,
    ⟨140, 190, 60, 59, 29, 2, 45061⟩,
    ⟨153, 208, 66, 66, 31, 3, 13830⟩,
    ⟨170, 231, 74, 73, 35, 4, 5040⟩,
    ⟨183, 249, 80, 80, 37, 5, 4771⟩,
    ⟨195, 265, 85, 85, 39, 6, 5586⟩,
    ⟨199, 271, 87, 86, 39, 7, 116559⟩,
    ⟨211, 287, 91, 90, 43, 8, 260703⟩,
    ⟨167, 226, 76, 75, 36, 1, 797⟩
    ]
    h0 := ⟨39, 53, 16, 16, 7, 1, 70⟩
    h1 := ⟨109, 148, 48, 48, 22, 12, 142⟩ }

def win17 : WindowCert :=
  { lo := 3081, hi := 3200
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 84022⟩,
    ⟨126, 172, 54, 54, 26, 1, 281868⟩,
    ⟨141, 192, 61, 59, 28, 2, 84022⟩,
    ⟨155, 211, 67, 67, 31, 3, 11728⟩,
    ⟨172, 234, 75, 74, 35, 4, 5324⟩,
    ⟨185, 251, 81, 81, 39, 5, 5485⟩,
    ⟨199, 270, 87, 87, 40, 6, 5473⟩,
    ⟨205, 279, 89, 87, 39, 7, 168680⟩,
    ⟨214, 291, 93, 93, 43, 8, 260268⟩,
    ⟨168, 228, 75, 75, 36, 1, 797⟩
    ]
    h0 := ⟨38, 52, 15, 15, 7, 1, 71⟩
    h1 := ⟨109, 148, 48, 48, 22, 12, 142⟩ }

def win18 : WindowCert :=
  { lo := 3201, hi := 3300
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 87010⟩,
    ⟨126, 171, 55, 54, 26, 1, 184593⟩,
    ⟨144, 196, 62, 59, 29, 2, 87010⟩,
    ⟨156, 212, 67, 67, 32, 3, 19407⟩,
    ⟨172, 234, 75, 74, 35, 4, 7293⟩,
    ⟨187, 254, 82, 82, 38, 5, 5814⟩,
    ⟨202, 274, 88, 88, 42, 6, 5662⟩,
    ⟨214, 291, 93, 93, 44, 7, 6711⟩,
    ⟨218, 296, 95, 94, 44, 8, 124712⟩,
    ⟨173, 235, 76, 76, 37, 1, 795⟩
    ]
    h0 := ⟨36, 49, 15, 15, 6, 1, 72⟩
    h1 := ⟨108, 147, 48, 48, 22, 12, 142⟩ }

def win19 : WindowCert :=
  { lo := 3301, hi := 3375
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 89267⟩,
    ⟨126, 171, 55, 55, 26, 1, 73550⟩,
    ⟨143, 194, 62, 62, 29, 2, 36775⟩,
    ⟨158, 215, 69, 68, 32, 3, 9232⟩,
    ⟨169, 230, 73, 73, 34, 4, 64122⟩,
    ⟨187, 254, 81, 80, 37, 5, 10215⟩,
    ⟨200, 272, 87, 87, 41, 6, 9276⟩,
    ⟨210, 286, 90, 90, 41, 7, 133736⟩,
    ⟨221, 300, 96, 95, 44, 8, 274378⟩,
    ⟨189, 257, 82, 82, 40, 1, 744⟩
    ]
    h0 := ⟨36, 49, 14, 14, 6, 1, 71⟩
    h1 := ⟨108, 147, 48, 48, 23, 12, 142⟩ }

def win20 : WindowCert :=
  { lo := 3376, hi := 3450
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 91539⟩,
    ⟨127, 173, 55, 55, 25, 1, 45077⟩,
    ⟨143, 194, 62, 62, 29, 2, 22538⟩,
    ⟨166, 226, 72, 72, 34, 3, 3558⟩,
    ⟨170, 231, 74, 74, 34, 4, 55075⟩,
    ⟨183, 249, 80, 80, 37, 5, 73856⟩,
    ⟨200, 272, 87, 87, 41, 6, 14202⟩,
    ⟨211, 287, 91, 91, 43, 7, 99059⟩,
    ⟨224, 305, 97, 96, 44, 8, 267408⟩,
    ⟨193, 263, 84, 84, 41, 1, 749⟩
    ]
    h0 := ⟨36, 49, 14, 14, 6, 1, 69⟩
    h1 := ⟨108, 147, 48, 48, 23, 12, 142⟩ }

def win21 : WindowCert :=
  { lo := 3451, hi := 3510
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 93367⟩,
    ⟨127, 173, 55, 55, 25, 1, 104450⟩,
    ⟨142, 193, 62, 62, 29, 2, 52225⟩,
    ⟨158, 215, 69, 69, 32, 3, 15520⟩,
    ⟨174, 236, 76, 76, 35, 4, 11694⟩,
    ⟨185, 252, 80, 80, 37, 5, 166624⟩,
    ⟨202, 274, 88, 88, 41, 6, 14524⟩,
    ⟨211, 287, 93, 93, 42, 7, 208866⟩,
    ⟨227, 309, 98, 97, 44, 8, 257972⟩,
    ⟨195, 265, 86, 86, 41, 1, 741⟩
    ]
    h0 := ⟨35, 48, 14, 14, 6, 1, 68⟩
    h1 := ⟨108, 147, 48, 48, 23, 12, 142⟩ }

def win22 : WindowCert :=
  { lo := 3511, hi := 3549
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 94560⟩,
    ⟨128, 174, 55, 55, 25, 1, 53598⟩,
    ⟨143, 194, 62, 62, 29, 2, 37732⟩,
    ⟨166, 226, 72, 72, 34, 3, 4180⟩,
    ⟨174, 237, 74, 74, 35, 4, 124772⟩,
    ⟨186, 253, 81, 81, 37, 5, 53504⟩,
    ⟨200, 272, 87, 87, 41, 6, 42602⟩,
    ⟨214, 291, 93, 93, 44, 7, 41175⟩,
    ⟨229, 312, 99, 98, 44, 8, 113511⟩,
    ⟨195, 265, 86, 86, 41, 1, 751⟩
    ]
    h0 := ⟨34, 46, 14, 14, 6, 1, 68⟩
    h1 := ⟨110, 149, 48, 48, 21, 12, 142⟩ }

def win23 : WindowCert :=
  { lo := 3550, hi := 3569
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 95174⟩,
    ⟨128, 174, 55, 55, 25, 1, 68528⟩,
    ⟨143, 194, 62, 62, 29, 2, 49714⟩,
    ⟨166, 226, 72, 72, 34, 3, 4327⟩,
    ⟨173, 235, 75, 74, 34, 4, 77377⟩,
    ⟨187, 254, 81, 80, 37, 5, 125370⟩,
    ⟨200, 272, 87, 87, 41, 6, 69898⟩,
    ⟨214, 291, 93, 93, 44, 7, 66560⟩,
    ⟨228, 310, 100, 100, 44, 8, 174999⟩,
    ⟨195, 265, 86, 86, 41, 1, 757⟩
    ]
    h0 := ⟨33, 45, 13, 13, 6, 1, 71⟩
    h1 := ⟨108, 147, 48, 48, 23, 12, 142⟩ }

def win24 : WindowCert :=
  { lo := 3570, hi := 3578
    ones := ![
    ⟨111, 151, 48, 48, 22, 0, 95450⟩,
    ⟨127, 173, 55, 55, 26, 1, 112136⟩,
    ⟨143, 194, 62, 62, 29, 2, 57924⟩,
    ⟨166, 226, 72, 72, 34, 3, 4397⟩,
    ⟨173, 235, 75, 74, 34, 4, 108849⟩,
    ⟨187, 254, 81, 80, 37, 5, 247408⟩,
    ⟨200, 272, 87, 87, 41, 6, 97894⟩,
    ⟨214, 291, 93, 93, 44, 7, 91830⟩,
    ⟨229, 311, 100, 100, 44, 8, 148064⟩,
    ⟨195, 265, 86, 86, 41, 1, 759⟩
    ]
    h0 := ⟨33, 45, 13, 13, 6, 1, 71⟩
    h1 := ⟨108, 146, 48, 48, 23, 12, 142⟩ }

def win : Fin 25 → WindowCert := ![win0, win1, win2, win3, win4, win5, win6, win7, win8, win9, win10, win11, win12, win13, win14, win15, win16, win17, win18, win19, win20, win21, win22, win23, win24]

theorem win_asym_split (i : Fin 25) : 3451 ≤ (win i).hi → 3451 ≤ (win i).lo := by
  fin_cases i <;> decide



/-! ### 2b. Chunked Kernel Evaluators (Low-Memory Proof Composition) -/

def pluckerChunk (D w t u L g sBound : ℕ) (cMidList rInfList : List ℕ) (cMidFull : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, accU, accG => (accU, accG)
  | rem + 1, lo, accU, accG =>
    let (z, gr) := gradeUGFast D w t u L g sBound cMidList rInfList cMidFull (lo + rem)
    pluckerChunk D w t u L g sBound cMidList rInfList cMidFull rem lo (accU + z) (accG + gr)

theorem pluckerChunk_add (D w t u L g sBound : ℕ) (cMidList rInfList : List ℕ) (cMidFull : ℕ)
    (a b lo accU accG : ℕ) :
    pluckerChunk D w t u L g sBound cMidList rInfList cMidFull (a + b) lo accU accG =
      let p := pluckerChunk D w t u L g sBound cMidList rInfList cMidFull a (lo + b) accU accG
      pluckerChunk D w t u L g sBound cMidList rInfList cMidFull b lo p.1 p.2 := by
  induction a generalizing accU accG with
  | zero => simp [pluckerChunk]
  | succ a ih =>
    rw [Nat.succ_add]
    conv_lhs => unfold pluckerChunk
    dsimp only
    rw [show lo + (a + b) = lo + b + a by omega]
    rw [ih]
    rfl

theorem pluckerChunk_eq_loopK (D w t u L g sBound : ℕ) (cMidList rInfList : List ℕ) (cMidFull : ℕ)
    (m accU accG : ℕ) :
    pluckerChunk D w t u L g sBound cMidList rInfList cMidFull m 0 accU accG =
      pluckerUGFast.loopK D w t u L g cMidFull sBound cMidList rInfList m accU accG := by
  induction m generalizing accU accG with
  | zero => rfl
  | succ m ih =>
    unfold pluckerChunk pluckerUGFast.loopK
    dsimp only
    rw [Nat.zero_add]
    exact ih _ _

theorem pluckerUGFast_of_chunk {D w t u L g cMF sB : ℕ} {cML rIL : List ℕ} {res : ℕ × ℕ}
    (hMF : cFastB w t u L t w = cMF)
    (hsB : Nat.sqrt cMF = sB)
    (hML : buildCMid w t u L (nmin (D + 1) t) 0 = cML)
    (hRL : buildRInf g cMF 200 1 = rIL)
    (hCh : pluckerChunk D w t u L g sB cML rIL cMF (w + L) 0 0 0 = res) :
    pluckerUGFast D w t u L g = res := by
  unfold pluckerUGFast
  dsimp only
  rw [hMF, hsB, hML, hRL, ← pluckerChunk_eq_loopK]
  exact hCh

def triRankChunk (S w t u : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, lo, acc =>
    let q := lo + rem
    let q0 := nmin q t
    triRankChunk S w t u rem lo (triRankFastB.loopA S q q0 w u (nmin q0 w + 1) acc)

theorem triRankChunk_add (S w t u a b lo acc : ℕ) :
    triRankChunk S w t u (a + b) lo acc =
      triRankChunk S w t u b lo (triRankChunk S w t u a (lo + b) acc) := by
  induction a generalizing acc with
  | zero => simp [triRankChunk]
  | succ a ih =>
    rw [Nat.succ_add]
    conv_lhs => unfold triRankChunk
    dsimp only
    rw [show lo + (a + b) = lo + b + a by omega]
    rw [ih]
    rfl

theorem triRankChunk_eq_loopQ (S w t u m acc : ℕ) :
    triRankChunk S w t u m 0 acc = triRankFastB.loopQ S w t u m acc := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih =>
    unfold triRankChunk triRankFastB.loopQ
    dsimp only
    rw [Nat.zero_add]
    exact ih _

theorem triRankFastB_of_chunk {S D w t u res : ℕ}
    (hCh : triRankChunk S w t u (D + 1) 0 0 = res) :
    triRankFastB S D w t u = res := by
  unfold triRankFastB
  rw [← triRankChunk_eq_loopQ]
  exact hCh

def rowCheckFromVals (lo hi l : ℕ) (r : BankRow) (tc td ti tr U G : ℕ) : Bool :=
  let cMidFull := cFastB r.w r.t r.u (r.D + r.w) r.t r.w
  let posSide (h : ℕ) : ℕ :=
    (r.A + 1) * (r.S * T7000 * tc + ti) + l * h * ((r.A + 1) * U)
  let negSide (h : ℕ) : ℕ :=
    (r.A + 1) * ((b7000 + h) * td + n7000 * tr) + l * h * G
  Nat.ble 1 r.D &&
  Nat.ble cMidFull (rInf r.g 200) &&
  Nat.ble (r.A + 1) p7000 &&
  Nat.ble 1 (r.S * T7000 + l * lo * (r.D + r.w)) &&
  Nat.ble (r.S * T7000 + l * hi * (r.D + r.w) + 1) p7000 &&
  Nat.ble (negSide lo + 1) (posSide lo) &&
  Nat.ble (negSide hi + 1) (posSide hi)

theorem rowCheck_of_vals {lo hi l : ℕ} {r : BankRow} {tc td ti tr U G : ℕ}
    (h1 : triStatsFast r.D r.w r.t r.u = (tc, td, ti))
    (h2 : triRankFastB r.S r.D r.w r.t r.u = tr)
    (h3 : pluckerUGFast r.D r.w r.t r.u (r.D + r.w) r.g = (U, G))
    (h4 : rowCheckFromVals lo hi l r tc td ti tr U G = true) :
    rowCheck lo hi l r = true := by
  unfold rowCheck
  rw [h1, h2, h3]
  exact h4

theorem windowCheck_of_rows {W : WindowCert}
    (h0 : 0 < W.lo) (h1 : W.lo ≤ W.hi) (h2 : W.hi < p7000)
    (r0 : rowCheck W.lo W.hi 1 (W.ones 0) = true)
    (r1 : rowCheck W.lo W.hi 1 (W.ones 1) = true)
    (r2 : rowCheck W.lo W.hi 1 (W.ones 2) = true)
    (r3 : rowCheck W.lo W.hi 1 (W.ones 3) = true)
    (r4 : rowCheck W.lo W.hi 1 (W.ones 4) = true)
    (r5 : rowCheck W.lo W.hi 1 (W.ones 5) = true)
    (r6 : rowCheck W.lo W.hi 1 (W.ones 6) = true)
    (r7 : rowCheck W.lo W.hi 1 (W.ones 7) = true)
    (r8 : rowCheck W.lo W.hi 1 (W.ones 8) = true)
    (r9 : rowCheck W.lo W.hi 1 (W.ones 9) = true)
    (rh0 : rowCheck W.lo W.hi 2 W.h0 = true)
    (rh1 : rowCheck W.lo W.hi 2 W.h1 = true) :
    windowCheck W = true := by
  unfold windowCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, r0⟩, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, rh0⟩, rh1⟩

end Koala7000.MiddleBanks
