import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option Elab.async true
-- merged module: Jet4_Subcase2bSound24k_V2
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bSound24k_V2

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open K1_13 (Shape InBox)
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank24000 (cap24000 cap24000_antitone jetExponents24000
  maxOrder24000 layerNeed24000 symCount24000)

/-! ## Section 1: O(1) 8-Block `tailCapSumBlk` & Fast `canFitN24k` -/

def tailCapSumBlk (MA_u W_lo B J T n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let W_h := B + 5 * J + 9 * T
    let j_flat := min n (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
    let acc0 := j_flat * MA_u
    let span := n - j_flat
    if span == 0 then acc0
    else
      let b1 := j_flat + span / 8
      let b2 := j_flat + (2 * span) / 8
      let b3 := j_flat + (3 * span) / 8
      let b4 := j_flat + (4 * span) / 8
      let b5 := j_flat + (5 * span) / 8
      let b6 := j_flat + (6 * span) / 8
      let b7 := j_flat + (7 * span) / 8
      acc0
        + (b1 - j_flat) * tailCapU MA_u B J T (j_flat + 1)
        + (b2 - b1) * tailCapU MA_u B J T (b1 + 1)
        + (b3 - b2) * tailCapU MA_u B J T (b2 + 1)
        + (b4 - b3) * tailCapU MA_u B J T (b3 + 1)
        + (b5 - b4) * tailCapU MA_u B J T (b4 + 1)
        + (b6 - b5) * tailCapU MA_u B J T (b5 + 1)
        + (b7 - b6) * tailCapU MA_u B J T (b6 + 1)
        + (n - b7) * tailCapU MA_u B J T (b7 + 1)

private theorem tailCapSumLoop_eq_sum (MA_u B J T : ℕ) :
    ∀ (m s acc : ℕ), tailCapSumLoop MA_u B J T m s acc =
      acc + ∑ i ∈ Finset.range m, tailCapU MA_u B J T (s + i)
  | 0, _, acc => by simp [tailCapSumLoop]
  | m + 1, s, acc => by
    rw [tailCapSumLoop, tailCapSumLoop_eq_sum MA_u B J T m (s + 1)]
    rw [Finset.sum_range_succ']
    have hcongr : ∑ x ∈ Finset.range m, tailCapU MA_u B J T (s + 1 + x) =
        ∑ x ∈ Finset.range m, tailCapU MA_u B J T (s + (x + 1)) :=
      Finset.sum_congr rfl fun x _ => by rw [show s + 1 + x = s + (x + 1) by omega]
    rw [hcongr]; simp only [add_zero]; omega

private theorem tailCapU_anti_v2 (MA_u B J T : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tailCapU MA_u B J T b ≤ tailCapU MA_u B J T a := by
  unfold tailCapU
  split_ifs with h1 h2 h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact min_le_min (capW8000_mono (Nat.div_le_div_left hab (by omega))) le_rfl

private theorem tailCapU_le_MA (MA_u B J T j : ℕ) : tailCapU MA_u B J T j ≤ MA_u := by
  unfold tailCapU; split_ifs; exact Nat.zero_le _; exact min_le_right _ _

private theorem tailCapSum_seg_le (MA_u B J T a b : ℕ) (_hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, tailCapU MA_u B J T (1 + i) ≤ (b - a) * tailCapU MA_u B J T (a + 1) := by
  calc ∑ i ∈ Finset.Ico a b, tailCapU MA_u B J T (1 + i)
      ≤ ∑ _i ∈ Finset.Ico a b, tailCapU MA_u B J T (a + 1) :=
        Finset.sum_le_sum fun i hi =>
          tailCapU_anti_v2 MA_u B J T (by omega) (by have := (Finset.mem_Ico.mp hi).1; omega)
    _ = (b - a) * tailCapU MA_u B J T (a + 1) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]

private theorem sum_range_split_Ico (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, f i = (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.Ico a b, f i := by
  have h1 : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [h1, Finset.sum_union hd]

private theorem sum_Ico_split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ i ∈ Finset.Ico a c, f i = (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Ico b c, f i := by
  have h1 : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [h1, Finset.sum_union hd]

theorem tailCapSum_le_tailCapSumBlk (MA_u W_lo B J T n : ℕ) :
    tailCapSum MA_u B J T n ≤ tailCapSumBlk MA_u W_lo B J T n := by
  unfold tailCapSum tailCapSumBlk
  rw [tailCapSumLoop_eq_sum, zero_add]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hne : (n == 0) = false := beq_false_of_ne hn0
    rw [hne]; dsimp only
    set W_h := B + 5 * J + 9 * T
    set j_flat := min n (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
    have hjf : j_flat ≤ n := min_le_left _ _
    have hflat : ∑ i ∈ Finset.range j_flat, tailCapU MA_u B J T (1 + i) ≤ j_flat * MA_u := by
      calc ∑ i ∈ Finset.range j_flat, tailCapU MA_u B J T (1 + i)
          ≤ ∑ _i ∈ Finset.range j_flat, MA_u := Finset.sum_le_sum fun _ _ => tailCapU_le_MA _ _ _ _ _
        _ = j_flat * MA_u := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    set span := n - j_flat
    by_cases hsp0 : span = 0
    · have hsp_eq : (span == 0) = true := beq_iff_eq.mpr hsp0
      rw [hsp_eq]
      have hjn : j_flat = n := by omega
      rw [← hjn]; exact hflat
    · have hsp_ne : (span == 0) = false := beq_false_of_ne hsp0
      rw [hsp_ne]
      set b1 := j_flat + span / 8
      set b2 := j_flat + (2 * span) / 8
      set b3 := j_flat + (3 * span) / 8
      set b4 := j_flat + (4 * span) / 8
      set b5 := j_flat + (5 * span) / 8
      set b6 := j_flat + (6 * span) / 8
      set b7 := j_flat + (7 * span) / 8
      have h01 : j_flat ≤ b1 := by omega
      have h12 : b1 ≤ b2 := by omega
      have h23 : b2 ≤ b3 := by omega
      have h34 : b3 ≤ b4 := by omega
      have h45 : b4 ≤ b5 := by omega
      have h56 : b5 ≤ b6 := by omega
      have h67 : b6 ≤ b7 := by omega
      have h7n : b7 ≤ n := by omega
      let f : ℕ → ℕ := fun i => tailCapU MA_u B J T (1 + i)
      rw [sum_range_split_Ico f hjf,
          sum_Ico_split f h01 (h12.trans (h23.trans (h34.trans (h45.trans (h56.trans (h67.trans h7n)))))),
          sum_Ico_split f h12 (h23.trans (h34.trans (h45.trans (h56.trans (h67.trans h7n))))),
          sum_Ico_split f h23 (h34.trans (h45.trans (h56.trans (h67.trans h7n)))),
          sum_Ico_split f h34 (h45.trans (h56.trans (h67.trans h7n))),
          sum_Ico_split f h45 (h56.trans (h67.trans h7n)),
          sum_Ico_split f h56 (h67.trans h7n),
          sum_Ico_split f h67 h7n]
      have s1 := tailCapSum_seg_le MA_u B J T j_flat b1 h01
      have s2 := tailCapSum_seg_le MA_u B J T b1 b2 h12
      have s3 := tailCapSum_seg_le MA_u B J T b2 b3 h23
      have s4 := tailCapSum_seg_le MA_u B J T b3 b4 h34
      have s5 := tailCapSum_seg_le MA_u B J T b4 b5 h45
      have s6 := tailCapSum_seg_le MA_u B J T b5 b6 h56
      have s7 := tailCapSum_seg_le MA_u B J T b6 b7 h67
      have s8 := tailCapSum_seg_le MA_u B J T b7 n h7n
      dsimp only [f] at *
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

def canFitE0Loop24k (b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e0 =>
    let rb := B - e0 * b_lo
    let rj := J - e0 * j_lo
    let rt := T - e0 * t_lo
    let sub := 4 * e0 * (EX_DEN + ex_num)
    let hit :=
      if s_lo * EX_DEN ≤ sub then true
      else if rj == 0 then false
      else
        let rem4E := s_lo * EX_DEN - sub
        if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
        else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
        else
          let r_rem := max 1 (r_max - e0)
          let ksum_r := tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem)
          !(4 * EX_DEN * ksum_r < rem4E * MA_u)
    if hit then true else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel (e0 + 1)

def canFitN24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : Bool :=
  if s_lo == 0 then true
  else if J == 0 then false
  else
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
    let sub1 := 4 * emax * (EX_DEN + ex_num)
    if sub1 < s_lo * EX_DEN then
      let rem0 := s_lo * EX_DEN
      let rem1 := s_lo * EX_DEN - sub1
      let b1 := B - emax * b_lo
      let j1 := J - emax * j_lo
      let t1 := T - emax * t_lo
      if evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 &&
         evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 then
        false
      else if slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 then
        false
      else
        let ksum := tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max)
        if 4 * ksum < s_lo * MA_u then false
        else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0
    else
      let ksum := tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max)
      if 4 * ksum < s_lo * MA_u then false
      else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0

private theorem canFitE0Loop_eq_false_of_24k (b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ)
    (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (B J T s_lo r_max : ℕ) :
    ∀ fuel e0,
      canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel e0 = false →
      canFitE0Loop b_lo j_lo t_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel e0 = false
  | 0, _, _ => rfl
  | fuel + 1, e0, h => by
    unfold canFitE0Loop24k at h
    unfold canFitE0Loop
    dsimp only at h ⊢
    set rb := B - e0 * b_lo; set rj := J - e0 * j_lo; set rt := T - e0 * t_lo
    set sub := 4 * e0 * (EX_DEN + ex_num)
    by_cases h1 : s_lo * EX_DEN ≤ sub
    · rw [ite_eq_left h1] at h; simp at h
    · rw [ite_eq_right h1] at h ⊢
      by_cases h2 : (rj == 0) = true
      · rw [ite_eq_left h2] at h ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ fuel (e0 + 1) h
      · rw [ite_eq_right h2] at h ⊢
        set rem4E := s_lo * EX_DEN - sub
        by_cases h3 : evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920
        · rw [ite_eq_left h3] at h ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ fuel (e0 + 1) h
        · rw [ite_eq_right h3] at h ⊢
          by_cases h4 : (!(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14)) = true
          · rw [ite_eq_left h4] at h ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ fuel (e0 + 1) h
          · rw [ite_eq_right h4] at h ⊢
            set r_rem := max 1 (r_max - e0)
            have hle := tailCapSum_le_tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem)
            by_cases h5 : 4 * EX_DEN * tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem) < rem4E * MA_u
            · have h5' : 4 * EX_DEN * tailCapSum MA_u rb rj rt (min (2 * rj) r_rem) < rem4E * MA_u := by
                have := Nat.mul_le_mul_left (4 * EX_DEN) hle; omega
              have hb24 : (!(decide (4 * EX_DEN * tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem) < rem4E * MA_u))) = false := by
                simp [h5]
              have hb0 : (!(decide (4 * EX_DEN * tailCapSum MA_u rb rj rt (min (2 * rj) r_rem) < rem4E * MA_u))) = false := by
                simp [h5']
              rw [hb24] at h; rw [hb0]
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ fuel (e0 + 1) h
            · have hb24 : (!(decide (4 * EX_DEN * tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem) < rem4E * MA_u))) = true := by
                simp [h5]
              rw [hb24] at h; simp at h

theorem canFitN_eq_false_of_canFitN24k {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} {B J T s_lo r_max : ℕ}
    (h : canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N B J T s_lo r_max = false) :
    canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N B J T s_lo r_max = false := by
  unfold canFitN24k at h; unfold canFitN
  by_cases hs0 : (s_lo == 0) = true
  · rw [ite_eq_left hs0] at h; cases h
  · rw [ite_eq_right hs0] at h ⊢
    by_cases hJ0 : (J == 0) = true
    · rw [ite_eq_left hJ0]
    · rw [ite_eq_right hJ0] at h ⊢
      dsimp only at h ⊢
      set MA1920 := 1920 * MA_u * CAP_UNIT
      set emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
      set sub1 := 4 * emax * (EX_DEN + ex_num)
      have hks := tailCapSum_le_tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max)
      by_cases hsub : sub1 < s_lo * EX_DEN
      · rw [ite_eq_left hsub] at h ⊢
        split_ifs at h ⊢ with hba hsl hks1 hks2
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso; omega
        · exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      · rw [ite_eq_right hsub] at h ⊢
        by_cases hks1 : 4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u
        · rw [ite_eq_left (by omega : 4 * tailCapSum MA_u B J T (min (2 * J) r_max) < s_lo * MA_u)]
        · rw [ite_eq_right hks1] at h
          by_cases hks2 : 4 * tailCapSum MA_u B J T (min (2 * J) r_max) < s_lo * MA_u
          · rw [ite_eq_left hks2]
          · rw [ite_eq_right hks2]
            exact canFitE0Loop_eq_false_of_24k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-! ## Section 2: Shifted Lower Bound `ambLbFast24k_shift` -/

private theorem cappedCount_nonneg_v2 (d u cap : ℕ) :
    0 ≤ cappedCount (d : ℤ) (u : ℤ) (cap : ℤ) := by
  rw [← K1_13_2_2_3.capped_card K1_13_2_2_2.proof]; exact Nat.cast_nonneg _

def ambLbFast24k_shift (B J T shift : ℕ) : ℕ :=
  let Bb := min (min B 32160) (32160 - shift)
  let Jj := min J 13920
  let Tt := min T 4320
  if Bb < Jj then
    if Bb + shift < 28800 then exact4dUltra_lb Bb Bb Tt
    else
      let q2 := min Bb (28799 - shift)
      let base := exact4dUltra_lb q2 q2 Tt
      if Bb ≤ q2 then base
      else
        let qm := (q2 + Bb) / 2
        let cM := min (min (cap24000 (qm + shift)) Jj) q2
        let cB := min (min (cap24000 (Bb + shift)) Jj) qm
        base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt
  else
    let qFlat_raw := max 28799 ((1041100 - 25 * Jj) / 26)
    let qFlat := qFlat_raw - shift
    let q2 := min Bb qFlat
    let base := if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt
    if Bb ≤ q2 then base
    else
      let qm := (q2 + Bb) / 2
      let cM := min (min (cap24000 (qm + shift)) Jj) q2
      let cB := min (min (cap24000 (Bb + shift)) Jj) qm
      base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt

private theorem ambLbFast24k_shift_seg_le {Bb Jj Tt shift q2 : ℕ}
    (hB : Bb ≤ 32160) (hJ : Jj ≤ 13920) (hT : Tt ≤ 4320)
    (hq2B : q2 ≤ Bb)
    (hbase : (if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) ≤ ambCount24000 q2 Jj Tt) :
    let qm := (q2 + Bb) / 2
    let cM := min (min (cap24000 (qm + shift)) Jj) q2
    let cB := min (min (cap24000 (Bb + shift)) Jj) qm
    (if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) +
      (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt ≤ ambCount24000 Bb Jj Tt := by
  dsimp only
  set qm := (q2 + Bb) / 2
  set cM := min (min (cap24000 (qm + shift)) Jj) q2
  set cB := min (min (cap24000 (Bb + shift)) Jj) qm
  have hq2m : q2 ≤ qm := by omega
  have hqmB : qm ≤ Bb := by omega
  have hsumB := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
  have hsum2 := ambCount24000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
  have hsplit : Finset.range (Bb + 1) = (Finset.range (q2 + 1) ∪ Finset.Ioc q2 qm) ∪ Finset.Ioc qm Bb := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd1 : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 qm) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  have hd2 : Disjoint (Finset.range (q2 + 1) ∪ Finset.Ioc q2 qm) (Finset.Ioc qm Bb) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, ← hsum2] at hsumB
  have hslice_lb : ∀ (q_hi u q : ℕ), u ≤ q → u ≤ cap24000 (q_hi + shift) → u ≤ Jj → q ≤ q_hi →
      (polyJUltra_lb u Tt : ℤ) ≤ cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    intro q_hi u q huq hucap huJ hqle
    have hu_capq : u ≤ cap24000 q := hucap.trans (cap24000_antitone (by omega))
    have hu_min : u ≤ min q (cap24000 q) := le_min huq hu_capq
    have h1 : (polyJUltra_lb u Tt : ℤ) ≤ cappedCount (u : ℤ) (u : ℤ) (Tt : ℤ) := by
      have h0 := polyJUltra_lb_le_cappedCount u Tt
      have hnn := cappedCount_nonneg_v2 u u Tt
      omega
    exact h1.trans ((cappedCount_mono_d (Int.natCast_nonneg u) (by exact_mod_cast hu_min)).trans
      (cappedCount_mono_u (by exact_mod_cast huJ)))
  have hseg1 : ((qm - q2) * polyJUltra_lb cM Tt : ℤ) ≤
      ∑ q ∈ Finset.Ioc q2 qm, cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    calc ((qm - q2) * polyJUltra_lb cM Tt : ℤ)
        = ∑ _ ∈ Finset.Ioc q2 qm, (polyJUltra_lb cM Tt : ℤ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hq2m]
      _ ≤ _ := Finset.sum_le_sum fun q hq => by
          have hq1 := (Finset.mem_Ioc.mp hq).1; have hq2 := (Finset.mem_Ioc.mp hq).2
          exact hslice_lb qm cM q ((min_le_right _ _).trans (by omega))
            ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hq2
  have hseg2 : ((Bb - qm) * polyJUltra_lb cB Tt : ℤ) ≤
      ∑ q ∈ Finset.Ioc qm Bb, cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    calc ((Bb - qm) * polyJUltra_lb cB Tt : ℤ)
        = ∑ _ ∈ Finset.Ioc qm Bb, (polyJUltra_lb cB Tt : ℤ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hqmB]
      _ ≤ _ := Finset.sum_le_sum fun q hq => by
          have hq1 := (Finset.mem_Ioc.mp hq).1; have hq2 := (Finset.mem_Ioc.mp hq).2
          exact hslice_lb Bb cB q ((min_le_right _ _).trans (by omega))
            ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hq2
  have hz : (((if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) +
      (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt : ℕ) : ℤ) ≤
      (ambCount24000 Bb Jj Tt : ℤ) := by
    rw [hsumB]
    have hb_z : (((if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) : ℕ) : ℤ) ≤
        (ambCount24000 q2 Jj Tt : ℤ) := by exact_mod_cast hbase
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq2m, Nat.cast_sub hqmB]
    linarith
  exact_mod_cast hz

theorem ambLbFast24k_shift_le (B J T shift : ℕ) :
    ambLbFast24k_shift B J T shift ≤ ambCount24000 B J T := by
  rw [ambCount24000_clamp]
  unfold ambLbFast24k_shift
  set Bb := min (min B 32160) (32160 - shift)
  set Jj := min J 13920
  set Tt := min T 4320
  have hBb_le : Bb ≤ min B 32160 := min_le_left _ _
  have hB : Bb ≤ 32160 := hBb_le.trans (min_le_right _ _)
  have hJ : Jj ≤ 13920 := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  suffices h : (if Bb < Jj then
      if Bb + shift < 28800 then exact4dUltra_lb Bb Bb Tt
      else
        let q2 := min Bb (28799 - shift)
        let base := exact4dUltra_lb q2 q2 Tt
        if Bb ≤ q2 then base
        else
          let qm := (q2 + Bb) / 2
          let cM := min (min (cap24000 (qm + shift)) Jj) q2
          let cB := min (min (cap24000 (Bb + shift)) Jj) qm
          base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt
    else
      let qFlat_raw := max 28799 ((1041100 - 25 * Jj) / 26)
      let qFlat := qFlat_raw - shift
      let q2 := min Bb qFlat
      let base := if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt
      if Bb ≤ q2 then base
      else
        let qm := (q2 + Bb) / 2
        let cM := min (min (cap24000 (qm + shift)) Jj) q2
        let cB := min (min (cap24000 (Bb + shift)) Jj) qm
        base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt) ≤
      ambCount24000 Bb Jj Tt by
    exact h.trans (ambCount24000_mono hBb_le le_rfl le_rfl)
  have hbase_le : ∀ q2, q2 ≤ Bb → q2 ≤ max 28799 ((1041100 - 25 * Jj) / 26) →
      (if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) ≤ ambCount24000 q2 Jj Tt := by
    intro q2 hq2B hq2flat
    by_cases hlt : q2 < Jj
    · rw [ite_eq_left hlt]
      have hqJ : q2 ≤ 13920 := by omega
      have hcap : ∀ q ≤ q2, q2 ≤ cap24000 q := fun q hq => by
        unfold cap24000; rw [ite_eq_left (by omega)]; exact hqJ
      calc exact4dUltra_lb q2 q2 Tt
          ≤ exact4dO1_8000 q2 q2 Tt := exact4dUltra_lb_le q2 q2 Tt
        _ = ambCount24000 q2 q2 Tt := exact4dO1Raw_eq_ambCount24000 q2 q2 Tt (hq2B.trans hB) hqJ hT le_rfl hcap
        _ ≤ ambCount24000 q2 Jj Tt := ambCount24000_mono le_rfl (by omega) le_rfl
    · rw [ite_eq_right hlt]
      calc exact4dUltra_lb q2 Jj Tt
          ≤ exact4dO1_8000 q2 Jj Tt := exact4dUltra_lb_le q2 Jj Tt
        _ = ambCount24000 q2 Jj Tt := exact4dO1Raw_eq_ambCount24000 q2 Jj Tt (hq2B.trans hB) hJ hT (by omega)
              (fun q hq => qFlat24000_cap_ge Jj q hJ (hq.trans hq2flat))
  by_cases hlt : Bb < Jj
  · rw [ite_eq_left hlt]
    by_cases hsh : Bb + shift < 28800
    · rw [ite_eq_left hsh]
      have h1 := hbase_le Bb le_rfl (by omega)
      rwa [ite_eq_left hlt] at h1
    · rw [ite_eq_right hsh]
      set q2 := min Bb (28799 - shift)
      have hq2B : q2 ≤ Bb := min_le_left _ _
      have hq2lt : q2 < Jj := by omega
      have hb0 := hbase_le q2 hq2B (by omega)
      by_cases hBq2 : Bb ≤ q2
      · rw [ite_eq_left hBq2]
        rw [ite_eq_left hq2lt] at hb0
        exact hb0.trans (ambCount24000_mono hq2B le_rfl le_rfl)
      · rw [ite_eq_right hBq2]
        have hseg := ambLbFast24k_shift_seg_le (shift := shift) hB hJ hT hq2B hb0
        rwa [ite_eq_left hq2lt] at hseg
  · rw [ite_eq_right hlt]
    set qFlat_raw := max 28799 ((1041100 - 25 * Jj) / 26)
    set q2 := min Bb (qFlat_raw - shift)
    have hq2B : q2 ≤ Bb := min_le_left _ _
    have hb0 := hbase_le q2 hq2B (by dsimp only [q2]; omega)
    by_cases hBq2 : Bb ≤ q2
    · rw [ite_eq_left hBq2]
      exact hb0.trans (ambCount24000_mono hq2B le_rfl le_rfl)
    · rw [ite_eq_right hBq2]
      exact ambLbFast24k_shift_seg_le (shift := shift) hB hJ hT hq2B hb0

/-! ## Section 3: 3-Disjoint-Strip + Cut Box Cardinality Bound (`cutSlopes24k_v2`) -/

def cutSlopes24k_v2 (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
  let B1 := B2b - hb_hi; let J1 := B2j - hj_hi; let T1 := B2t - ht_hi
  let mb :=
    if b_cut ≤ B1 then
      let cap_b := cap24000 B2b
      let u_b := min (min (B1 + 1) cap_b) J1
      polyJUltra_lb u_b T1
    else 0
  let mj :=
    if J0 ≤ 13920 then
      let qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
      let q_lo_j := if j_cut ≤ J1 then J0 else max J0 (b_cut + 1)
      if hb_lo + q_lo_j ≤ qf_J0 && q_lo_j ≤ B1 then
        (min B1 (qf_J0 - hb_lo) - q_lo_j + 1) * puNatUltra_lb (J1 + 1) T1
      else 0
    else 0
  let mt :=
    if 3 * T0 ≤ J1 && J1 ≤ 13920 then
      let qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      let q_lo_t := if t_cut ≤ T1 then J1 else max J1 (b_cut + 1)
      if hb_lo + q_lo_t ≤ qf_J1 && q_lo_t ≤ B1 then
        let r := J1 - 3 * T0
        let h2 := r / 2
        (min B1 (qf_J1 - hb_lo) - q_lo_t + 1) * (h2 + 1) * (r + 1 - h2)
      else 0
    else 0
  (mb, mj, mt)

private theorem cap24000_ge_of_le_qf_v2 {q u : ℕ} (hu : u ≤ 13920)
    (hq : q ≤ min 32160 ((1041100 - 25 * u) / 26)) : u ≤ cap24000 q := by
  unfold cap24000
  split_ifs with hlt
  · exact hu
  · have hq2 : q ≤ (1041100 - 25 * u) / 26 := hq.trans (min_le_right _ _)
    omega

private theorem sum_range_odd_pairs_v2 (r : ℕ) :
    ∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) = (r / 2 + 1) * (r + 1 - r / 2) := by
  have hz : ((∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) : ℕ) : ℤ) =
      (((r / 2 + 1) * (r + 1 - r / 2) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hstep : ∀ m2 ∈ Finset.range (r / 2 + 1), ((r - 2 * m2 + 1 : ℕ) : ℤ) = (r : ℤ) + 1 - 2 * (m2 : ℤ) := by
      intro m2 hm2; have := Finset.mem_range.mp hm2; omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hmul2 : 2 * ∑ m2 ∈ Finset.range (r / 2 + 1), (m2 : ℤ) = ((r / 2 + 1 : ℕ) : ℤ) * ((r / 2 : ℕ) : ℤ) := by
      have h0 := Finset.sum_range_id (r / 2 + 1)
      have h2 : 2 * ((r / 2 + 1) * (r / 2) / 2) = (r / 2 + 1) * (r / 2) := by
        rcases Nat.even_or_odd (r / 2) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact Nat.mul_div_cancel' ⟨(r / 2 + 1) * q, by rw [hq]; ring⟩
        · exact Nat.mul_div_cancel' ⟨(q + 1) * (r / 2), by rw [hq]; ring⟩
      have hz0 : ((∑ x ∈ Finset.range (r / 2 + 1), x : ℕ) : ℤ) = (((r / 2 + 1) * (r / 2) / 2 : ℕ) : ℤ) := by
        rw [Nat.add_sub_cancel] at h0; exact_mod_cast h0
      rw [Nat.cast_sum] at hz0
      have h2z : 2 * (((r / 2 + 1) * (r / 2) / 2 : ℕ) : ℤ) = ((r / 2 + 1 : ℕ) : ℤ) * ((r / 2 : ℕ) : ℤ) := by
        exact_mod_cast h2
      linarith
    rw [hmul2]
    have hle : r / 2 ≤ r + 1 := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  exact_mod_cast hz

theorem card_jetExponentsShift24000_sub_cut_strips_le
    {B2b B2j B2t hb_lo hb hb_hi hj_lo hj hj_hi ht_lo ht ht_hi b_cut j_cut t_cut : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (hhb1 : hb_lo ≤ hb) (hhb2 : hb ≤ hb_hi) (hhb3 : hb_hi ≤ B2b)
    (hhj1 : hj_lo ≤ hj) (hhj2 : hj ≤ hj_hi) (hhj3 : hj_hi ≤ B2j)
    (hht1 : ht_lo ≤ ht) (hht2 : ht ≤ ht_hi) (hht3 : ht_hi ≤ B2t)
    (hbc : b_cut ≤ B2b - hb_lo) (hjc : j_cut ≤ B2j - hj_lo) (htc : t_cut ≤ B2t - ht_lo) :
    let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
    let Sh := (jetExponentsShift24000_finite (B2b - hb) (B2j - hj) (B2t - ht) hb).toFinset
    let Scut := Sh.filter fun m => !(m.weight gradeWeight ≤ b_cut && m.weight oldWeight ≤ j_cut && m 3 ≤ t_cut)
    Scut.card + ambCount24000 b_cut j_cut t_cut +
      sl.1 * (hb - hb_lo) + sl.2.1 * (hj - hj_lo) + sl.2.2 * (ht - ht_lo) ≤
      ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  dsimp only [B_MAX24000, J_MAX24000, T_MAX24000] at hB2b hB2j hB2t
  set B0 := B2b - hb_lo; set J0 := B2j - hj_lo; set T0 := B2t - ht_lo
  set B1 := B2b - hb_hi; set J1 := B2j - hj_hi; set T1 := B2t - ht_hi
  set db := hb - hb_lo; set dj := hj - hj_lo; set dt := ht - ht_lo
  set S0 := (jetExponentsShift24000_finite B0 J0 T0 hb_lo).toFinset
  set Sh := (jetExponentsShift24000_finite (B2b - hb) (B2j - hj) (B2t - ht) hb).toFinset
  set Sh_out := Sh.filter fun m => !(m.weight gradeWeight ≤ b_cut && m.weight oldWeight ≤ j_cut && m 3 ≤ t_cut)
  set S_box : Finset JetExp := Koala6978.Jet4.Row4Bank24000.jetColumns24000.filter (fun m => fitsBox24000 b_cut j_cut t_cut m)
  have hSbox_card : S_box.card = ambCount24000 b_cut j_cut t_cut := rfl
  have hmem_Sbox : ∀ m, m ∈ S_box ↔ m ∈ jetExponents24000 ∧
      m.weight gradeWeight ≤ b_cut ∧ m.weight oldWeight ≤ j_cut ∧ m 3 ≤ t_cut := fun m => by
    simp only [S_box, Finset.mem_filter, Koala6978.Jet4.Row4Bank24000.jetColumns24000,
      Set.Finite.mem_toFinset, fitsBox24000, decide_eq_true_eq]
  have hSh_sub : Sh ⊆ S0 := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm ⊢
    refine ⟨hm.1.trans (by omega), hm.2.1.trans (by omega), hm.2.2.1.trans (by omega), hm.2.2.2.trans ?_⟩
    unfold capLinShift24000
    exact max_le_max (min_le_min_left 13920 (Nat.div_le_div_right (by omega))) le_rfl
  have hSbox_sub : S_box ⊆ S0 := by
    intro m hm
    rw [hmem_Sbox] at hm
    rw [Set.Finite.mem_toFinset]
    refine ⟨hm.2.1.trans (by omega), hm.2.2.1.trans (by omega), hm.2.2.2.trans (by omega), ?_⟩
    exact hm.1.2.2.2.trans (le_max_right _ _)
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  let mkE : ℕ → ℕ → ℕ → ℕ → JetExp := fun a0 a1 a2 a3 =>
    Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
  have hmkE : ∀ a0 a1 a2 a3, mkE a0 a1 a2 a3 0 = a0 ∧ mkE a0 a1 a2 a3 1 = a1 ∧
      mkE a0 a1 a2 a3 2 = a2 ∧ mkE a0 a1 a2 a3 3 = a3 := fun a0 a1 a2 a3 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mkE]
  -- 1. Strip B (active only when b_cut ≤ B1): `B0 - db < grade`
  let stripB : Finset JetExp :=
    if b_cut ≤ B1 then S0.filter fun m => B0 - db < m.weight gradeWeight else ∅
  set mb := (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
  have hB_card : mb * db ≤ stripB.card := by
    dsimp only [mb, cutSlopes24k_v2, stripB]
    by_cases hbcB1 : b_cut ≤ B1
    · rw [ite_eq_left hbcB1, ite_eq_left hbcB1]
      set u_b := min (min (B1 + 1) (cap24000 B2b)) J1
      let fibB := K1_13_2_2_3.cappedColumns (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)
      let domB := Finset.Ioc (B0 - db) B0 ×ˢ fibB
      let fB : ℕ × JetExp → JetExp := fun p =>
        mkE (p.1 - (p.2 1 + p.2 2 + p.2 3)) (p.2 1) (p.2 2) (p.2 3)
      have hfB_mem : ∀ p ∈ domB, fB p ∈ S0.filter fun m => B0 - db < m.weight gradeWeight := by
        intro ⟨q, e⟩ hp
        simp only [domB, fibB, Finset.mem_product, Finset.mem_Ioc, K1_13_2_2_3.mem_cappedColumns,
          K1_13_2_2.mem_cumulativeColumns] at hp
        rcases hp with ⟨⟨hq1, hq2⟩, ⟨⟨heG, heO⟩, he3⟩⟩
        have hcap_le : cap24000 B2b ≤ cap24000 q := cap24000_antitone (by omega)
        have h123_le : e 1 + e 2 + e 3 ≤ u_b := by
          have hGe : e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := hsumG e
          omega
        have hu_q : u_b ≤ q := by dsimp only [u_b]; omega
        have hu_cap : u_b ≤ cap24000 q := (by dsimp only [u_b]; omega : u_b ≤ cap24000 B2b).trans hcap_le
        have hG : (fB (q, e)).weight gradeWeight = q := by
          rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hO : (fB (q, e)).weight oldWeight = e.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [fB, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨by rw [hG]; omega, by rw [hO]; dsimp only [u_b] at heO; omega, by simp [fB, hmkE]; omega, ?_⟩,
          by rw [hG]; omega⟩
        rw [hG]; simp only [fB, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
        exact (h123_le.trans hu_cap).trans (le_max_right _ _)
      have hfB_inj : Set.InjOn fB (domB : Set (ℕ × JetExp)) := by
        intro ⟨q1, e1⟩ h1 ⟨q2, e2⟩ h2 heq
        simp only [Finset.mem_coe, domB, fibB, Finset.mem_product, Finset.mem_Ioc, K1_13_2_2_3.mem_cappedColumns,
          K1_13_2_2.mem_cumulativeColumns] at h1 h2
        have hGe1 : e1.weight gradeWeight = u_b := by exact_mod_cast h1.2.1.1
        have hGe2 : e2.weight gradeWeight = u_b := by exact_mod_cast h2.2.1.1
        have h123_1 : e1 1 + e1 2 + e1 3 ≤ q1 := by have := hsumG e1; dsimp only [u_b] at hGe1; omega
        have h123_2 : e2 1 + e2 2 + e2 3 ≤ q2 := by have := hsumG e2; dsimp only [u_b] at hGe2; omega
        have hG1 : (fB (q1, e1)).weight gradeWeight = q1 := by
          rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hG2 : (fB (q2, e2)).weight gradeWeight = q2 := by
          rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hq : q1 = q2 := by rw [← hG1, ← hG2, heq]
        have he1 : e1 1 = e2 1 := by have := congrArg (fun e : JetExp => e 1) heq; simpa [fB, hmkE] using this
        have he2 : e1 2 = e2 2 := by have := congrArg (fun e : JetExp => e 2) heq; simpa [fB, hmkE] using this
        have he3 : e1 3 = e2 3 := by have := congrArg (fun e : JetExp => e 3) heq; simpa [fB, hmkE] using this
        have he0 : e1 0 = e2 0 := by have := hsumG e1; have := hsumG e2; omega
        have he_eq : e1 = e2 := by ext i; fin_cases i <;> assumption
        exact Prod.ext hq he_eq
      have hcard := Finset.card_le_card_of_injOn fB (fun p hp => hfB_mem p hp) hfB_inj
      rw [Finset.card_product, Nat.card_Ioc, show B0 - (B0 - db) = db by omega] at hcard
      have hfib_eq : fibB.card = (cappedCount (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)).toNat := by
        have h := K1_13_2_2_3.capped_card K1_13_2_2_2.proof (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)
        dsimp only [fibB]; omega
      rw [hfib_eq] at hcard
      have hpoly := polyJUltra_lb_le_cappedCount u_b T1
      calc polyJUltra_lb u_b T1 * db = db * polyJUltra_lb u_b T1 := mul_comm _ _
        _ ≤ db * (cappedCount (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)).toNat := Nat.mul_le_mul_left db hpoly
        _ ≤ _ := hcard
    · rw [ite_eq_right hbcB1, zero_mul]; exact Nat.zero_le _
  -- 2. Strip J: `q_lo_j ≤ q ≤ B1`, `J0 - dj < old`, `m 3 ≤ T0 - dt`
  set q_lo_j := if j_cut ≤ J1 then J0 else max J0 (b_cut + 1)
  let stripJ : Finset JetExp := S0.filter fun m =>
    q_lo_j ≤ m.weight gradeWeight ∧ m.weight gradeWeight ≤ B1 ∧ J0 - dj < m.weight oldWeight ∧ m 3 ≤ T0 - dt
  set mj := (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
  have hJ_card : mj * dj ≤ stripJ.card := by
    dsimp only [mj, cutSlopes24k_v2]
    have hJ0_le : J0 ≤ 13920 := by omega
    rw [ite_eq_left hJ0_le]
    set qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
    by_cases hcond : (hb_lo + q_lo_j ≤ qf_J0 && q_lo_j ≤ B1) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set q_hi_j := min B1 (qf_J0 - hb_lo)
      set K := min T1 ((J1 + 1) / 3)
      let fibJ : Finset ((_ : ℕ) × ℕ) := (Finset.range (K + 1)).sigma fun k => Finset.range ((J1 + 1 - 3 * k) / 2 + 1)
      let domJ := ((Finset.Icc q_lo_j q_hi_j) ×ˢ (Finset.Ioc (J0 - dj) J0)) ×ˢ fibJ
      let fJ : (ℕ × ℕ) × ((_ : ℕ) × ℕ) → JetExp := fun p =>
        let q := p.1.1; let u := p.1.2; let k := p.2.1; let m2 := p.2.2
        let m1 := u - 3 * k - 2 * m2
        mkE (q - (m1 + m2 + k)) m1 m2 k
      have hfJ_mem : ∀ p ∈ domJ, fJ p ∈ stripJ := by
        intro ⟨⟨q, u⟩, ⟨k, m2⟩⟩ hp
        simp only [domJ, fibJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
          Finset.mem_sigma, Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hu1, hu2⟩⟩, ⟨hk, hm2⟩⟩
        have hq_ge_J0 : J0 ≤ q := by dsimp only [q_lo_j] at hq1; split_ifs at hq1 <;> omega
        have hcapJ : J0 ≤ cap24000 q := cap24000_ge_of_le_qf_v2 hJ0_le (by omega)
        have hG : (fJ ((q, u), ⟨k, m2⟩)).weight gradeWeight = q := by
          rw [hsumG]; simp only [fJ, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hO : (fJ ((q, u), ⟨k, m2⟩)).weight oldWeight = u := by
          rw [hsumO]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨by rw [hG]; omega, by rw [hO]; omega, by simp [fJ, hmkE]; omega, ?_⟩,
          by rw [hG]; omega, by rw [hG]; omega, by rw [hO]; omega, by simp [fJ, hmkE]; omega⟩
        rw [hG]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
        exact (by omega : u - 3 * k - 2 * m2 + m2 + k ≤ cap24000 q).trans (le_max_right _ _)
      have hfJ_inj : Set.InjOn fJ (domJ : Set ((ℕ × ℕ) × ((_ : ℕ) × ℕ))) := by
        intro ⟨⟨q1, u1⟩, ⟨k1, m21⟩⟩ h1 ⟨⟨q2, u2⟩, ⟨k2, m22⟩⟩ h2 heq
        simp only [Finset.mem_coe, domJ, fibJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
          Finset.mem_sigma, Finset.mem_range] at h1 h2
        have hq1_ge : J0 ≤ q1 := by dsimp only [q_lo_j] at h1; split_ifs at h1 <;> omega
        have hq2_ge : J0 ≤ q2 := by dsimp only [q_lo_j] at h2; split_ifs at h2 <;> omega
        have hG1 : (fJ ((q1, u1), ⟨k1, m21⟩)).weight gradeWeight = q1 := by
          rw [hsumG]; simp only [fJ, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hG2 : (fJ ((q2, u2), ⟨k2, m22⟩)).weight gradeWeight = q2 := by
          rw [hsumG]; simp only [fJ, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hO1 : (fJ ((q1, u1), ⟨k1, m21⟩)).weight oldWeight = u1 := by
          rw [hsumO]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hO2 : (fJ ((q2, u2), ⟨k2, m22⟩)).weight oldWeight = u2 := by
          rw [hsumO]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hq : q1 = q2 := by rw [← hG1, ← hG2, heq]
        have hu : u1 = u2 := by rw [← hO1, ← hO2, heq]
        have hk : k1 = k2 := by have := congrArg (fun e : JetExp => e 3) heq; simpa [fJ, hmkE] using this
        have hm2 : m21 = m22 := by have := congrArg (fun e : JetExp => e 2) heq; simpa [fJ, hmkE] using this
        subst hq; subst hu; subst hk; subst hm2; rfl
      have hcard := Finset.card_le_card_of_injOn fJ (fun p hp => hfJ_mem p hp) hfJ_inj
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Ioc] at hcard
      have hfib_card : fibJ.card = ∑ k ∈ Finset.range (K + 1), ((J1 + 1 - 3 * k) / 2 + 1) := by
        simp [fibJ, Finset.card_sigma]
      rw [hfib_card, show J0 - (J0 - dj) = dj by omega] at hcard
      have hpu := puNatUltra_lb_le (J1 + 1) T1
      calc (q_hi_j - q_lo_j + 1) * puNatUltra_lb (J1 + 1) T1 * dj
          = (q_hi_j + 1 - q_lo_j) * dj * puNatUltra_lb (J1 + 1) T1 := by
            have : q_hi_j - q_lo_j + 1 = q_hi_j + 1 - q_lo_j := by omega
            rw [this]; ring
        _ ≤ (q_hi_j + 1 - q_lo_j) * dj * ∑ k ∈ Finset.range (K + 1), ((J1 + 1 - 3 * k) / 2 + 1) :=
            Nat.mul_le_mul_left _ hpu
        _ ≤ stripJ.card := hcard
    · rw [ite_eq_right hcond, zero_mul]; exact Nat.zero_le _
  -- 3. Strip T: `q_lo_t ≤ q ≤ B1`, `T0 - dt < m 3`
  set q_lo_t := if t_cut ≤ T1 then J1 else max J1 (b_cut + 1)
  let stripT : Finset JetExp := S0.filter fun m =>
    q_lo_t ≤ m.weight gradeWeight ∧ m.weight gradeWeight ≤ B1 ∧ T0 - dt < m 3
  set mt := (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
  have hT_card : mt * dt ≤ stripT.card := by
    dsimp only [mt, cutSlopes24k_v2]
    by_cases h1 : (3 * T0 ≤ J1 && J1 ≤ 13920) = true
    · rw [ite_eq_left h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      set qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      by_cases h2 : (hb_lo + q_lo_t ≤ qf_J1 && q_lo_t ≤ B1) = true
      · rw [ite_eq_left h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        set q_hi_t := min B1 (qf_J1 - hb_lo)
        set r := J1 - 3 * T0
        let fibT : Finset ((_ : ℕ) × ℕ) := (Finset.range (r / 2 + 1)).sigma fun m2 => Finset.range (r - 2 * m2 + 1)
        let domT := ((Finset.Icc q_lo_t q_hi_t) ×ˢ (Finset.Ioc (T0 - dt) T0)) ×ˢ fibT
        let fT : (ℕ × ℕ) × ((_ : ℕ) × ℕ) → JetExp := fun p =>
          let q := p.1.1; let k := p.1.2; let m2 := p.2.1; let m1 := p.2.2
          mkE (q - (m1 + m2 + k)) m1 m2 k
        have hfT_mem : ∀ p ∈ domT, fT p ∈ stripT := by
          intro ⟨⟨q, k⟩, ⟨m2, m1⟩⟩ hp
          simp only [domT, fibT, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
            Finset.mem_sigma, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hk1, hk2⟩⟩, ⟨hm2, hm1⟩⟩
          have hq_ge_J1 : J1 ≤ q := by dsimp only [q_lo_t] at hq1; split_ifs at hq1 <;> omega
          have hcapT : J1 ≤ cap24000 q := cap24000_ge_of_le_qf_v2 h1.2 (by omega)
          have hG : (fT ((q, k), ⟨m2, m1⟩)).weight gradeWeight = q := by
            rw [hsumG]; simp only [fT, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
          have hO : (fT ((q, k), ⟨m2, m1⟩)).weight oldWeight = m1 + 2 * m2 + 3 * k := by
            rw [hsumO]; simp only [fT, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨⟨by rw [hG]; omega, by rw [hO]; omega, by simp [fT, hmkE]; omega, ?_⟩,
            by rw [hG]; omega, by rw [hG]; omega, by simp [fT, hmkE]; omega⟩
          rw [hG]; simp only [fT, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
          exact (by omega : m1 + m2 + k ≤ cap24000 q).trans (le_max_right _ _)
        have hfT_inj : Set.InjOn fT (domT : Set ((ℕ × ℕ) × ((_ : ℕ) × ℕ))) := by
          intro ⟨⟨q1, k1⟩, ⟨m21, m11⟩⟩ h1' ⟨⟨q2, k2⟩, ⟨m22, m12⟩⟩ h2' heq
          simp only [Finset.mem_coe, domT, fibT, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
            Finset.mem_sigma, Finset.mem_range] at h1' h2'
          have hq1_ge : J1 ≤ q1 := by dsimp only [q_lo_t] at h1'; split_ifs at h1' <;> omega
          have hq2_ge : J1 ≤ q2 := by dsimp only [q_lo_t] at h2'; split_ifs at h2' <;> omega
          have hG1 : (fT ((q1, k1), ⟨m21, m11⟩)).weight gradeWeight = q1 := by
            rw [hsumG]; simp only [fT, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
          have hG2 : (fT ((q2, k2), ⟨m22, m12⟩)).weight gradeWeight = q2 := by
            rw [hsumG]; simp only [fT, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
          have hq : q1 = q2 := by rw [← hG1, ← hG2, heq]
          have hk : k1 = k2 := by have := congrArg (fun e : JetExp => e 3) heq; simpa [fT, hmkE] using this
          have hm2 : m21 = m22 := by have := congrArg (fun e : JetExp => e 2) heq; simpa [fT, hmkE] using this
          have hm1 : m11 = m12 := by have := congrArg (fun e : JetExp => e 1) heq; simpa [fT, hmkE] using this
          subst hq; subst hk; subst hm2; subst hm1; rfl
        have hcard := Finset.card_le_card_of_injOn fT (fun p hp => hfT_mem p hp) hfT_inj
        rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Ioc] at hcard
        have hfib_card : fibT.card = (r / 2 + 1) * (r + 1 - r / 2) := by
          simp only [fibT, Finset.card_sigma, Finset.card_range]
          exact sum_range_odd_pairs_v2 r
        rw [hfib_card, show T0 - (T0 - dt) = dt by omega] at hcard
        have hqeq : q_hi_t - q_lo_t + 1 = q_hi_t + 1 - q_lo_t := by omega
        calc (q_hi_t - q_lo_t + 1) * (r / 2 + 1) * (r + 1 - r / 2) * dt
            = (q_hi_t + 1 - q_lo_t) * dt * ((r / 2 + 1) * (r + 1 - r / 2)) := by rw [hqeq]; ring
          _ ≤ stripT.card := hcard
      · rw [ite_eq_right h2, zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right h1, zero_mul]; exact Nat.zero_le _
  -- 4. Pairwise disjointness of `Sh_out, S_box, stripB, stripJ, stripT` inside `S0`!
  have hd_out_box : Disjoint Sh_out S_box := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    rw [hmem_Sbox] at hm2
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
    rcases h1 with (h1 | h1) | h1
    · exact h1 hm2.2.1
    · exact h1 hm2.2.2.1
    · exact h1 hm2.2.2.2
  have hd_out_B : Disjoint Sh_out stripB := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).1
    rw [Set.Finite.mem_toFinset] at h1
    dsimp only [stripB] at hm2; split_ifs at hm2 with hbcB1
    · have := (Finset.mem_filter.mp hm2).2; have := h1.1; omega
    · simp at hm2
  have hd_box_B : Disjoint S_box stripB := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [hmem_Sbox] at hm1
    dsimp only [stripB] at hm2; split_ifs at hm2 with hbcB1
    · have := (Finset.mem_filter.mp hm2).2; have := hm1.2.1; omega
    · simp at hm2
  have hd_out_J : Disjoint Sh_out stripJ := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).1
    rw [Set.Finite.mem_toFinset] at h1
    have := (Finset.mem_filter.mp hm2).2.2.2.1; have := h1.2.1; omega
  have hd_box_J : Disjoint S_box stripJ := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [hmem_Sbox] at hm1
    have h2 := (Finset.mem_filter.mp hm2).2
    dsimp only [q_lo_j] at h2; split_ifs at h2 with hjc1
    · have := hm1.2.2.1; omega
    · have := hm1.2.1; omega
  have hd_BJ : Disjoint stripB stripJ := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    dsimp only [stripB] at hm1; split_ifs at hm1 with hbcB1
    · have := (Finset.mem_filter.mp hm1).2; have := (Finset.mem_filter.mp hm2).2.2.1; omega
    · simp at hm1
  have hd_out_T : Disjoint Sh_out stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).1
    rw [Set.Finite.mem_toFinset] at h1
    have := (Finset.mem_filter.mp hm2).2.2.2; have := h1.2.2.1; omega
  have hd_box_T : Disjoint S_box stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [hmem_Sbox] at hm1
    have h2 := (Finset.mem_filter.mp hm2).2
    dsimp only [q_lo_t] at h2; split_ifs at h2 with htc1
    · have := hm1.2.2.2; omega
    · have := hm1.2.1; omega
  have hd_BT : Disjoint stripB stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    dsimp only [stripB] at hm1; split_ifs at hm1 with hbcB1
    · have := (Finset.mem_filter.mp hm1).2; have := (Finset.mem_filter.mp hm2).2.2.1; omega
    · simp at hm1
  have hd_JT : Disjoint stripJ stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have := (Finset.mem_filter.mp hm1).2.2.2.2; have := (Finset.mem_filter.mp hm2).2.2.2; omega
  have hB_sub : stripB ⊆ S0 := by
    dsimp only [stripB]; split_ifs; exact Finset.filter_subset _ _; exact Finset.empty_subset _
  have hunion_sub : Sh_out ∪ S_box ∪ stripB ∪ stripJ ∪ stripT ⊆ S0 :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset ((Finset.filter_subset _ _).trans hSh_sub) hSbox_sub)
      hB_sub) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hcard_union : (Sh_out ∪ S_box ∪ stripB ∪ stripJ ∪ stripT).card =
      Sh_out.card + S_box.card + stripB.card + stripJ.card + stripT.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint hd_out_box]
    · exact Finset.disjoint_union_left.mpr ⟨hd_out_B, hd_box_B⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_out_J, hd_box_J⟩, hd_BJ⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_out_T, hd_box_T⟩, hd_BT⟩, hd_JT⟩
  have hle_S0 : Sh_out.card + S_box.card + stripB.card + stripJ.card + stripT.card ≤ S0.card := by
    rw [← hcard_union]; exact Finset.card_le_card hunion_sub
  have hS0_ub : S0.card ≤ ambCount24000_ub4_shift B0 J0 T0 hb_lo := ambCount24000_ub4_shift_ge B0 J0 T0 hb_lo
  change Sh_out.card + ambCount24000 b_cut j_cut t_cut + mb * db + mj * dj + mt * dt ≤
    ambCount24000_ub4_shift B0 J0 T0 hb_lo
  omega

/-! ## Section 4: Linear `s`-Slope Lower Bound `greedySSlope24k` on `greedySq4M_blk` -/

def greedySSlope24k (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let L := min (2 * J) r
  let W_h := B + 5 * J + 9 * T
  let j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
  let rem0 := s_hi * MA_u
  let (rem1, lin1) := greedyBlockStep r 0 j_flat (4 * MA_u) rem0 0
  let tot := 4 * r * r * MA_u
  let (j_end, final_rem, final_lin) :=
    if rem1 == 0 then
      (min ((s_hi + 3) / 4) j_flat, 0, lin1)
    else if L ≤ j_flat then
      (L, rem1, lin1)
    else
      let span := L - j_flat
      let b1 := j_flat + span / 4
      let b2 := j_flat + (2 * span) / 4
      let b3 := j_flat + (3 * span) / 4
      let (rem2, lin2) := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) rem1 lin1
      if rem2 == 0 then (b1, 0, lin2)
      else
        let (rem3, lin3) := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) rem2 lin2
        if rem3 == 0 then (b2, 0, lin3)
        else
          let (rem4, lin4) := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) rem3 lin3
          if rem4 == 0 then (b3, 0, lin4)
          else
            let (rem5, lin5) := greedyBlockStep r b3 L (4 * tailCapU MA_u B J T (b3 + 1)) rem4 lin4
            (L, rem5, lin5)
  if 0 < final_rem || tot < final_lin then 0
  else
    let je := max 1 j_end
    if 2 * je ≤ 2 * r + 1 then (2 * r + 1 - 2 * je) * MA_u else 0

/-! ## Section 5: Pure-`ℕ` 4D Linear Farkas Witness Verifier (`farkas4VerifyOne`) -/

def farkas4VerifyOne (ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ) (strict : Bool) : Bool :=
  if Ln == 0 then if strict then false else decide (need == 0)
  else
    let (num, den) := match fk with
      | 0 => (ab, lb)
      | 1 => (aj, lj)
      | 2 => (at_, lt)
      | _ => (as_, ls)
    if fk < 4 && 0 < den && 0 < num then
      let cb := num * lb - den * ab
      let cj := num * lj - den * aj
      let ct := num * lt - den * at_
      let cs := num * ls - den * as_
      let exc := cb * Db + cj * Dj + ct * Dt + cs * Ds
      if strict then decide (den * need + exc < num * Ln)
      else decide (den * need + exc ≤ num * Ln)
    else false

theorem farkas4VerifyOne_sound {ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk db dj dt ds : ℕ}
    {strict : Bool}
    (hdb : db ≤ Db) (hdj : dj ≤ Dj) (hdt : dt ≤ Dt) (hds : ds ≤ Ds)
    (hlin : Ln ≤ lb * db + lj * dj + lt * dt + ls * ds)
    (hchk : farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk strict = true) :
    if strict then need < ab * db + aj * dj + at_ * dt + as_ * ds
    else need ≤ ab * db + aj * dj + at_ * dt + as_ * ds := by
  unfold farkas4VerifyOne at hchk
  by_cases hLn : (Ln == 0) = true
  · rw [ite_eq_left hLn] at hchk
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hchk ⊢
      omega
    · simp at hchk
  · rw [ite_eq_right hLn] at hchk
    rcases hp : (match fk with | 0 => (ab, lb) | 1 => (aj, lj) | 2 => (at_, lt) | _ => (as_, ls)) with ⟨num, den⟩
    rw [hp] at hchk
    dsimp only at hchk
    by_cases hok : (fk < 4 && 0 < den && 0 < num) = true
    · rw [ite_eq_left hok] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hden_pos : 0 < den := hok.1.2
      have hcb : num * lb ≤ den * ab + (num * lb - den * ab) := by omega
      have hcj : num * lj ≤ den * aj + (num * lj - den * aj) := by omega
      have hct : num * lt ≤ den * at_ + (num * lt - den * at_) := by omega
      have hcs : num * ls ≤ den * as_ + (num * ls - den * as_) := by omega
      have hmul : num * Ln ≤ den * (ab * db + aj * dj + at_ * dt + as_ * ds) +
          ((num * lb - den * ab) * Db + (num * lj - den * aj) * Dj +
           (num * lt - den * at_) * Dt + (num * ls - den * as_) * Ds) := by
        calc num * Ln ≤ num * (lb * db + lj * dj + lt * dt + ls * ds) := Nat.mul_le_mul_left _ hlin
          _ = (num * lb) * db + (num * lj) * dj + (num * lt) * dt + (num * ls) * ds := by ring
          _ ≤ (den * ab + (num * lb - den * ab)) * db +
              (den * aj + (num * lj - den * aj)) * dj +
              (den * at_ + (num * lt - den * at_)) * dt +
              (den * as_ + (num * ls - den * as_)) * ds :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_right _ hcb) (Nat.mul_le_mul_right _ hcj))
                (Nat.mul_le_mul_right _ hct)) (Nat.mul_le_mul_right _ hcs)
          _ = den * (ab * db + aj * dj + at_ * dt + as_ * ds) +
              ((num * lb - den * ab) * db + (num * lj - den * aj) * dj +
               (num * lt - den * at_) * dt + (num * ls - den * as_) * ds) := by ring
          _ ≤ den * (ab * db + aj * dj + at_ * dt + as_ * ds) +
              ((num * lb - den * ab) * Db + (num * lj - den * aj) * Dj +
               (num * lt - den * at_) * Dt + (num * ls - den * as_) * Ds) :=
              Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_left _ hdb) (Nat.mul_le_mul_left _ hdj))
                (Nat.mul_le_mul_left _ hdt)) (Nat.mul_le_mul_left _ hds)) _
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk ⊢
        have hle : den * need ≤ den * (ab * db + aj * dj + at_ * dt + as_ * ds) := by omega
        exact Nat.le_of_mul_le_mul_left hle hden_pos
      · simp only [↓reduceIte, decide_eq_true_eq] at hchk ⊢
        have hlt : den * need < den * (ab * db + aj * dj + at_ * dt + as_ * ds) := by omega
        exact Nat.lt_of_mul_lt_mul_left hlt
    · rw [ite_eq_right hok] at hchk; simp at hchk

/-- Scaled version of `farkas4VerifyOne_sound` for continuous `(db*M, dj*M, dt*M, ds_M)` with `ds_M ≤ Ds*M`. -/
theorem farkas4VerifyOne_sound_scaled {ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk db dj dt ds_M M : ℕ}
    {strict : Bool} (hM_pos : 0 < M)
    (hdb : db ≤ Db) (hdj : dj ≤ Dj) (hdt : dt ≤ Dt) (hds : ds_M ≤ Ds * M)
    (hlin : Ln * M ≤ lb * (db * M) + lj * (dj * M) + lt * (dt * M) + ls * ds_M)
    (hchk : farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk strict = true) :
    if strict then need * M < ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M
    else need * M ≤ ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M := by
  unfold farkas4VerifyOne at hchk
  by_cases hLn : (Ln == 0) = true
  · rw [ite_eq_left hLn] at hchk
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hchk ⊢
      rw [hchk, zero_mul]; exact Nat.zero_le _
    · simp at hchk
  · rw [ite_eq_right hLn] at hchk
    rcases hp : (match fk with | 0 => (ab, lb) | 1 => (aj, lj) | 2 => (at_, lt) | _ => (as_, ls)) with ⟨num, den⟩
    rw [hp] at hchk; dsimp only at hchk
    by_cases hok : (fk < 4 && 0 < den && 0 < num) = true
    · rw [ite_eq_left hok] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hden_pos : 0 < den := hok.1.2
      have hcb : num * lb ≤ den * ab + (num * lb - den * ab) := by omega
      have hcj : num * lj ≤ den * aj + (num * lj - den * aj) := by omega
      have hct : num * lt ≤ den * at_ + (num * lt - den * at_) := by omega
      have hcs : num * ls ≤ den * as_ + (num * ls - den * as_) := by omega
      set exc := (num * lb - den * ab) * Db + (num * lj - den * aj) * Dj +
          (num * lt - den * at_) * Dt + (num * ls - den * as_) * Ds
      have hmul : num * (Ln * M) ≤ den * (ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M) + exc * M := by
        calc num * (Ln * M)
            ≤ num * (lb * (db * M) + lj * (dj * M) + lt * (dt * M) + ls * ds_M) := Nat.mul_le_mul_left _ hlin
          _ = (num * lb) * (db * M) + (num * lj) * (dj * M) + (num * lt) * (dt * M) + (num * ls) * ds_M := by ring
          _ ≤ (den * ab + (num * lb - den * ab)) * (db * M) +
              (den * aj + (num * lj - den * aj)) * (dj * M) +
              (den * at_ + (num * lt - den * at_)) * (dt * M) +
              (den * as_ + (num * ls - den * as_)) * ds_M :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_right _ hcb) (Nat.mul_le_mul_right _ hcj))
                (Nat.mul_le_mul_right _ hct)) (Nat.mul_le_mul_right _ hcs)
          _ = den * (ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M) +
              ((num * lb - den * ab) * (db * M) + (num * lj - den * aj) * (dj * M) +
               (num * lt - den * at_) * (dt * M) + (num * ls - den * as_) * ds_M) := by ring
          _ ≤ den * (ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M) + exc * M := by
              have h1 : (num * lb - den * ab) * (db * M) ≤ (num * lb - den * ab) * (Db * M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M hdb)
              have h2 : (num * lj - den * aj) * (dj * M) ≤ (num * lj - den * aj) * (Dj * M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M hdj)
              have h3 : (num * lt - den * at_) * (dt * M) ≤ (num * lt - den * at_) * (Dt * M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M hdt)
              have h4 : (num * ls - den * as_) * ds_M ≤ (num * ls - den * as_) * (Ds * M) :=
                Nat.mul_le_mul_left _ hds
              have he : (num * lb - den * ab) * (Db * M) + (num * lj - den * aj) * (Dj * M) +
                  (num * lt - den * at_) * (Dt * M) + (num * ls - den * as_) * (Ds * M) = exc * M := by
                dsimp only [exc]; ring
              linarith
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk ⊢
        have hchkM : (den * need + exc) * M ≤ (num * Ln) * M := Nat.mul_le_mul_right M hchk
        have hle : den * (need * M) ≤ den * (ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M) := by
          have : (den * need + exc) * M = den * (need * M) + exc * M := by ring
          have : (num * Ln) * M = num * (Ln * M) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hle hden_pos
      · simp only [↓reduceIte, decide_eq_true_eq] at hchk ⊢
        have hchkM : (den * need + exc) * M < (num * Ln) * M := Nat.mul_lt_mul_of_pos_right hchk hM_pos
        have hlt : den * (need * M) < den * (ab * (db * M) + aj * (dj * M) + at_ * (dt * M) + as_ * ds_M) := by
          have : (den * need + exc) * M = den * (need * M) + exc * M := by ring
          have : (num * Ln) * M = num * (Ln * M) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hlt
    · rw [ite_eq_right hok] at hchk; simp at hchk

/-! ## Section 4b: Continuous `greedySq4M_blk_s_slope_sound` -/

private theorem greedy_weighted_sum_slope_le (L : ℕ) (w c v : ℕ → ℕ) (B M je : ℕ)
    (hw : ∀ a b, a ≤ b → b < L → w b ≤ w a)
    (hje1 : 1 ≤ je) (hjeL : je ≤ L)
    (hBcap : B ≤ ∑ t ∈ Finset.range je, c t)
    (hv : ∀ t < L, v t ≤ c t * M)
    (hsumv : ∑ t ∈ Finset.range L, v t ≤ B * M) :
    ∑ t ∈ Finset.range L, w t * v t + w (je - 1) * (B * M - ∑ t ∈ Finset.range L, v t) ≤
      (∑ t ∈ Finset.range L, w t * greedyAlloc c B t) * M := by
  by_cases hB0 : B = 0
  · subst hB0
    have hv0 : ∀ t ∈ Finset.range L, v t = 0 := by
      intro t ht
      have hle : v t ≤ ∑ i ∈ Finset.range L, v i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
      omega
    have hsum0 : ∑ t ∈ Finset.range L, w t * v t = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hv0 t ht, mul_zero]
    rw [hsum0]; simp
  · have hsum_g : ∀ n, ∑ t ∈ Finset.range n, greedyAlloc c B t = min B (∑ t ∈ Finset.range n, c t) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        unfold greedyAlloc; omega
    have hsum_gL : ∑ t ∈ Finset.range L, greedyAlloc c B t = B := by
      rw [hsum_g L]
      have hle : ∑ t ∈ Finset.range je, c t ≤ ∑ t ∈ Finset.range L, c t :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hjeL)
      exact min_eq_left (hBcap.trans hle)
    have hex_p : ∃ p, B ≤ ∑ i ∈ Finset.range (p + 1), c i := ⟨je - 1, by rwa [Nat.sub_add_cancel hje1]⟩
    classical
    let p := Nat.find hex_p
    have hp_ge : B ≤ ∑ i ∈ Finset.range (p + 1), c i := Nat.find_spec hex_p
    have hp_le : p ≤ je - 1 := Nat.find_min' hex_p (by rwa [Nat.sub_add_cancel hje1])
    have hp_ltL : p < L := by omega
    have hp_min : ∀ t < p, ∑ i ∈ Finset.range (t + 1), c i < B := fun t ht =>
      Nat.lt_of_not_ge (Nat.find_min hex_p ht)
    have hg_lt : ∀ t < p, greedyAlloc c B t = c t := fun t ht => by
      have h1 := hp_min t ht
      rw [Finset.sum_range_succ] at h1
      unfold greedyAlloc; omega
    have hg_gt : ∀ t, p < t → greedyAlloc c B t = 0 := fun t ht => by
      have hle : ∑ i ∈ Finset.range (p + 1), c i ≤ ∑ i ∈ Finset.range t, c i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      unfold greedyAlloc; omega
    have hz_term : ∀ t ∈ Finset.range L,
        (w p : ℤ) * ((greedyAlloc c B t * M : ℕ) - (v t : ℤ)) ≤
          (w t : ℤ) * ((greedyAlloc c B t * M : ℕ) - (v t : ℤ)) := by
      intro t ht
      have htL : t < L := Finset.mem_range.mp ht
      rcases lt_trichotomy t p with hlt | rfl | hgt
      · have hgt_eq := hg_lt t hlt
        have hvt := hv t htL
        have hwt : (w p : ℤ) ≤ (w t : ℤ) := by exact_mod_cast hw t p (by omega) hp_ltL
        have hnn : (0 : ℤ) ≤ (greedyAlloc c B t * M : ℕ) - (v t : ℤ) := by
          rw [hgt_eq]; have : (v t : ℤ) ≤ (c t * M : ℕ) := by exact_mod_cast hvt
          linarith
        nlinarith
      · exact le_rfl
      · have hgt_eq := hg_gt t hgt
        have hwt : (w t : ℤ) ≤ (w p : ℤ) := by exact_mod_cast hw p t (by omega) htL
        rw [hgt_eq, zero_mul]; push_cast
        have hvnn : (0 : ℤ) ≤ (v t : ℤ) := Nat.cast_nonneg _
        nlinarith
    have hsum_z := Finset.sum_le_sum hz_term
    rw [← Finset.mul_sum] at hsum_z
    have hdiff_eq : ∑ t ∈ Finset.range L, ((greedyAlloc c B t * M : ℕ) - (v t : ℤ)) =
        ((B * M - ∑ t ∈ Finset.range L, v t : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Nat.cast_sub hsumv, Nat.cast_sum]
      congr 1
      have : ∑ t ∈ Finset.range L, ((greedyAlloc c B t * M : ℕ) : ℤ) =
          ((∑ t ∈ Finset.range L, greedyAlloc c B t * M : ℕ) : ℤ) := by rw [Nat.cast_sum]
      rw [this, ← Finset.sum_mul, hsum_gL]
    rw [hdiff_eq] at hsum_z
    have hwp_ge : (w (je - 1) : ℤ) ≤ (w p : ℤ) := by exact_mod_cast hw p (je - 1) hp_le (by omega)
    have hstep1 : (w (je - 1) : ℤ) * ((B * M - ∑ t ∈ Finset.range L, v t : ℕ) : ℤ) ≤
        (w p : ℤ) * ((B * M - ∑ t ∈ Finset.range L, v t : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right hwp_ge (Nat.cast_nonneg _)
    have hrhs_eq : ∑ t ∈ Finset.range L, (w t : ℤ) * ((greedyAlloc c B t * M : ℕ) - (v t : ℤ)) =
        (((∑ t ∈ Finset.range L, w t * greedyAlloc c B t) * M : ℕ) : ℤ) -
          ((∑ t ∈ Finset.range L, w t * v t : ℕ) : ℤ) := by
      have h1 : ∀ t ∈ Finset.range L, (w t : ℤ) * ((greedyAlloc c B t * M : ℕ) - (v t : ℤ)) =
          ((w t * greedyAlloc c B t * M : ℕ) : ℤ) - ((w t * v t : ℕ) : ℤ) := by
        intro t _; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← Finset.sum_mul]
    rw [hrhs_eq] at hsum_z
    have hfinal_z : ((∑ t ∈ Finset.range L, w t * v t + w (je - 1) * (B * M - ∑ t ∈ Finset.range L, v t) : ℕ) : ℤ) ≤
        (((∑ t ∈ Finset.range L, w t * greedyAlloc c B t) * M : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]; linarith
    exact_mod_cast hfinal_z

private def genGreedyLoop (r : ℕ) (capFn : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem, lin => (rem, lin)
  | n + 1, j, rem, lin =>
    let x := min (capFn j) rem
    genGreedyLoop r capFn n (j + 1) (rem - x) (lin + (2 * (r - (1 + j)) + 1) * x)

private theorem genGreedyLoop_zero_rem (r : ℕ) (capFn : ℕ → ℕ) :
    ∀ n j lin, genGreedyLoop r capFn n j 0 lin = (0, lin) := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro j lin; simp [genGreedyLoop, ih]

private theorem genGreedyLoop_add (r : ℕ) (capFn : ℕ → ℕ) :
    ∀ m n a rem lin,
      genGreedyLoop r capFn (m + n) a rem lin =
        let p := genGreedyLoop r capFn m a rem lin
        genGreedyLoop r capFn n (a + m) p.1 p.2 := by
  intro m; induction m with
  | zero => intro n a rem lin; simp [genGreedyLoop]
  | succ m ih =>
    intro n a rem lin
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [genGreedyLoop]
    rw [ih n (a + 1), show a + 1 + m = a + (m + 1) by omega]

private theorem genGreedyLoop_congr (r : ℕ) (c1 c2 : ℕ → ℕ) :
    ∀ n a rem lin, (∀ j, a ≤ j → j < a + n → c1 j = c2 j) →
      genGreedyLoop r c1 n a rem lin = genGreedyLoop r c2 n a rem lin := by
  intro n; induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro a rem lin h
    simp only [genGreedyLoop]
    rw [h a le_rfl (by omega)]
    exact ih (a + 1) _ _ fun j hj1 hj2 => h j (by omega) (by omega)

private theorem genGreedyLoop_const_eq_blockStep (r a b cap4 rem lin : ℕ) (hbr : b ≤ r) :
    genGreedyLoop r (fun _ => cap4) (b - a) a rem lin = greedyBlockStep r a b cap4 rem lin := by
  have hcap0 : ∀ n j rm l, genGreedyLoop r (fun _ => 0) n j rm l = (rm, l) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro j rm l; simp [genGreedyLoop, ih]
  unfold greedyBlockStep
  by_cases hrem0 : rem = 0
  · subst hrem0; simp [genGreedyLoop_zero_rem]
  by_cases hba : b ≤ a
  · have hsub : b - a = 0 := Nat.sub_eq_zero_of_le hba
    simp [hsub, genGreedyLoop, hba]
  by_cases hc0 : cap4 = 0
  · subst hc0; simp [hcap0]
  have hcond : (rem == 0 || decide (b ≤ a) || cap4 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨hrem0, hba⟩, hc0⟩
  rw [ite_eq_right (by simp [hcond])]
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hmain : ∀ n a rem lin, a + n ≤ r → 0 < cap4 →
      genGreedyLoop r (fun _ => cap4) n a rem lin =
        let use := min rem (n * cap4)
        let q := use / cap4
        let remStep := use % cap4
        (rem - use,
         lin + cap4 * q * (2 * (r - a) - q) +
           if remStep == 0 then 0 else remStep * (2 * (r - a - q - 1) + 1)) := by
    intro n; induction n with
    | zero => intro a rem lin _ _; simp [genGreedyLoop]
    | succ m ih =>
      intro a rem lin hle hcpos
      simp only [genGreedyLoop]
      by_cases hlt : rem < cap4
      · have hmin : min cap4 rem = rem := min_eq_right (le_of_lt hlt)
        rw [hmin, Nat.sub_self, genGreedyLoop_zero_rem]
        have huse : min rem ((m + 1) * cap4) = rem := min_eq_left (by nlinarith)
        rw [huse, Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        by_cases hr0 : rem = 0
        · subst hr0; simp
        · have hne : (rem == 0) = false := beq_false_of_ne hr0
          rw [ite_eq_right (by simp [hne])]
          have h1 : r - a - 0 - 1 = r - (1 + a) := by omega
          rw [h1]; simp; ring
      · push Not at hlt
        have hmin : min cap4 rem = cap4 := min_eq_left hlt
        rw [hmin, ih (a + 1) (rem - cap4) (lin + (2 * (r - (1 + a)) + 1) * cap4) (by omega) hcpos]
        dsimp only
        set use1 := min (rem - cap4) (m * cap4)
        have huse : min rem ((m + 1) * cap4) = cap4 + use1 := by
          have : (m + 1) * cap4 = cap4 + m * cap4 := by ring
          rw [this]; omega
        have hq : (cap4 + use1) / cap4 = use1 / cap4 + 1 := by
          rw [add_comm, Nat.add_div_right _ hcpos]
        have hmod : (cap4 + use1) % cap4 = use1 % cap4 := by
          rw [add_comm, Nat.add_mod_right]
        rw [huse, hq, hmod]
        have hq_le : use1 / cap4 ≤ m := by
          have hle1 : use1 ≤ m * cap4 := min_le_right _ _
          exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hle1)
        have hrem_eq : rem - cap4 - use1 = rem - (cap4 + use1) := by omega
        have hidx : r - (a + 1) - use1 / cap4 - 1 = r - a - (use1 / cap4 + 1) - 1 := by omega
        have hsum_eq :
            (2 * (r - (1 + a)) + 1) * cap4 + cap4 * (use1 / cap4) * (2 * (r - (a + 1)) - use1 / cap4) =
            cap4 * (use1 / cap4 + 1) * (2 * (r - a) - (use1 / cap4 + 1)) := by
          set q := use1 / cap4
          zify [show 1 + a ≤ r by omega, show a + 1 ≤ r by omega,
                show q ≤ 2 * (r - (a + 1)) by omega, show a ≤ r by omega,
                show q + 1 ≤ 2 * (r - a) by omega]
          ring
        refine Prod.ext hrem_eq ?_
        dsimp only
        rw [hidx]
        have : lin + (2 * (r - (1 + a)) + 1) * cap4 +
            cap4 * (use1 / cap4) * (2 * (r - (a + 1)) - use1 / cap4) =
            lin + cap4 * (use1 / cap4 + 1) * (2 * (r - a) - (use1 / cap4 + 1)) := by omega
        omega
  exact hmain n a rem lin hbr (Nat.pos_of_ne_zero hc0)

private theorem genGreedyLoop_eq_greedyAlloc (r : ℕ) (capFn : ℕ → ℕ) (S : ℕ) :
    ∀ n a lin,
      (genGreedyLoop r capFn n a (S - ∑ i ∈ Finset.range a, capFn i) lin).2 =
        lin + ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + t))) + 1) * greedyAlloc capFn S (a + t) := by
  intro n; induction n with
  | zero => intro _ _ ; simp [genGreedyLoop]
  | succ n ih =>
    intro a lin
    simp only [genGreedyLoop]
    have hx : min (capFn a) (S - ∑ i ∈ Finset.range a, capFn i) = greedyAlloc capFn S a := by
      unfold greedyAlloc; rw [min_comm]
    have hrem : S - ∑ i ∈ Finset.range a, capFn i - greedyAlloc capFn S a =
        S - ∑ i ∈ Finset.range (a + 1), capFn i := by
      rw [Finset.sum_range_succ]; unfold greedyAlloc; omega
    rw [hx, hrem, ih (a + 1)]
    rw [Finset.sum_range_succ']
    have hshift : ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + 1 + t))) + 1) * greedyAlloc capFn S (a + 1 + t) =
        ∑ t ∈ Finset.range n, (2 * (r - (1 + (a + (t + 1)))) + 1) * greedyAlloc capFn S (a + (t + 1)) := by
      refine Finset.sum_congr rfl fun t _ => by rw [show a + 1 + t = a + (t + 1) by omega]
    rw [hshift]; simp only [add_zero]; omega

private theorem greedyBlockStep_rem_eq (r a b cap rem acc : ℕ) :
    (greedyBlockStep r a b cap rem acc).1 = rem - (b - a) * cap := by
  unfold greedyBlockStep
  by_cases h0 : (rem == 0 || decide (b ≤ a) || cap == 0) = true
  · rw [ite_eq_left h0]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
    rcases h0 with (hr0 | hba) | hc0
    · rw [hr0, Nat.zero_sub]
    · have : b - a = 0 := by omega
      rw [this, zero_mul, Nat.sub_zero]
    · rw [hc0, mul_zero, Nat.sub_zero]
  · rw [ite_eq_right h0]; dsimp only; omega

theorem greedySq4M_blk_s_slope_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {W_lo B J T_b r s_hi : ℕ}
    (hWlo_pos : 1 ≤ W_lo) (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hhb : (shape4 h).b ≤ B) (hhj : (shape4 h).j ≤ J) (hht : (shape4 h).t ≤ T_b)
    (hsh : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M) :
    greedySq4M_blk (capW8000 W_lo) W_lo B J T_b r s_hi * (480 * CAP_UNIT) * ctx.M +
      greedySSlope24k (capW8000 W_lo) W_lo B J T_b r s_hi * (480 * CAP_UNIT) *
        (s_hi * ctx.M - 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) ≤
      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * ctx.M := by
  set MA_u := capW8000 W_lo
  by_cases hsl0 : greedySSlope24k MA_u W_lo B J T_b r s_hi = 0
  · rw [hsl0, zero_mul, zero_mul, add_zero]
    exact Nat.mul_le_mul_right ctx.M (greedySq4M_blk_sound ctx hWlo_pos hWlo hM hh0 hhb hhj hht hsh)
  · -- Slope is nonzero: extract `j_end`, `final_rem = 0`, `final_lin ≤ tot`, `2 * je ≤ 2 * r + 1`!
    set L := min (2 * J) r
    set W_h := B + 5 * J + 9 * T_b
    set j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
    set span := L - j_flat
    set b1 := j_flat + span / 4
    set b2 := j_flat + (2 * span) / 4
    set b3 := j_flat + (3 * span) / 4
    have hL_r : L ≤ r := min_le_right _ _
    have hjf_L : j_flat ≤ L := min_le_left _ _
    have hb1 : j_flat ≤ b1 := by omega
    have hb2 : b1 ≤ b2 := by omega
    have hb3 : b2 ≤ b3 := by omega
    have hb4 : b3 ≤ L := by omega
    let capBlk : ℕ → ℕ := fun t =>
      if t < j_flat then 4 * MA_u
      else if t < b1 then 4 * tailCapU MA_u B J T_b (j_flat + 1)
      else if t < b2 then 4 * tailCapU MA_u B J T_b (b1 + 1)
      else if t < b3 then 4 * tailCapU MA_u B J T_b (b2 + 1)
      else 4 * tailCapU MA_u B J T_b (b3 + 1)
    set p1 := greedyBlockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0
    set p2 := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T_b (j_flat + 1)) p1.1 p1.2
    set p3 := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T_b (b1 + 1)) p2.1 p2.2
    set p4 := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T_b (b2 + 1)) p3.1 p3.2
    set p5 := greedyBlockStep r b3 L (4 * tailCapU MA_u B J T_b (b3 + 1)) p4.1 p4.2
    have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
    -- Step 1: Identify `(j_end, final_rem, final_lin)` and prove `s_hi * MA_u ≤ ∑ t < je, capBlk t` and `je ≤ L`!
    have hcap_seg : ∀ a b c_val, a ≤ b → (∀ t, a ≤ t → t < b → capBlk t = c_val) →
        ∑ t ∈ Finset.Ico a b, capBlk t = (b - a) * c_val := fun a b c_val _ hfg => by
      rw [Finset.sum_congr rfl fun t ht => hfg t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2,
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hsum0 : ∑ t ∈ Finset.range j_flat, capBlk t = j_flat * (4 * MA_u) := by
      rw [← Nat.Ico_zero_eq_range, hcap_seg 0 j_flat (4 * MA_u) (Nat.zero_le _)
        (fun t _ ht => by dsimp [capBlk]; rw [ite_eq_left ht]), Nat.sub_zero]
    have hsum1 : ∑ t ∈ Finset.range b1, capBlk t =
        j_flat * (4 * MA_u) + (b1 - j_flat) * (4 * tailCapU MA_u B J T_b (j_flat + 1)) := by
      rw [sum_range_split_Ico capBlk hb1, hsum0, hcap_seg j_flat b1 _ hb1
        (fun t h1 h2 => by dsimp [capBlk]; rw [ite_eq_right (by omega), ite_eq_left h2])]
    have hsum2 : ∑ t ∈ Finset.range b2, capBlk t =
        ∑ t ∈ Finset.range b1, capBlk t + (b2 - b1) * (4 * tailCapU MA_u B J T_b (b1 + 1)) := by
      rw [sum_range_split_Ico capBlk hb2, hcap_seg b1 b2 _ hb2
        (fun t h1 h2 => by dsimp [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2])]
    have hsum3 : ∑ t ∈ Finset.range b3, capBlk t =
        ∑ t ∈ Finset.range b2, capBlk t + (b3 - b2) * (4 * tailCapU MA_u B J T_b (b2 + 1)) := by
      rw [sum_range_split_Ico capBlk hb3, hcap_seg b2 b3 _ hb3
        (fun t h1 h2 => by dsimp [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2])]
    have hsum4 : ∑ t ∈ Finset.range L, capBlk t =
        ∑ t ∈ Finset.range b3, capBlk t + (L - b3) * (4 * tailCapU MA_u B J T_b (b3 + 1)) := by
      rw [sum_range_split_Ico capBlk hb4, hcap_seg b3 L _ hb4
        (fun t h1 h2 => by dsimp [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])]
    have hp1_rem : p1.1 = s_hi * MA_u - j_flat * (4 * MA_u) := by
      simpa using greedyBlockStep_rem_eq r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0
    have hp2_rem : p2.1 = p1.1 - (b1 - j_flat) * (4 * tailCapU MA_u B J T_b (j_flat + 1)) :=
      greedyBlockStep_rem_eq r j_flat b1 _ p1.1 p1.2
    have hp3_rem : p3.1 = p2.1 - (b2 - b1) * (4 * tailCapU MA_u B J T_b (b1 + 1)) :=
      greedyBlockStep_rem_eq r b1 b2 _ p2.1 p2.2
    have hp4_rem : p4.1 = p3.1 - (b3 - b2) * (4 * tailCapU MA_u B J T_b (b2 + 1)) :=
      greedyBlockStep_rem_eq r b2 b3 _ p3.1 p3.2
    have hp5_rem : p5.1 = p4.1 - (L - b3) * (4 * tailCapU MA_u B J T_b (b3 + 1)) :=
      greedyBlockStep_rem_eq r b3 L _ p4.1 p4.2
    -- Extract the tuple `(j_end, final_rem, final_lin)` from `greedySSlope24k`
    set trip :=
      if p1.1 == 0 then (min ((s_hi + 3) / 4) j_flat, 0, p1.2)
      else if L ≤ j_flat then (L, p1.1, p1.2)
      else if p2.1 == 0 then (b1, 0, p2.2)
      else if p3.1 == 0 then (b2, 0, p3.2)
      else if p4.1 == 0 then (b3, 0, p4.2)
      else (L, p5.1, p5.2)
    have hsl_eq : greedySSlope24k MA_u W_lo B J T_b r s_hi =
        if 0 < trip.2.1 || 4 * r * r * MA_u < trip.2.2 then 0
        else
          let je := max 1 trip.1
          if 2 * je ≤ 2 * r + 1 then (2 * r + 1 - 2 * je) * MA_u else 0 := by
      unfold greedySSlope24k
      dsimp only [L, W_h, j_flat, span, b1, b2, b3, p1, p2, p3, p4, p5, trip]
    rw [hsl_eq] at hsl0 ⊢
    have hnot_zero : ¬ (0 < trip.2.1 || 4 * r * r * MA_u < trip.2.2) = true := by
      intro h0; rw [ite_eq_left h0] at hsl0; exact hsl0 rfl
    rw [ite_eq_right hnot_zero] at hsl0 ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hnot_zero
    have hrem0 : trip.2.1 = 0 := by omega
    have hlin_le_tot : trip.2.2 ≤ 4 * r * r * MA_u := hnot_zero.2
    set je := max 1 trip.1
    have h2je : 2 * je ≤ 2 * r + 1 := by
      by_contra hlt; rw [ite_eq_right hlt] at hsl0; exact hsl0 rfl
    rw [ite_eq_left h2je]
    have hje_r : je ≤ r := by omega
    -- Also prove `s_hi * MA_u ≤ ∑ t ∈ range (min je L), capBlk t` and `trip.1 ≤ L`!
    have htrip_props : trip.1 ≤ L ∧ s_hi * MA_u ≤ ∑ t ∈ Finset.range trip.1, capBlk t ∧
        (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 = trip.2.2 := by
      -- First link `genGreedyLoop` to `(p1..p5)` (same 5-block decomposition as `greedySq4M_blk_le`)
      have hgen_eq : genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0 =
          if p1.1 == 0 || L ≤ j_flat then p1 else p5 := by
        have hL_eq : L = j_flat + (L - j_flat) := by omega
        conv_lhs => rw [hL_eq, genGreedyLoop_add]; dsimp only; rw [zero_add]
        have hseg0 : genGreedyLoop r capBlk j_flat 0 (s_hi * MA_u) 0 = p1 := by
          rw [genGreedyLoop_congr r capBlk (fun _ => 4 * MA_u) j_flat 0 (s_hi * MA_u) 0
            (fun j _ hj => by dsimp only [capBlk]; rw [ite_eq_left (by omega)])]
          simpa [p1] using genGreedyLoop_const_eq_blockStep r 0 j_flat (4 * MA_u) (s_hi * MA_u) 0 (by omega)
        rw [hseg0]
        by_cases hstop : (p1.1 == 0 || decide (L ≤ j_flat)) = true
        · rw [ite_eq_left (by simp [hstop])]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hstop
          rcases hstop with h1 | h2
          · rw [h1, genGreedyLoop_zero_rem]; exact Prod.ext h1.symm rfl
          · have : L - j_flat = 0 := by omega
            rw [this]; rfl
        · rw [ite_eq_right (by simp [hstop])]
          have h1234 : L - j_flat = (b1 - j_flat) + ((b2 - b1) + ((b3 - b2) + (L - b3))) := by omega
          rw [h1234, genGreedyLoop_add]; dsimp only
          rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T_b (j_flat + 1))
            (b1 - j_flat) j_flat p1.1 p1.2 (fun j _ _ => by dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]),
            genGreedyLoop_const_eq_blockStep r j_flat b1 _ p1.1 p1.2 (by omega)]
          change genGreedyLoop r capBlk ((b2 - b1) + ((b3 - b2) + (L - b3))) (j_flat + (b1 - j_flat)) p2.1 p2.2 = p5
          rw [show j_flat + (b1 - j_flat) = b1 by omega, genGreedyLoop_add]; dsimp only
          rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T_b (b1 + 1))
            (b2 - b1) b1 p2.1 p2.2 (fun j _ _ => by dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]),
            genGreedyLoop_const_eq_blockStep r b1 b2 _ p2.1 p2.2 (by omega)]
          change genGreedyLoop r capBlk ((b3 - b2) + (L - b3)) (b1 + (b2 - b1)) p3.1 p3.2 = p5
          rw [show b1 + (b2 - b1) = b2 by omega, genGreedyLoop_add]; dsimp only
          rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T_b (b2 + 1))
            (b3 - b2) b2 p3.1 p3.2 (fun j _ _ => by dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]),
            genGreedyLoop_const_eq_blockStep r b2 b3 _ p3.1 p3.2 (by omega)]
          change genGreedyLoop r capBlk (L - b3) (b2 + (b3 - b2)) p4.1 p4.2 = p5
          rw [show b2 + (b3 - b2) = b3 by omega]
          rw [genGreedyLoop_congr r capBlk (fun _ => 4 * tailCapU MA_u B J T_b (b3 + 1))
            (L - b3) b3 p4.1 p4.2 (fun j _ _ => by dsimp only [capBlk]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])]
          exact genGreedyLoop_const_eq_blockStep r b3 L _ p4.1 p4.2 (by omega)
      have hzero_step : ∀ a b cap acc, greedyBlockStep r a b cap 0 acc = (0, acc) := fun a b cap acc => by
        unfold greedyBlockStep; simp
      dsimp only [trip] at hrem0 ⊢
      by_cases h1 : (p1.1 == 0) = true
      · rw [ite_eq_left h1] at hrem0 ⊢
        have hp10 : p1.1 = 0 := beq_iff_eq.mp h1
        have hle_jf : min ((s_hi + 3) / 4) j_flat ≤ j_flat := min_le_right _ _
        refine ⟨hle_jf.trans hjf_L, ?_, ?_⟩
        · rw [← Nat.Ico_zero_eq_range, hcap_seg 0 (min ((s_hi + 3) / 4) j_flat) (4 * MA_u) (Nat.zero_le _)
            (fun t _ ht => by dsimp [capBlk]; rw [ite_eq_left (by omega)]), Nat.sub_zero]
          by_cases hm : (s_hi + 3) / 4 ≤ j_flat
          · rw [min_eq_left hm]
            have : s_hi ≤ ((s_hi + 3) / 4) * 4 := by omega
            calc s_hi * MA_u ≤ (((s_hi + 3) / 4) * 4) * MA_u := Nat.mul_le_mul_right MA_u this
              _ = (s_hi + 3) / 4 * (4 * MA_u) := by ring
          · rw [min_eq_right (by omega)]; omega
        · rw [hgen_eq, ite_eq_left (by simp [h1])]
      · rw [ite_eq_right h1] at hrem0 ⊢
        by_cases hLj : L ≤ j_flat
        · rw [ite_eq_left hLj] at hrem0 ⊢
          have hp10 : p1.1 = 0 := hrem0
          simp [hp10] at h1
        · rw [ite_eq_right hLj] at hrem0 ⊢
          have hstop_f : (p1.1 == 0 || decide (L ≤ j_flat)) = false := by simp [h1, hLj]
          have hgen5 : genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0 = p5 := by
            rw [hgen_eq, ite_eq_right (by simp [hstop_f])]
          rw [hgen5]
          by_cases h2 : (p2.1 == 0) = true
          · rw [ite_eq_left h2] at hrem0 ⊢
            have hp20 : p2.1 = 0 := beq_iff_eq.mp h2
            refine ⟨hb2.trans (hb3.trans hb4), by rw [hsum1]; omega, ?_⟩
            have hp3e : p3 = (0, p2.2) := by dsimp [p3]; rw [hp20, hzero_step]
            have hp4e : p4 = (0, p2.2) := by dsimp [p4]; rw [hp3e, hzero_step]
            have hp5e : p5 = (0, p2.2) := by dsimp [p5]; rw [hp4e, hzero_step]
            rw [hp5e]
          · rw [ite_eq_right h2] at hrem0 ⊢
            by_cases h3 : (p3.1 == 0) = true
            · rw [ite_eq_left h3] at hrem0 ⊢
              have hp30 : p3.1 = 0 := beq_iff_eq.mp h3
              refine ⟨hb3.trans hb4, by rw [hsum2, hsum1]; omega, ?_⟩
              have hp4e : p4 = (0, p3.2) := by dsimp [p4]; rw [hp30, hzero_step]
              have hp5e : p5 = (0, p3.2) := by dsimp [p5]; rw [hp4e, hzero_step]
              rw [hp5e]
            · rw [ite_eq_right h3] at hrem0 ⊢
              by_cases h4 : (p4.1 == 0) = true
              · rw [ite_eq_left h4] at hrem0 ⊢
                have hp40 : p4.1 = 0 := beq_iff_eq.mp h4
                refine ⟨hb4, by rw [hsum3, hsum2, hsum1]; omega, ?_⟩
                have hp5e : p5 = (0, p4.2) := by dsimp [p5]; rw [hp40, hzero_step]
                rw [hp5e]
              · rw [ite_eq_right h4] at hrem0 ⊢
                have hp50 : p5.1 = 0 := hrem0
                exact ⟨le_rfl, by rw [hsum4, hsum3, hsum2, hsum1]; omega, rfl⟩
    -- Note `s_hi = 0` gives `s_hi * M - X = 0` directly; if `L = 0` then `s_hi = 0`!
    by_cases hs0 : s_hi = 0
    · subst hs0
      have h0 : 0 * ctx.M - 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = 0 := by omega
      rw [h0, mul_zero, add_zero]
      exact Nat.mul_le_mul_right ctx.M (greedySq4M_blk_sound ctx hWlo_pos hWlo hM hh0 hhb hhj hht hsh)
    · have htrip1_pos : 1 ≤ trip.1 := by
        by_contra h0
        have ht0 : trip.1 = 0 := by omega
        have hcap0 := htrip_props.2.1
        rw [ht0, Finset.range_zero, Finset.sum_empty] at hcap0
        have : 0 < s_hi * MA_u := Nat.mul_pos (by omega) hMA_pos
        omega
      have hje_eq : je = trip.1 := by dsimp [je]; omega
      have hjeL : je ≤ L := hje_eq ▸ htrip_props.1
      have hje_cap : s_hi * MA_u ≤ ∑ t ∈ Finset.range je, capBlk t := hje_eq ▸ htrip_props.2.1
      -- Link `greedySq4M_blk` to `4 * r * r * MA_u - (genGreedyLoop ...).2`
      have hblk_eq : greedySq4M_blk MA_u W_lo B J T_b r s_hi =
          4 * r * r * MA_u - (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 := by
        unfold greedySq4M_blk
        dsimp only [L, W_h, j_flat, span, b1, b2, b3, p1, p2, p3, p4, p5]
        have hgen_eq2 : (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 =
            if p1.1 == 0 || L ≤ j_flat then p1.2 else p5.2 := by
          rw [htrip_props.2.2]
          dsimp only [trip] at hrem0 ⊢
          by_cases h1 : (p1.1 == 0) = true
          · simp [h1]
          · rw [ite_eq_right h1] at hrem0 ⊢
            by_cases hLj : L ≤ j_flat
            · rw [ite_eq_left hLj] at hrem0; exfalso; exact h1 (beq_iff_eq.mpr hrem0)
            · rw [ite_eq_right hLj] at hrem0 ⊢
              have hsf : (p1.1 == 0 || decide (L ≤ j_flat)) = false := by simp [h1, hLj]
              have hrhs : (if (p1.1 == 0 || decide (L ≤ j_flat)) = true then p1.2 else p5.2) = p5.2 :=
                ite_eq_right (by simp [hsf])
              rw [hrhs]
              have hzs : ∀ a b cap acc, greedyBlockStep r a b cap 0 acc = (0, acc) := fun _ _ _ _ => by unfold greedyBlockStep; simp
              by_cases h2 : (p2.1 == 0) = true
              · rw [ite_eq_left h2]
                have hp20 := beq_iff_eq.mp h2
                have hp3e : p3 = (0, p2.2) := by dsimp [p3]; rw [hp20, hzs]
                have hp4e : p4 = (0, p2.2) := by dsimp [p4]; rw [hp3e, hzs]
                have hp5e : p5 = (0, p2.2) := by dsimp [p5]; rw [hp4e, hzs]
                rw [hp5e]
              · rw [ite_eq_right h2]
                by_cases h3 : (p3.1 == 0) = true
                · rw [ite_eq_left h3]
                  have hp30 := beq_iff_eq.mp h3
                  have hp4e : p4 = (0, p3.2) := by dsimp [p4]; rw [hp30, hzs]
                  have hp5e : p5 = (0, p3.2) := by dsimp [p5]; rw [hp4e, hzs]
                  rw [hp5e]
                · rw [ite_eq_right h3]
                  by_cases h4 : (p4.1 == 0) = true
                  · rw [ite_eq_left h4]
                    have hp40 := beq_iff_eq.mp h4
                    have hp5e : p5 = (0, p4.2) := by dsimp [p5]; rw [hp40, hzs]
                    rw [hp5e]
                  · rw [ite_eq_right h4]
        rw [hgen_eq2]
        by_cases hstop : (p1.1 == 0 || decide (L ≤ j_flat)) = true
        · rw [ite_eq_left hstop, ite_eq_left hstop]
        · rw [ite_eq_right hstop, ite_eq_right hstop]
      -- Apply `greedy_weighted_sum_slope_le`!
      let W_fn : ℕ → ℕ := fun t => 2 * (r - (1 + t)) + 1
      let v_fn : ℕ → ℕ := fun t => 4 * MA_u * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
      have hv_le : ∀ t < L, v_fn t ≤ capBlk t * ctx.M := fun t _ => by
        have htm := ctx.tailMass_mul_le_tailCapU (j := 1 + t) (by omega) hWlo hM hh0 hhb hhj hht
        have hc_ge : 4 * tailCapU MA_u B J T_b (1 + t) ≤ capBlk t := by
          dsimp only [capBlk]
          split_ifs
          · exact Nat.mul_le_mul_left 4 (tailCapU_le_MA _ _ _ _ _)
          · exact Nat.mul_le_mul_left 4 (tailCapU_anti_v2 _ _ _ _ (by omega) (by omega))
          · exact Nat.mul_le_mul_left 4 (tailCapU_anti_v2 _ _ _ _ (by omega) (by omega))
          · exact Nat.mul_le_mul_left 4 (tailCapU_anti_v2 _ _ _ _ (by omega) (by omega))
          · exact Nat.mul_le_mul_left 4 (tailCapU_anti_v2 _ _ _ _ (by omega) (by omega))
        calc v_fn t = 4 * (ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) * MA_u) := by dsimp [v_fn]; ring
          _ ≤ 4 * (tailCapU MA_u B J T_b (1 + t) * ctx.M) := Nat.mul_le_mul_left 4 htm
          _ = (4 * tailCapU MA_u B J T_b (1 + t)) * ctx.M := by ring
          _ ≤ capBlk t * ctx.M := Nat.mul_le_mul_right ctx.M hc_ge
      have hx_sum : ∑ t ∈ Finset.range L, ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) =
          ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
        calc ∑ t ∈ Finset.range L, ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
            = ∑ t ∈ Finset.range L, ∑ i ∈ ctx.T, if 1 + t ≤ ctx.vP i h then ctx.w i else 0 :=
                Finset.sum_congr rfl fun t _ => by dsimp only [Subcase2bCtx.mass]; rw [Finset.sum_filter]
          _ = ∑ i ∈ ctx.T, ∑ t ∈ Finset.range L, if 1 + t ≤ ctx.vP i h then ctx.w i else 0 := Finset.sum_comm
          _ = ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i :=
              Finset.sum_congr rfl fun i hi => by
                have hv2j : ctx.vP i h ≤ 2 * J := (ctx.vP_le_two_j hi hh0).trans (by omega)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
                congr 1
                have hcard : (Finset.range L |>.filter fun t => 1 + t ≤ ctx.vP i h) =
                    Finset.range (min (ctx.vP i h) r) := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hcard, Finset.card_range]
      have hv_sum_eq : ∑ t ∈ Finset.range L, v_fn t =
          MA_u * (4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by
        dsimp only [v_fn]; rw [← Finset.mul_sum, hx_sum]; ring
      have hv_sum_le : ∑ t ∈ Finset.range L, v_fn t ≤ s_hi * MA_u * ctx.M := by
        rw [hv_sum_eq]
        calc MA_u * (4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)
            ≤ MA_u * (s_hi * ctx.M) := Nat.mul_le_mul_left MA_u hsh
          _ = s_hi * MA_u * ctx.M := by ring
      have hgs := greedy_weighted_sum_slope_le L W_fn capBlk v_fn (s_hi * MA_u) ctx.M je
        (fun a b hab _ => by dsimp [W_fn]; omega) (by omega) hjeL hje_cap hv_le hv_sum_le
      have hgen_alloc := genGreedyLoop_eq_greedyAlloc r capBlk (s_hi * MA_u) L 0 0
      simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, zero_add] at hgen_alloc
      rw [← hgen_alloc] at hgs
      -- Exact square-sum identity (from `greedySq4M_sound`)
      have hsq_id : ∀ k ≤ r, (r - k) ^ 2 + ∑ j ∈ Finset.Icc 1 k, (2 * (r - j) + 1) = r ^ 2 := by
        intro k hk; induction k with
        | zero => simp
        | succ m ih =>
          have hm : m ≤ r := by omega
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hih := ih hm; zify [hk, hm] at hih ⊢; linarith
      have htot_eq : (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) +
          ∑ t ∈ Finset.range L, W_fn t * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) = r ^ 2 * ctx.M := by
        have hsum_L : ∑ t ∈ Finset.range L, W_fn t * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) =
            ∑ i ∈ ctx.T, (∑ j ∈ Finset.Icc 1 (min (ctx.vP i h) r), (2 * (r - j) + 1)) * ctx.w i := by
          calc ∑ t ∈ Finset.range L, W_fn t * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)
              = ∑ t ∈ Finset.range L, ∑ i ∈ ctx.T,
                  if 1 + t ≤ ctx.vP i h then W_fn t * ctx.w i else 0 :=
                Finset.sum_congr rfl fun t _ => by
                  dsimp only [Subcase2bCtx.mass]; rw [Finset.sum_filter, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            _ = ∑ i ∈ ctx.T, ∑ t ∈ Finset.range L,
                  if 1 + t ≤ ctx.vP i h then W_fn t * ctx.w i else 0 := Finset.sum_comm
            _ = ∑ i ∈ ctx.T, (∑ j ∈ Finset.Icc 1 (min (ctx.vP i h) r), (2 * (r - j) + 1)) * ctx.w i :=
                Finset.sum_congr rfl fun i hi => by
                  have hv2j : ctx.vP i h ≤ 2 * J := (ctx.vP_le_two_j hi hh0).trans (by omega)
                  rw [Finset.sum_mul, ← Finset.sum_filter]
                  refine Finset.sum_bij (fun t _ => 1 + t) ?_ ?_ ?_ ?_
                  · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht; simp only [Finset.mem_Icc]; omega
                  · intro a _ b _ hab; omega
                  · intro j hj; simp only [Finset.mem_Icc] at hj
                    exact ⟨j - 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
                  · intro t _; rfl
        rw [hsum_L, ← Finset.sum_add_distrib]
        dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, hsq_id _ (min_le_right _ _)]
      have hWv_eq : ∑ t ∈ Finset.range L, W_fn t * v_fn t =
          4 * MA_u * ∑ t ∈ Finset.range L, W_fn t * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by dsimp [v_fn]; ring
      have hWje : W_fn (je - 1) = 2 * r + 1 - 2 * je := by dsimp [W_fn]; omega
      have hdiff_mul : s_hi * MA_u * ctx.M - ∑ t ∈ Finset.range L, v_fn t =
          MA_u * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by
        rw [hv_sum_eq, show s_hi * MA_u * ctx.M = MA_u * (s_hi * ctx.M) by ring, ← Nat.mul_sub]
      have hlin_le2 : (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 ≤ 4 * r * r * MA_u := by
        rw [htrip_props.2.2]; exact hlin_le_tot
      have hcore : greedySq4M_blk MA_u W_lo B J T_b r s_hi * ctx.M +
          (2 * r + 1 - 2 * je) * MA_u * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤
          4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
        rw [hblk_eq, Nat.sub_mul]
        rw [hWv_eq, hWje, hdiff_mul] at hgs
        have htot4 : 4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) +
            4 * MA_u * (∑ t ∈ Finset.range L, W_fn t * ctx.mass (ctx.T.filter fun i => 1 + t ≤ ctx.vP i h)) =
            4 * r * r * MA_u * ctx.M := by
          have := congrArg (fun x => 4 * MA_u * x) htot_eq
          linarith
        have h1 : (2 * r + 1 - 2 * je) * (MA_u * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) =
            (2 * r + 1 - 2 * je) * MA_u * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by ring
        have h2 : (genGreedyLoop r capBlk L 0 (s_hi * MA_u) 0).2 * ctx.M ≤ 4 * r * r * MA_u * ctx.M :=
          Nat.mul_le_mul_right ctx.M hlin_le2
        omega
      calc greedySq4M_blk MA_u W_lo B J T_b r s_hi * (480 * CAP_UNIT) * ctx.M +
            (2 * r + 1 - 2 * je) * MA_u * (480 * CAP_UNIT) *
              (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)
          = (480 * CAP_UNIT) * (greedySq4M_blk MA_u W_lo B J T_b r s_hi * ctx.M +
              (2 * r + 1 - 2 * je) * MA_u * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) := by ring
        _ ≤ (480 * CAP_UNIT) * (4 * MA_u * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) :=
            Nat.mul_le_mul_left _ hcore
        _ = 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * (MA_u * CAP_UNIT) := by ring
        _ ≤ 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) * ctx.M :=
            Nat.mul_le_mul_left _ hM

/-! ## Section 5b: `verifyFarkasWit24k`, `checkTag39_24k`, `checkTag35_24k` & Soundness -/

def slopeCoeffs (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 5, 9)
  | 1 => (1, 10, 18)
  | 2 => (1, 20, 35)
  | 3 => (2, 5, 10)
  | 4 => (1, 3, 18)
  | 5 => (1, 8, 5)
  | 6 => (1, 5, 0)
  | 7 => (1, 10, 0)
  | 8 => (1, 16, 0)
  | 9 => (1, 25, 0)
  | 10 => (1, 40, 0)
  | 11 => (1, 70, 0)
  | 12 => (1, 2, 0)
  | _ => (1, 0, 0)

theorem slopeCoeffs_eq (k b j t : ℕ) :
    let c := slopeCoeffs k
    c.1 * b + c.2.1 * j + c.2.2 * t = slopeVal k b j t := by
  match k with
  | 0 => simp [slopeCoeffs, slopeVal]
  | 1 => simp [slopeCoeffs, slopeVal]
  | 2 => simp [slopeCoeffs, slopeVal]
  | 3 => simp [slopeCoeffs, slopeVal]
  | 4 => simp [slopeCoeffs, slopeVal]
  | 5 => simp [slopeCoeffs, slopeVal]
  | 6 => simp [slopeCoeffs, slopeVal]
  | 7 => simp [slopeCoeffs, slopeVal]
  | 8 => simp [slopeCoeffs, slopeVal]
  | 9 => simp [slopeCoeffs, slopeVal]
  | 10 => simp [slopeCoeffs, slopeVal]
  | 11 => simp [slopeCoeffs, slopeVal]
  | 12 => simp [slopeCoeffs, slopeVal]
  | _ + 13 => simp [slopeCoeffs, slopeVal]

private theorem evalBALin_wG0_eq_v2 {g0 p : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j) (hp3t : 3 * p.t ≤ p.j) :
    B_A g0 (chShape p) g0 =
      evalBALin (baLinWeights (mkBAGram g0) g0.b g0.j g0.t) p.b p.j p.t := by
  have hcl : (⟨max g0.b g0.j, g0.j, min g0.t (g0.j / 3)⟩ : Shape) = g0 := by
    cases g0 with | mk b j t => dsimp only at hb ht hj ⊢; simp only [Shape.mk.injEq]; exact ⟨max_eq_left hb, trivial, min_eq_left (by omega)⟩
  rw [evalBALin_eq_B_A hb ht hj hp3t, hcl]

private theorem isRelPrime_of_irreducible_not_dvd_v2 {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Irreducible p) (hndiv : ¬ (p ∣ f)) : IsRelPrime p f := by
  intro d hdp hdf
  obtain ⟨c, hc⟩ := hdp
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso
    obtain ⟨u, rfl⟩ := hcu
    have hpd : p ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndiv (hpd.trans hdf)

private theorem exists_pow_mul_not_dvd_v2 {k : Type*} [Field k] {g0 : MvPolynomial (Fin 4) k}
    (hg0_t : 1 ≤ (shape4 g0).t) :
    ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 →
      ∃ e0 : ℕ, ∃ h_rest : MvPolynomial (Fin 4) k,
        h_rest ≠ 0 ∧ ¬ (g0 ∣ h_rest) ∧ f = g0 ^ e0 * h_rest := by
  intro f
  induction ht : (shape4 f).t using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro hf0
    by_cases hdvd : g0 ∣ f
    · obtain ⟨q, rfl⟩ := hdvd
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
      have hg0_ne : g0 ≠ 0 := left_ne_zero_of_mul hf0
      have hsm := shape4_mul_eq hg0_ne hq0
      have hqt : (shape4 q).t < n := by have := hsm.2.2; omega
      obtain ⟨e0, h_rest, hr0, hnd, hqeq⟩ := ih (shape4 q).t hqt q rfl hq0
      exact ⟨e0 + 1, h_rest, hr0, hnd, by rw [hqeq, pow_succ']; ring⟩
    · exact ⟨0, f, hf0, hdvd, by simp⟩

def verifyFarkasWit24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ)
    (strict : Bool) : Bool :=
  let Db := hb_hi - hb_lo
  let Dj := hj_hi - hj_lo
  let Dt := ht_hi - ht_lo
  let Ds := if 0 < as_ then s_hi - s_lo else 0
  let s_ref := if 0 < as_ then s_hi else s_lo
  let E4 := 4 * (EX_DEN + ex_num)
  let ls := if 0 < as_ then 1 else 0
  if lb_id == 0 then
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    let Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
    let baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
    let LA := s_ref * Cs - E4 * baseA
    if !(farkas4VerifyOne ab aj at_ as_ (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2) (ls * Cs) LA need Db Dj Dt Ds fk strict) then
      false
    else if hb_lo < hj_hi then
      let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
      let LB := s_ref * Cs - E4 * baseB
      farkas4VerifyOne ab aj at_ as_ 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2) (ls * Cs) LB need Db Dj Dt Ds fk strict
    else true
  else
    let fold := 15 ≤ lb_id
    let k := if fold then lb_id - 15 else lb_id - 1
    if 14 ≤ k then false
    else
      let ak := alpha_N[k]!
      if ak == 0 then false
      else
        let sk_g := slopeVal k b_lo j_lo t_lo
        let Cs := min ((EX_DEN + ex_num) * SCALE_A) (EX_DEN * ak * sk_g)
        let E4a := E4 * ak
        let sc := slopeCoeffs k
        if fold then
          if sc.2.2 == 0 then false
          else
            let nu := sc.2.2 / 3
            let sj' := sc.2.1 + nu
            let st' := sc.2.2 - 3 * nu
            let baseF := sc.1 * hb_lo + sj' * hj_lo + st' * ht_lo
            let LF := s_ref * Cs - E4a * baseF
            farkas4VerifyOne ab aj at_ as_ (E4a * sc.1) (E4a * sj') (E4a * st') (ls * Cs) LF need Db Dj Dt Ds fk strict
        else
          let baseK := sc.1 * hb_lo + sc.2.1 * hj_lo + sc.2.2 * ht_lo
          let LK := s_ref * Cs - E4a * baseK
          farkas4VerifyOne ab aj at_ as_ (E4a * sc.1) (E4a * sc.2.1) (E4a * sc.2.2) (ls * Cs) LK need Db Dj Dt Ds fk strict

theorem verifyFarkasWit24k_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ}
    {strict : Bool}
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    (hs_lo : s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i))
    (hs_hi : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M)
    (hhb1 : hb_lo ≤ (shape4 h).b) (hhb2 : (shape4 h).b ≤ hb_hi)
    (hhj1 : hj_lo ≤ (shape4 h).j) (hhj2 : (shape4 h).j ≤ hj_hi)
    (hht1 : ht_lo ≤ (shape4 h).t) (hht2 : (shape4 h).t ≤ ht_hi) (hht4320 : (shape4 h).t ≤ 4320)
    (hchk : verifyFarkasWit24k b_lo j_lo t_lo (capW8000 W_lo) ex_num
      (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
        (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
      alpha_N s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk strict = true) :
    let db := (shape4 h).b - hb_lo
    let dj := (shape4 h).j - hj_lo
    let dt := (shape4 h).t - ht_lo
    let ds_M := if 0 < as_ then s_hi * ctx.M - 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) else 0
    if strict then need * ctx.M < ab * (db * ctx.M) + aj * (dj * ctx.M) + at_ * (dt * ctx.M) + as_ * ds_M
    else need * ctx.M ≤ ab * (db * ctx.M) + aj * (dj * ctx.M) + at_ * (dt * ctx.M) + as_ * ds_M := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set wG0 := baLinWeights G g0B.b g0B.j g0B.t
  set Xsum := 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)
  set db := (shape4 h).b - hb_lo; set dj := (shape4 h).j - hj_lo; set dt := (shape4 h).t - ht_lo
  set ds_M := if 0 < as_ then s_hi * ctx.M - Xsum else 0
  set E4 := 4 * (EX_DEN + ex_num)
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide); omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  have hdb : db ≤ hb_hi - hb_lo := by omega
  have hdj : dj ≤ hj_hi - hj_lo := by omega
  have hdt : dt ≤ ht_hi - ht_lo := by omega
  have hds : ds_M ≤ (if 0 < as_ then s_hi - s_lo else 0) * ctx.M := by
    dsimp only [ds_M]; split_ifs with has
    · rw [Nat.sub_mul]; omega
    · simp
  -- Factor `h = g0 ^ e0 * h_rest` once for both `lb_id == 0` and `lb_id > 0`!
  obtain ⟨e0, h_rest, hr0, hndiv, hheq⟩ := exists_pow_mul_not_dvd_v2 (ht_lo_pos.trans htlo) h hh0
  have hsm := shape4_mul_eq (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0
  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e0
  have hhb_eq : (shape4 h).b = e0 * (shape4 ctx.g0).b + (shape4 h_rest).b := by rw [hheq, hsm.1, hsp.1]
  have hhj_eq : (shape4 h).j = e0 * (shape4 ctx.g0).j + (shape4 h_rest).j := by rw [hheq, hsm.2.1, hsp.2.1]
  have hht_eq : (shape4 h).t = e0 * (shape4 ctx.g0).t + (shape4 h_rest).t := by rw [hheq, hsm.2.2, hsp.2.2]
  have hsum_split : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤
      e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) + ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hvh : ctx.vP i h = e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
      rw [hheq, ctx.vP_mul i hi _ _ (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e0]
    have hle : min (ctx.vP i h) r ≤ e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by rw [← hvh]; exact min_le_left _ _
    calc min (ctx.vP i h) r * ctx.w i ≤ (e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest) * ctx.w i := Nat.mul_le_mul_right _ hle
      _ = e0 * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i h_rest * ctx.w i := by ring
  have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
    have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
        ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
      dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
      zify [hg1]; ring
    rw [hdecomp, mul_add]
    calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
        ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
      _ = (EX_DEN + ex_num) * ctx.M := by ring
  have hsref_X : ∀ Cs, (if 0 < as_ then s_hi else s_lo) * Cs * ctx.M ≤
      Xsum * Cs + (if 0 < as_ then 1 else 0) * Cs * ds_M := fun Cs => by
    dsimp only [ds_M]; split_ifs with has
    · have : s_hi * Cs * ctx.M = Xsum * Cs + Cs * (s_hi * ctx.M - Xsum) := by
        rw [Nat.mul_sub]; have : Xsum * Cs ≤ s_hi * Cs * ctx.M := by
          calc Xsum * Cs ≤ (s_hi * ctx.M) * Cs := Nat.mul_le_mul_right Cs hs_hi
            _ = s_hi * Cs * ctx.M := by ring
        have : Cs * (s_hi * ctx.M) = s_hi * Cs * ctx.M := by ring
        have : Cs * Xsum = Xsum * Cs := by ring
        omega
      rw [one_mul]; exact this.le
    · rw [zero_mul, zero_mul, add_zero]
      calc s_lo * Cs * ctx.M = (s_lo * ctx.M) * Cs := by ring
        _ ≤ Xsum * Cs := Nat.mul_le_mul_right Cs hs_lo
  unfold verifyFarkasWit24k at hchk
  dsimp only at hchk
  by_cases hlb0 : (lb_id == 0) = true
  · rw [ite_eq_left hlb0] at hchk
    set MA1920 := 1920 * MA_u * CAP_UNIT
    set wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    set Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
    -- Prove `Xsum * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M`
    have hX_Cs : Xsum * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M := by
      have heval_split : e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
          evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t := by
        unfold evalBALin
        have hmax_le : e0 * min b_lo j_lo + max (shape4 h_rest).b (shape4 h_rest).j ≤ max (shape4 h).b (shape4 h).j := by
          rw [hhb_eq, hhj_eq]
          have h1 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).b := Nat.mul_le_mul_left e0 ((min_le_left _ _).trans hblo)
          have h2 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).j := Nat.mul_le_mul_left e0 ((min_le_right _ _).trans hjlo)
          omega
        have h1 := Nat.mul_le_mul_left wG0.1 hmax_le
        have h2 : wG0.2.1 * (e0 * j_lo + (shape4 h_rest).j) ≤ wG0.2.1 * (shape4 h).j := by
          rw [hhj_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 hjlo) _)
        have h3 : wG0.2.2 * (e0 * t_lo + (shape4 h_rest).t) ≤ wG0.2.2 * (shape4 h).t := by
          rw [hht_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 htlo) _)
        dsimp only [wg0_g]; linarith
      have hrest_ba : 1920 * (∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) ≤
          evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t := by
        have hrel := isRelPrime_of_irreducible_not_dvd_v2 ctx.hg0_irred hndiv
        have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
          hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 h_rest ctx.hg0_irred.ne_zero hr0 hrel
        have hsum_le : ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i ≤
            ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
          Finset.sum_le_sum fun i hi => by
            have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
            calc ctx.vP i h_rest * ctx.w i = 1 * ctx.vP i h_rest * ctx.w i := by ring
              _ ≤ ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 h_rest)) ≤ B_A g0B (chShape (shape4 h_rest)) g0B := by
          rw [B_A_symm]
          exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
        have h2 := evalBALin_wG0_eq_v2 hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j h_rest)
        exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans (h1.trans h2.le))
      have hCs1 : Cs ≤ (EX_DEN + ex_num) * (1920 * ctx.M) :=
        (min_le_left _ _).trans (Nat.mul_le_mul_left _ (by
          calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
            _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM))
      have hCs2 : Cs ≤ EX_DEN * wg0_g := min_le_right _ _
      have hmul : (1920 * EX_DEN) * (Xsum * Cs) ≤
          (1920 * EX_DEN) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M) := by
        calc (1920 * EX_DEN) * (Xsum * Cs)
            = 1920 * EX_DEN * Cs * (4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by dsimp [Xsum]; ring
          _ ≤ 1920 * EX_DEN * Cs * (4 * (e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsum_split)
          _ = 4 * e0 * (1920 * Cs) * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
              4 * EX_DEN * Cs * (1920 * ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) := by ring
          _ ≤ 4 * e0 * (1920 * (EX_DEN * wg0_g)) * ((EX_DEN + ex_num) * ctx.M) +
              4 * EX_DEN * ((EX_DEN + ex_num) * (1920 * ctx.M)) *
                evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t :=
              Nat.add_le_add
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hCs2)) hg0_sum)
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCs1) hrest_ba)
          _ = (1920 * EX_DEN) * (E4 * (e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t) * ctx.M) := by
              dsimp [E4]; ring
          _ ≤ (1920 * EX_DEN) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E4 heval_split))
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    set baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
    set LA := (if 0 < as_ then s_hi else s_lo) * Cs - E4 * baseA
    have hchkA : farkas4VerifyOne ab aj at_ as_ (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
        ((if 0 < as_ then 1 else 0) * Cs) LA need (hb_hi - hb_lo) (hj_hi - hj_lo) (ht_hi - ht_lo)
        (if 0 < as_ then s_hi - s_lo else 0) fk strict = true := by
      cases hc : farkas4VerifyOne ab aj at_ as_ (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
          ((if 0 < as_ then 1 else 0) * Cs) LA need (hb_hi - hb_lo) (hj_hi - hj_lo) (ht_hi - ht_lo)
          (if 0 < as_ then s_hi - s_lo else 0) fk strict
      · rw [hc] at hchk; simp at hchk
      · rfl
    by_cases hbj : (shape4 h).j ≤ (shape4 h).b
    · have hev : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
          baseA + wG0.1 * db + wG0.2.1 * dj + wG0.2.2 * dt := by
        unfold evalBALin; rw [max_eq_left hbj]
        dsimp only [baseA, db, dj, dt]; zify [hhb1, hhj1, hht1]; ring
      have hlin : LA * ctx.M ≤ (E4 * wG0.1) * (db * ctx.M) + (E4 * wG0.2.1) * (dj * ctx.M) +
          (E4 * wG0.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
        have hs1 := hsref_X Cs
        have htot : (if 0 < as_ then s_hi else s_lo) * Cs * ctx.M ≤
            E4 * baseA * ctx.M + (E4 * wG0.1) * (db * ctx.M) + (E4 * wG0.2.1) * (dj * ctx.M) +
              (E4 * wG0.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
          have : E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M =
              E4 * baseA * ctx.M + (E4 * wG0.1) * (db * ctx.M) + (E4 * wG0.2.1) * (dj * ctx.M) +
                (E4 * wG0.2.2) * (dt * ctx.M) := by rw [hev]; ring
          linarith
        dsimp only [LA]; rw [Nat.sub_mul]; omega
      exact farkas4VerifyOne_sound_scaled hM_pos hdb hdj hdt hds hlin hchkA
    · have hblj : hb_lo < hj_hi := by omega
      rw [hchkA] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hblj] at hchk
      set baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
      set LB := (if 0 < as_ then s_hi else s_lo) * Cs - E4 * baseB
      have hev : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
          baseB + (wG0.1 + wG0.2.1) * dj + wG0.2.2 * dt := by
        unfold evalBALin; rw [max_eq_right (by omega)]
        dsimp only [baseB, dj, dt]; zify [hhj1, hht1]; ring
      have hlin : LB * ctx.M ≤ 0 * (db * ctx.M) + (E4 * (wG0.1 + wG0.2.1)) * (dj * ctx.M) +
          (E4 * wG0.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
        have hs1 := hsref_X Cs
        have htot : (if 0 < as_ then s_hi else s_lo) * Cs * ctx.M ≤
            E4 * baseB * ctx.M + 0 * (db * ctx.M) + (E4 * (wG0.1 + wG0.2.1)) * (dj * ctx.M) +
              (E4 * wG0.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
          have : E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M =
              E4 * baseB * ctx.M + 0 * (db * ctx.M) + (E4 * (wG0.1 + wG0.2.1)) * (dj * ctx.M) +
                (E4 * wG0.2.2) * (dt * ctx.M) := by rw [hev]; ring
          linarith
        dsimp only [LB]; rw [Nat.sub_mul]; omega
      exact farkas4VerifyOne_sound_scaled hM_pos hdb hdj hdt hds hlin hchk
  · rw [ite_eq_right hlb0] at hchk
    set fold := 15 ≤ lb_id
    set kIdx := if fold then lb_id - 15 else lb_id - 1
    by_cases hk14 : 14 ≤ kIdx
    · rw [ite_eq_left hk14] at hchk; simp at hchk
    · rw [ite_eq_right hk14] at hchk
      set ak := alpha_N[kIdx]!
      by_cases hak0 : (ak == 0) = true
      · rw [ite_eq_left hak0] at hchk; simp at hchk
      · rw [ite_eq_right hak0] at hchk
        set sk_g := slopeVal kIdx b_lo j_lo t_lo
        set Cs := min ((EX_DEN + ex_num) * SCALE_A) (EX_DEN * ak * sk_g)
        set E4a := E4 * ak
        set sc := slopeCoeffs kIdx
        -- Prove `Xsum * Cs ≤ E4a * slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M`
        have hX_Cs : Xsum * Cs ≤ E4a * slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M := by
          have hrest_sl : SCALE_A * (∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) ≤
              ak * slopeVal kIdx (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t * ctx.M :=
            halpha h_rest hr0 hndiv (by omega) kIdx (by omega)
          have hsk_split : e0 * sk_g + slopeVal kIdx (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
              slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t := by
            rw [hhb_eq, hhj_eq, hht_eq, slopeVal_add, slopeVal_mul]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left e0 (by
              dsimp only [sk_g]; rw [← slopeCoeffs_eq, ← slopeCoeffs_eq]
              exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hblo)
                (Nat.mul_le_mul_left _ hjlo)) (Nat.mul_le_mul_left _ htlo))) _
          have hCs1 : Cs ≤ (EX_DEN + ex_num) * SCALE_A := min_le_left _ _
          have hCs2 : Cs ≤ EX_DEN * ak * sk_g := min_le_right _ _
          have hmul : (SCALE_A * EX_DEN) * (Xsum * Cs) ≤
              (SCALE_A * EX_DEN) * (E4a * slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M) := by
            calc (SCALE_A * EX_DEN) * (Xsum * Cs)
                = SCALE_A * EX_DEN * Cs * (4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by dsimp [Xsum]; ring
              _ ≤ SCALE_A * EX_DEN * Cs * (4 * (e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                    ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsum_split)
              _ = 4 * e0 * (SCALE_A * Cs) * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                  4 * EX_DEN * Cs * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) := by ring
              _ ≤ 4 * e0 * (SCALE_A * (EX_DEN * ak * sk_g)) * ((EX_DEN + ex_num) * ctx.M) +
                  4 * EX_DEN * ((EX_DEN + ex_num) * SCALE_A) *
                    (ak * slopeVal kIdx (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t * ctx.M) :=
                  Nat.add_le_add
                    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left SCALE_A hCs2)) hg0_sum)
                    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCs1) hrest_sl)
              _ = (SCALE_A * EX_DEN) * (E4a * (e0 * sk_g + slopeVal kIdx (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t) * ctx.M) := by
                  dsimp [E4a, E4]; ring
              _ ≤ (SCALE_A * EX_DEN) * (E4a * slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E4a hsk_split))
          exact Nat.le_of_mul_le_mul_left hmul (by decide)
        by_cases hfold : fold
        · rw [ite_eq_left hfold] at hchk
          by_cases hst0 : (sc.2.2 == 0) = true
          · rw [ite_eq_left hst0] at hchk; simp at hchk
          · rw [ite_eq_right hst0] at hchk
            set nu := sc.2.2 / 3
            set sj' := sc.2.1 + nu
            set st' := sc.2.2 - 3 * nu
            set baseF := sc.1 * hb_lo + sj' * hj_lo + st' * ht_lo
            set LF := (if 0 < as_ then s_hi else s_lo) * Cs - E4a * baseF
            have h3t : 3 * (shape4 h).t ≤ (shape4 h).j := shape4_three_t_le_j h
            have hfold_le : slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t ≤
                baseF + sc.1 * db + sj' * dj + st' * dt := by
              rw [← slopeCoeffs_eq]
              have hst_eq : sc.2.2 = st' + 3 * nu := by dsimp [st', nu]; omega
              have h1 : sc.1 * (shape4 h).b + sc.2.1 * (shape4 h).j + sc.2.2 * (shape4 h).t ≤
                  sc.1 * (shape4 h).b + sj' * (shape4 h).j + st' * (shape4 h).t := by
                dsimp only [sj']; rw [hst_eq]
                have := Nat.mul_le_mul_left nu h3t
                linarith
              have h2 : sc.1 * (shape4 h).b + sj' * (shape4 h).j + st' * (shape4 h).t =
                  baseF + sc.1 * db + sj' * dj + st' * dt := by
                dsimp only [baseF, db, dj, dt]; zify [hhb1, hhj1, hht1]; ring
              exact h1.trans h2.le
            have hlin : LF * ctx.M ≤ (E4a * sc.1) * (db * ctx.M) + (E4a * sj') * (dj * ctx.M) +
                (E4a * st') * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
              have hs1 := hsref_X Cs
              have htot : (if 0 < as_ then s_hi else s_lo) * Cs * ctx.M ≤
                  E4a * baseF * ctx.M + (E4a * sc.1) * (db * ctx.M) + (E4a * sj') * (dj * ctx.M) +
                    (E4a * st') * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
                have hmul := Nat.mul_le_mul_right ctx.M (Nat.mul_le_mul_left E4a hfold_le)
                have : E4a * (baseF + sc.1 * db + sj' * dj + st' * dt) * ctx.M =
                    E4a * baseF * ctx.M + (E4a * sc.1) * (db * ctx.M) + (E4a * sj') * (dj * ctx.M) +
                      (E4a * st') * (dt * ctx.M) := by ring
                linarith
              dsimp only [LF]; rw [Nat.sub_mul]; omega
            exact farkas4VerifyOne_sound_scaled hM_pos hdb hdj hdt hds hlin hchk
        · rw [ite_eq_right hfold] at hchk
          set baseK := sc.1 * hb_lo + sc.2.1 * hj_lo + sc.2.2 * ht_lo
          set LK := (if 0 < as_ then s_hi else s_lo) * Cs - E4a * baseK
          have hsk_eq : slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t =
              baseK + sc.1 * db + sc.2.1 * dj + sc.2.2 * dt := by
            rw [← slopeCoeffs_eq]; dsimp only [baseK, db, dj, dt]; zify [hhb1, hhj1, hht1]; ring
          have hlin : LK * ctx.M ≤ (E4a * sc.1) * (db * ctx.M) + (E4a * sc.2.1) * (dj * ctx.M) +
              (E4a * sc.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
            have hs1 := hsref_X Cs
            have htot : (if 0 < as_ then s_hi else s_lo) * Cs * ctx.M ≤
                E4a * baseK * ctx.M + (E4a * sc.1) * (db * ctx.M) + (E4a * sc.2.1) * (dj * ctx.M) +
                  (E4a * sc.2.2) * (dt * ctx.M) + ((if 0 < as_ then 1 else 0) * Cs) * ds_M := by
              have : E4a * slopeVal kIdx (shape4 h).b (shape4 h).j (shape4 h).t * ctx.M =
                  E4a * baseK * ctx.M + (E4a * sc.1) * (db * ctx.M) + (E4a * sc.2.1) * (dj * ctx.M) +
                    (E4a * sc.2.2) * (dt * ctx.M) := by rw [hsk_eq]; ring
              linarith
            dsimp only [LK]; rw [Nat.sub_mul]; omega
          exact farkas4VerifyOne_sound_scaled hM_pos hdb hdj hdt hds hlin hchk

def computeWf1ForM (W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m : ℕ) : ℕ :=
  let Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
  if m == 255 then W_r_need - Wh_hi
  else if m < r then
    let wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
    let wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
    let wt := min wt1 wt2
    if wt < MA_u then
      let cw_tm := capInv8000 (MA_u - wt)
      let r_tm := r - m
      if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2
    else 0
  else 0

def checkTag39_24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 w : ℕ) : Bool :=
  if s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
     hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then false
  else
    let B0 := B2b - hb_lo; let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
    let B1 := B2b - hb_hi; let J1 := B2j - hj_hi
    let t_cut := (w >>> 6) &&& 8191
    let j_cut := (w >>> 19) &&& 16383
    let b_cut := (w >>> 33) &&& 32767
    let lb1 := (w >>> 48) &&& 31
    let fk1 := (w >>> 53) &&& 3
    let lb2 := (w >>> 55) &&& 31
    let fk2 := (w >>> 60) &&& 3
    if B0 < b_cut || J0 < j_cut || T0 < t_cut || j_cut < 3 * t_cut || B1 < J0 || J1 < 3 * T0 then false
    else
      let sq_hi := greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let sq_sl := greedySSlope24k MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let lim_hi := sq_hi * (480 * CAP_UNIT)
      let c_s_bez := sq_sl * (480 * CAP_UNIT)
      let p := baLinWeights G b_cut j_cut t_cut
      let ba0 := evalBALin p B0 J0 T0
      let ok2 :=
        if ba0 < lim_hi then true
        else if lb2 == 31 then false
        else verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2 fk2 true
      if !ok2 then false
      else
        let lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
        if c0 ≤ lb_x + (dim2 - 1) then true
        else if lb1 == 31 then false
        else
          let need1 := c0 - lb_x - (dim2 - 1)
          let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 0 need1 lb1 fk1 false

def checkTag35_24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 w : ℕ) : Bool :=
  if s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
     hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then false
  else
    let B0 := B2b - hb_lo; let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
    let t_cut := (w >>> 6) &&& 8191
    let j_cut := (w >>> 19) &&& 16383
    let b_cut := (w >>> 33) &&& 32767
    let lb1 := (w >>> 48) &&& 31
    let fk1 := (w >>> 53) &&& 3
    let m_wf1 := (w >>> 55) &&& 255
    if B0 < b_cut || J0 < j_cut || T0 < t_cut || j_cut < 3 * t_cut then false
    else
      let wf1 := computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
      if wf1 ≤ b_cut + 5 * j_cut + 9 * t_cut then false
      else
        let lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
        if c0 ≤ lb_x + (dim2 - 1) then true
        else if lb1 == 31 then false
        else
          let need1 := c0 - lb_x - (dim2 - 1)
          let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 0 need1 lb1 fk1 false

/-! ## Section 6: Fast V2 Stream & Function-Table Verifier + Full Soundness -/

def p16Pair : ℕ → ℕ × ℕ
  | 0  => (10, 12) | 1  => (9, 12) | 2  => (8, 12) | 3  => (6, 12)
  | 4  => (4, 12)  | 5  => (2, 12) | 6  => (0, 12) | 7  => (10, 11)
  | 8  => (8, 11)  | 9  => (6, 11) | 10 => (10, 10) | 11 => (8, 10)
  | 12 => (6, 10)  | 13 => (4, 10) | 14 => (8, 8)   | _  => (4, 8)

def expandTag36 (rb rj rt w : ℕ) : ℕ :=
  let pi := (w >>> 6) &&& 15
  let lb1 := (w >>> 10) &&& 31
  let fk1 := (w >>> 15) &&& 3
  let lb2 := (w >>> 17) &&& 31
  let fk2 := (w >>> 22) &&& 3
  let bmode := (w >>> 24) &&& 1
  let bval := (w >>> 25) &&& 32767
  let (pt, pj) := p16Pair pi
  let t_cut := rt * pt / 10
  let j_cut := 3 * t_cut + (rj - 3 * t_cut) * pj / 12
  let b_cut := if bmode == 0 then rb * bval / 256 else bval
  39 ||| ((t_cut &&& 8191) <<< 6) ||| ((j_cut &&& 16383) <<< 19) ||| ((b_cut &&& 32767) <<< 33) |||
    (lb1 <<< 48) ||| (fk1 <<< 53) ||| (lb2 <<< 55) ||| (fk2 <<< 60)

def expandTag37 (MA_u W_r_need r s_hi hb_hi hj_hi ht_hi rb rj rt w : ℕ) : ℕ :=
  let pi := (w >>> 6) &&& 15
  let lb1 := (w >>> 10) &&& 31
  let fk1 := (w >>> 15) &&& 3
  let m_wf1 := (w >>> 17) &&& 255
  let (pt, pj) := p16Pair pi
  let t_cut := rt * pt / 10
  let j_cut := 3 * t_cut + (rj - 3 * t_cut) * pj / 12
  let wf1 := computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
  let b_cut := if wf1 ≤ 5 * j_cut + 9 * t_cut then rb + 1 else min rb (wf1 - 1 - 5 * j_cut - 9 * t_cut)
  35 ||| ((t_cut &&& 8191) <<< 6) ||| ((j_cut &&& 16383) <<< 19) ||| ((b_cut &&& 32767) <<< 33) |||
    (lb1 <<< 48) ||| (fk1 <<< 53) ||| (m_wf1 <<< 55)

def checkTag31V2 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t _s_lo s_hi hb_lo hj_lo ht_lo rc w : ℕ) : Bool :=
  let rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
  let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
  let bs := (w >>> 33) &&& 32767
  let js := (w >>> 19) &&& 16383
  let ts := (w >>> 6) &&& 8191
  if rb < bs || rj < js || rt < ts then false
  else if rc < dim2 then true
  else
    let need := rc - dim2 + 1
    if ambLbFast24k bs js ts < need then false
    else 0 < rem_s && !(canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r)

def checkHStream24kV2 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, w :: rest =>
    let tag := w &&& 63
    if tag == 0 || tag == 40 then
      let sm := if tag == 40 then (s_lo + s_hi) / 2 else w >>> 6
      if sm == 0 then
        if s_lo == 0 && 1 < s_hi && hj_lo == 0 then
          match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 0 B2b 0 B2j 0 B2t fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi fuel rest1
        else if s_lo == 0 && 1 < s_hi then
          match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
        else none
      else if s_lo < sm && sm < s_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 1 || tag == 41 then
      let bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
      if hb_lo ≤ bm && bm < hb_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 2 || tag == 42 then
      let jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
      if hj_lo ≤ jm && jm < hj_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 3 || tag == 43 then
      let tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
      if ht_lo ≤ tm && tm < ht_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi fuel rest1
      else none
    else if tag == 11 then
      if 0 < s_lo && !(canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r) then
        some rest
      else none
    else if tag == 31 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      if checkTag31V2 b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo rc w then
        some rest
      else none
    else if tag == 39 || tag == 36 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      let w39 := if tag == 36 then expandTag36 rb rj rt w else w
      if checkTag39_24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 B2b B2j B2t
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w39 then
        some rest
      else none
    else if tag == 35 || tag == 37 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      let w35 := if tag == 37 then expandTag37 MA_u W_r_need r s_hi hb_hi hj_hi ht_hi rb rj rt w else w
      if checkTag35_24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w35 then
        some rest
      else none
    else
      match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] with
      | some [] => some rest
      | _ => none

private theorem exists_q1_in_cut_box {k : Type*} [Field k]
    {B2b B2j B2t hb_lo hb hb_hi hj_lo hj hj_hi ht_lo ht ht_hi b_cut j_cut t_cut dim2 : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (hhb1 : hb_lo ≤ hb) (hhb2 : hb ≤ hb_hi) (hhb3 : hb_hi ≤ B2b)
    (hhj1 : hj_lo ≤ hj) (hhj2 : hj ≤ hj_hi) (hhj3 : hj_hi ≤ B2j)
    (hht1 : ht_lo ≤ ht) (hht2 : ht ≤ ht_hi) (hht3 : ht_hi ≤ B2t)
    (hbc : b_cut ≤ B2b - hb_lo) (hjc : j_cut ≤ B2j - hj_lo) (htc : t_cut ≤ B2t - ht_lo)
    (hdim2 : 1 ≤ dim2)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_le : U ≤ jetSubmoduleShift24k k (B2b - hb) (B2j - hj) (B2t - ht) hb)
    (hstrip :
      let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
      ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo ≤
        ambLbFast24k_shift b_cut j_cut t_cut hb_lo + (dim2 - 1) +
          sl.1 * (hb - hb_lo) + sl.2.1 * (hj - hj_lo) + sl.2.2 * (ht - ht_lo)) :
    ∃ q1 ∈ U, q1 ≠ 0 ∧ (shape4 q1).b ≤ b_cut ∧ (shape4 q1).j ≤ j_cut ∧ (shape4 q1).t ≤ t_cut := by
  set Sh := (jetExponentsShift24000_finite (B2b - hb) (B2j - hj) (B2t - ht) hb).toFinset
  set Sh_out := Sh.filter fun m => !(m.weight gradeWeight ≤ b_cut && m.weight oldWeight ≤ j_cut && m 3 ≤ t_cut)
  set Sh_in := Sh.filter fun m => (m.weight gradeWeight ≤ b_cut && m.weight oldWeight ≤ j_cut && m 3 ≤ t_cut)
  have hcut := card_jetExponentsShift24000_sub_cut_strips_le
    hB2b hB2j hB2t hhb1 hhb2 hhb3 hhj1 hhj2 hhj3 hht1 hht2 hht3 hbc hjc htc
  have hlb := ambLbFast24k_shift_le b_cut j_cut t_cut hb_lo
  have hShout_lt : Sh_out.card < dim2 := by
    dsimp only at hcut hstrip
    change Sh_out.card + ambCount24000 b_cut j_cut t_cut +
        (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1 * (hb - hb_lo) +
        (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1 * (hj - hj_lo) +
        (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2 * (ht - ht_lo) ≤
        ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo at hcut
    omega
  have hSh_eq : jetExponentsShift24000 (B2b - hb) (B2j - hj) (B2t - ht) hb = (Sh : Set JetExp) := by
    ext m; simp [Sh]
  set V_in : Submodule k (MvPolynomial (Fin 4) k) := MvPolynomial.restrictSupport k (Sh_in : Set JetExp)
  have hVin_le : V_in ≤ jetSubmoduleShift24k k (B2b - hb) (B2j - hj) (B2t - ht) hb := by
    intro f hf; unfold jetSubmoduleShift24k; rw [MvPolynomial.mem_restrictSupport_iff] at hf ⊢
    intro m hm; have := hf hm; simp only [Finset.mem_coe, Sh_in, Finset.mem_filter, Sh, Set.Finite.mem_toFinset] at this
    exact this.1
  have : Module.Finite k (jetSubmoduleShift24k k (B2b - hb) (B2j - hj) (B2t - ht) hb) :=
    jetSubmoduleShift24k_finite _ _ _ _
  have hgr := grassmann_inf_finrank hU_le hVin_le
  have hfin_Sh : Module.finrank k (jetSubmoduleShift24k k (B2b - hb) (B2j - hj) (B2t - ht) hb) = Sh.card := by
    unfold jetSubmoduleShift24k; rw [hSh_eq, MvPolynomial.finrank_restrictSupport_finset]
  have hfin_Vin : Module.finrank k V_in = Sh_in.card := by
    unfold V_in; rw [MvPolynomial.finrank_restrictSupport_finset]
  have hpart : Sh_in.card + Sh_out.card = Sh.card := by
    have hd : Disjoint Sh_in Sh_out := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have ha := (Finset.mem_filter.mp h1).2
      have hb' := (Finset.mem_filter.mp h2).2
      simp [ha] at hb'
    have hu : Sh_in ∪ Sh_out = Sh := by
      ext m; simp only [Finset.mem_union, Sh_in, Sh_out, Finset.mem_filter]
      by_cases h : (m.weight gradeWeight ≤ b_cut && m.weight oldWeight ≤ j_cut && m 3 ≤ t_cut) = true
      · simp [h]
      · simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  rw [hfin_Sh, hfin_Vin] at hgr
  have hinf_pos : 0 < Module.finrank k ↥(U ⊓ V_in) := by omega
  have hne_bot : U ⊓ V_in ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨q1, ⟨hq1U, hq1V⟩, hq10⟩ : ∃ q1 ∈ U ⊓ V_in, q1 ≠ 0 := by
    by_contra hno; push Not at hno; exact hne_bot (eq_bot_iff.mpr hno)
  have hq1_supp : ∀ m ∈ q1.support, m.weight gradeWeight ≤ b_cut ∧ m.weight oldWeight ≤ j_cut ∧ m 3 ≤ t_cut := by
    intro m hm
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hq1V hm)
    simp only [Finset.mem_coe, Sh_in, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2.1.1, this.2.1.2, this.2.2⟩
  refine ⟨q1, hq1U, hq10, ?_, ?_, ?_⟩
  · simp only [shape4, MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hg : (m.sum fun _ e => e) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    rw [hg]; exact (hq1_supp m hm).1
  · simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
    rw [ho]; exact (hq1_supp m hm).2.1
  · simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (hq1_supp m hm).2.2

private theorem computeWf1ForM_le_linWeight {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {W_lo r s_hi hb_hi hj_hi ht_hi m : ℕ}
    (hWlo_pos : 1 ≤ W_lo) (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (_hr2 : 2 ≤ r)
    {h q1 : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0) (hq10 : q1 ≠ 0)
    (hhb_hi : (shape4 h).b ≤ hb_hi) (hhj_hi : (shape4 h).j ≤ hj_hi) (hht_hi : (shape4 h).t ≤ ht_hi)
    (hs_hi : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M)
    (hhq_sym : h * q1 ∈ symPowSubmodule ctx.T ctx.P ctx.hP r) :
    computeWf1ForM ((r * W_lo + 1) / 2) (capW8000 W_lo) r s_hi hb_hi hj_hi ht_hi m ≤
      linWeight 1 5 9 (shape4 q1) := by
  set MA_u := capW8000 W_lo
  set Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hq_vP : ∀ i ∈ ctx.T, r - min (ctx.vP i h) r ≤ ctx.vP i q1 := fun i hi => by
    have hhq0 : h * q1 ≠ 0 := mul_ne_zero hh0 hq10
    have hge := ctx.vP_ge_of_mem_symPow i hi r (h * q1) hhq0 (hhq_sym i hi)
    rw [ctx.vP_mul i hi h q1 hh0 hq10] at hge; omega
  unfold computeWf1ForM
  by_cases hm255 : (m == 255) = true
  · rw [ite_eq_left hm255]
    have hhq0 : h * q1 ≠ 0 := mul_ne_zero hh0 hq10
    have hr7 := ctx.vP_r7_W_subset Finset.Subset.rfl hhq0 (j := r) (C_W' := W_lo)
      (fun i hi => ctx.vP_ge_of_mem_symPow i hi r (h * q1) hhq0 (hhq_sym i hi))
      (fun g hg0 hall => hWlo.trans (ctx.hg0_min g hg0 hall))
    have hsm := shape4_mul_eq hh0 hq10
    have hWsum : linWeight 1 5 9 (shape4 (h * q1)) = linWeight 1 5 9 (shape4 h) + linWeight 1 5 9 (shape4 q1) := by
      unfold linWeight; rw [hsm.1, hsm.2.1, hsm.2.2]; omega
    have hWh_le : linWeight 1 5 9 (shape4 h) ≤ Wh_hi := by unfold linWeight; omega
    omega
  · rw [ite_eq_right hm255]
    by_cases hmr : m < r
    · rw [ite_eq_left hmr]
      set wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
      set wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
      set wt := min wt1 wt2
      by_cases hwt : wt < MA_u
      · rw [ite_eq_left hwt]
        set T_hi := ctx.T.filter fun i => m + 1 ≤ ctx.vP i h
        set T_lo := ctx.T.filter fun i => ctx.vP i h ≤ m
        have hM_split : ctx.mass T_hi + ctx.mass T_lo = ctx.M := by
          dsimp only [Subcase2bCtx.mass, Subcase2bCtx.M, T_hi, T_lo]
          have hpart : ctx.T.filter (fun i => ¬ (m + 1 ≤ ctx.vP i h)) = ctx.T.filter (fun i => ctx.vP i h ≤ m) := by
            ext i; simp only [Finset.mem_filter]; constructor <;> (intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
          rw [← hpart, Finset.sum_filter_add_sum_filter_not]
        have hThi_1 : ctx.mass T_hi * MA_u ≤ wt1 * ctx.M := by
          have hmarkov : 4 * (m + 1) * ctx.mass T_hi ≤ s_hi * ctx.M := by
            have h1 : (m + 1) * ctx.mass T_hi ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
              calc (m + 1) * ctx.mass T_hi
                  = ∑ i ∈ T_hi, (m + 1) * ctx.w i := by dsimp [Subcase2bCtx.mass]; rw [Finset.mul_sum]
                _ ≤ ∑ i ∈ T_hi, min (ctx.vP i h) r * ctx.w i := Finset.sum_le_sum fun i hi =>
                    Nat.mul_le_mul_right _ (le_min (Finset.mem_filter.mp hi).2 (by omega))
                _ ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            calc 4 * (m + 1) * ctx.mass T_hi = 4 * ((m + 1) * ctx.mass T_hi) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
              _ ≤ s_hi * ctx.M := hs_hi
          have hceil : s_hi * MA_u ≤ 4 * (m + 1) * wt1 := by
            dsimp only [wt1]
            have hdiv := Nat.div_add_mod (s_hi * MA_u + 4 * m + 3) (4 * (m + 1))
            have hmod := Nat.mod_lt (s_hi * MA_u + 4 * m + 3) (show 0 < 4 * (m + 1) by omega)
            omega
          have hmul : (4 * (m + 1)) * (ctx.mass T_hi * MA_u) ≤ (4 * (m + 1)) * (wt1 * ctx.M) := by
            calc (4 * (m + 1)) * (ctx.mass T_hi * MA_u)
                = (4 * (m + 1) * ctx.mass T_hi) * MA_u := by ring
              _ ≤ (s_hi * ctx.M) * MA_u := Nat.mul_le_mul_right MA_u hmarkov
              _ = (s_hi * MA_u) * ctx.M := by ring
              _ ≤ (4 * (m + 1) * wt1) * ctx.M := Nat.mul_le_mul_right ctx.M hceil
              _ = (4 * (m + 1)) * (wt1 * ctx.M) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        have hThi_2 : ctx.mass T_hi * MA_u ≤ wt2 * ctx.M := by
          have htm := ctx.tailMass_mul_le_tailCapU (j := m + 1) (by omega) hWlo hM hh0 hhb_hi hhj_hi hht_hi
          have hle : tailCapU MA_u hb_hi hj_hi ht_hi (m + 1) ≤ wt2 := by
            unfold tailCapU; dsimp only [wt2, Wh_hi]; split_ifs; exact le_rfl; exact min_le_left _ _
          exact htm.trans (Nat.mul_le_mul_right ctx.M hle)
        have hThi_wt : ctx.mass T_hi * MA_u ≤ wt * ctx.M := by
          dsimp only [wt]; by_cases hle : wt1 ≤ wt2
          · rw [min_eq_left hle]; exact hThi_1
          · rw [min_eq_right (le_of_not_ge hle)]; exact hThi_2
        have hTlo_lb : (MA_u - wt) * CAP_UNIT ≤ ctx.mass T_lo := by
          have h1 : (MA_u - wt) * ctx.M ≤ ctx.mass T_lo * MA_u := by
            have hsum : ctx.mass T_hi * MA_u + ctx.mass T_lo * MA_u = MA_u * ctx.M := by
              rw [← add_mul, hM_split, mul_comm]
            rw [Nat.sub_mul]; omega
          have h2 : ((MA_u - wt) * CAP_UNIT) * MA_u ≤ ctx.mass T_lo * MA_u := by
            calc ((MA_u - wt) * CAP_UNIT) * MA_u = (MA_u - wt) * (MA_u * CAP_UNIT) := by ring
              _ ≤ (MA_u - wt) * ctx.M := Nat.mul_le_mul_left _ hM
              _ ≤ ctx.mass T_lo * MA_u := h1
          exact Nat.le_of_mul_le_mul_right h2 hMA_pos
        set cw_tm := capInv8000 (MA_u - wt)
        have hcw_min : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ T_lo, g ∈ ctx.P i) →
            cw_tm ≤ linWeight 1 5 9 (shape4 g) := by
          intro g hg0 hall
          by_contra hlt_g
          have hcap_lt : capW8000 (linWeight 1 5 9 (shape4 g)) < MA_u - wt := by
            by_contra hge
            have hinv := capInv8000_le (MA_u - wt) (linWeight 1 5 9 (shape4 g)) (by omega)
            omega
          have hg_lt_CW : linWeight 1 5 9 (shape4 g) < ctx.CW := by
            by_contra hge
            have h1 : MA_u ≤ capW8000 (linWeight 1 5 9 (shape4 g)) := capW8000_mono (hWlo.trans (by omega))
            have h2 : MA_u - wt ≤ MA_u := Nat.sub_le _ _
            omega
          have hih := ctx.ih_cap T_lo (Finset.filter_subset _ _) (linWeight 1 5 9 (shape4 g)) hg_lt_CW ⟨g, hg0, hall, le_rfl⟩
          have hstrict : capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT < (MA_u - wt) * CAP_UNIT :=
            Nat.mul_lt_mul_of_pos_right hcap_lt (by decide)
          have hTlo_le : ctx.mass T_lo ≤ capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT := hih
          omega
        have hq1_Tlo : ∀ i ∈ T_lo, r - m ≤ ctx.vP i q1 := fun i hi => by
          have hle_m := (Finset.mem_filter.mp hi).2
          have h1 := hq_vP i (Finset.filter_subset _ _ hi); omega
        set r_tm := r - m
        by_cases hrtm1 : r_tm = 1
        · simp only [show (r_tm == 1) = true from beq_iff_eq.mpr hrtm1, ↓reduceIte]
          refine hcw_min q1 hq10 fun i hi => ?_
          have hge := hq1_Tlo i hi
          by_contra hnm; have := ctx.vP_zero_of_not_mem i (Finset.filter_subset _ _ hi) q1 hnm; omega
        · simp only [show (r_tm == 1) = false from beq_false_of_ne hrtm1, Bool.false_eq_true, ↓reduceIte]
          have hr7 := ctx.vP_r7_W_subset (Finset.filter_subset _ _) hq10 (j := r_tm) (C_W' := cw_tm) hq1_Tlo hcw_min
          omega
      · rw [ite_eq_right hwt]; exact Nat.zero_le _
    · rw [ite_eq_right hmr]; exact Nat.zero_le _

theorem checkHStream24kV2_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r dim2 card2 B2b B2j B2t : ℕ}
    (hr3 : 3 ≤ r) (hdim2 : 2 ≤ dim2)
    (hcard2 : card2 = ambCount24000 B2b B2j B2t)
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_mem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q') :
    ∀ fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest,
      checkHStream24kV2 b_lo j_lo t_lo W_lo (capW8000 W_lo) ex_num
        (mkBAGram (g0Box b_hi j_hi t_hi))
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r dim2 card2 B2b B2j B2t ((r * W_lo + 1) / 2)
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel ws = some rest →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t →
      False := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set wG0 := baLinWeights G g0B.b g0B.j g0B.t
  set W_r_need := (r * W_lo + 1) / 2
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide); omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  have hU_le_exact : U ≤ jetSubmoduleShift24k k (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b :=
    submodule_le_jetSubmoduleShift24k_of_mul_mem hh0 le_rfl le_rfl le_rfl (fun q hqU => (hU_mem q hqU).1)
  have hq_shape_exact : ∀ q ∈ U, q ≠ 0 →
      (shape4 q).b ≤ B2b - (shape4 h).b ∧ (shape4 q).j ≤ B2j - (shape4 h).j ∧ (shape4 q).t ≤ B2t - (shape4 h).t := by
    intro q hqU hq0
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q hqU).1)
    have hsm := shape4_mul_eq hh0 hq0
    have h1 : (shape4 (h * q)).b = (shape4 h).b + (shape4 q).b := hsm.1
    have h2 : (shape4 (h * q)).j = (shape4 h).j + (shape4 q).j := hsm.2.1
    have h3 : (shape4 (h * q)).t = (shape4 h).t + (shape4 q).t := hsm.2.2
    omega
  have hq_vP : ∀ q ∈ U, q ≠ 0 → ∀ i ∈ ctx.T, r - min (ctx.vP i h) r ≤ ctx.vP i q := by
    intro q hqU hq0 i hi
    have hhq0 : h * q ≠ 0 := mul_ne_zero hh0 hq0
    have hge := ctx.vP_ge_of_mem_symPow i hi r (h * q) hhq0 ((hU_mem q hqU).2 i hi)
    rw [ctx.vP_mul i hi h q hh0 hq0] at hge; omega
  have hhh_B2 : (shape4 h).b ≤ B2b ∧ (shape4 h).j ≤ B2j ∧ (shape4 h).t ≤ B2t := by
    have hU_ne : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
    obtain ⟨q0, hq0U, hq00⟩ : ∃ q ∈ U, q ≠ 0 := by by_contra hno; push Not at hno; exact hU_ne (eq_bot_iff.mpr hno)
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q0 hq0U).1)
    have hsm := shape4_mul_eq hh0 hq00
    have h1 : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm.1
    have h2 : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm.2.1
    have h3 : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm.2.2
    omega
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hchk; simp [checkHStream24kV2] at hchk
  | succ f ih =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
      hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
    cases ws with
    | nil => simp [checkHStream24kV2] at hchk
    | cons w tail =>
      unfold checkHStream24kV2 at hchk; dsimp only at hchk
      set tag := w &&& 63
      -- Splits: `tag ∈ {0,40,1,41,2,42,3,43}`
      by_cases ht0 : (tag == 0 || tag == 40) = true
      · rw [ite_eq_left ht0] at hchk
        set sm := if tag == 40 then (s_lo + s_hi) / 2 else w >>> 6
        by_cases hsm0 : (sm == 0) = true
        · rw [ite_eq_left hsm0] at hchk
          by_cases hc1 : (s_lo == 0 && 1 < s_hi && hj_lo == 0) = true
          · rw [ite_eq_left hc1] at hchk
            cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              0 1 0 B2b 0 B2j 0 B2t f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hlt1 : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
              · exact ih 0 1 0 B2b 0 B2j 0 B2t tail rest1 hleft (by simp) hlt1
                  (Nat.zero_le _) hhh_B2.1 (Nat.zero_le _) hhh_B2.2.1 (Nat.zero_le _) hhh_B2.2.2 le_rfl
              · have hge1 : 1 * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by omega
                have hsum_pos : 0 < ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by omega
                have hne0 : ∃ i0 ∈ ctx.T, ctx.vP i0 h ≠ 0 := by
                  by_contra hall0; push Not at hall0
                  have : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i = 0 :=
                    Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
                  omega
                obtain ⟨i0, hi0, hvne⟩ := hne0
                have hhP : h ∈ ctx.P i0 := by
                  by_contra hnm; exact hvne (ctx.vP_zero_of_not_mem i0 hi0 h hnm)
                have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 h hhP hh0
                exact ih 1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi rest1 rest hchk
                  hge1 hs_hi (max_le hb1 hhb_lo) hhb_hi (max_le hj2 hhj_lo) hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hc1] at hchk
            by_cases hc2 : (s_lo == 0 && 1 < s_hi) = true
            · rw [ite_eq_left hc2] at hchk
              cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
                0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
              | none => rw [hleft] at hchk; cases hchk
              | some rest1 =>
                rw [hleft] at hchk
                by_cases hlt1 : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
                · exact ih 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                    (by simp) hlt1 hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact ih 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                    (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · rw [ite_eq_right hc2] at hchk; cases hchk
        · rw [ite_eq_right hsm0] at hchk
          by_cases hsm_in : (s_lo < sm && sm < s_hi) = true
          · rw [ite_eq_left hsm_in] at hchk
            cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ sm * ctx.M
              · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                  hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hsm_in] at hchk; cases hchk
      rw [ite_eq_right ht0] at hchk
      by_cases ht1 : (tag == 1 || tag == 41) = true
      · rw [ite_eq_left ht1] at hchk
        set bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
        by_cases hbm : (hb_lo ≤ bm && bm < hb_hi) = true
        · rw [ite_eq_left hbm] at hchk
          cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).b ≤ bm
            · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hbm] at hchk; cases hchk
      rw [ite_eq_right ht1] at hchk
      by_cases ht2 : (tag == 2 || tag == 42) = true
      · rw [ite_eq_left ht2] at hchk
        set jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
        by_cases hjm : (hj_lo ≤ jm && jm < hj_hi) = true
        · rw [ite_eq_left hjm] at hchk
          cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).j ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hjm] at hchk; cases hchk
      rw [ite_eq_right ht2] at hchk
      by_cases ht3 : (tag == 3 || tag == 43) = true
      · rw [ite_eq_left ht3] at hchk
        set tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
        by_cases htm : (ht_lo ≤ tm && tm < ht_hi) = true
        · rw [ite_eq_left htm] at hchk
          cases hleft : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).t ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by simp only [Bool.and_eq_true, decide_eq_true_eq] at htm; omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · rw [ite_eq_right htm] at hchk; cases hchk
      rw [ite_eq_right ht3] at hchk
      -- Tag 11: fast `canFitN24k`
      by_cases ht11 : (tag == 11) = true
      · rw [ite_eq_left ht11] at hchk
        by_cases hc11 : (0 < s_lo && !(canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc11
          have hcf := canFitN_eq_false_of_canFitN24k hc11.2
          have h1 : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
            unfold checkHStream24k; dsimp only
            have htg : w &&& 63 = 11 := beq_iff_eq.mp ht11
            simp [htg, hc11.1, hcf]
          exact checkHStream24k_sound ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
            hWlo hM hex halpha hr3 hdim2 hcard2 hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            1 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi [w] [] h1
            hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hc11] at hchk; cases hchk
      rw [ite_eq_right ht11] at hchk
      -- Tag 31: fast `canFitN24k`
      by_cases ht31 : (tag == 31) = true
      · rw [ite_eq_left ht31] at hchk
        set rb := B2b - hb_lo; set rj := B2j - hj_lo; set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
        by_cases hc31 : checkTag31V2 b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo rc w = true
        · have h1 : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
            unfold checkTag31V2 at hc31; dsimp only at hc31
            unfold checkHStream24k; dsimp only
            have htg : w &&& 63 = 31 := beq_iff_eq.mp ht31
            simp only [htg, show (31 == 0) = false by decide, show (31 == 40) = false by decide,
              show (31 == 1) = false by decide, show (31 == 41) = false by decide,
              show (31 == 2) = false by decide, show (31 == 42) = false by decide,
              show (31 == 3) = false by decide, show (31 == 43) = false by decide,
              show (31 == 10) = false by decide, show (31 == 11) = false by decide,
              show (31 == 12) = false by decide, show (31 == 37) = false by decide,
              show (31 == 13) = false by decide, show (31 == 33) = false by decide,
              show (31 == 34) = false by decide, show (31 == 30) = false by decide,
              show (31 == 31) = true by decide,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              show (14 ≤ 31 && 31 < 28) = false by decide]
            by_cases h1 : (rb < ((w >>> 33) &&& 32767) || rj < ((w >>> 19) &&& 16383) || rt < ((w >>> 6) &&& 8191)) = true
            · rw [ite_eq_left h1] at hc31; simp at hc31
            · rw [ite_eq_right h1] at hc31 ⊢
              by_cases h2 : rc < dim2
              · rw [ite_eq_left h2]
              · rw [ite_eq_right h2] at hc31 ⊢
                by_cases h3 : ambLbFast24k ((w >>> 33) &&& 32767) ((w >>> 19) &&& 16383) ((w >>> 6) &&& 8191) < rc - dim2 + 1
                · rw [ite_eq_left h3] at hc31; simp at hc31
                · rw [ite_eq_right h3] at hc31 ⊢
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc31
                  have hcf := canFitN_eq_false_of_canFitN24k hc31.2
                  simp [hc31.1, hcf]
          exact checkHStream24k_sound ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
            hWlo hM hex halpha hr3 hdim2 hcard2 hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            1 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi [w] [] h1
            hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hc31] at hchk; cases hchk
      rw [ite_eq_right ht31] at hchk
      -- Tag 39 / 36: 3-strip cut + continuous 4D Farkas Bézout kill!
      by_cases ht39 : (tag == 39 || tag == 36) = true
      · rw [ite_eq_left ht39] at hchk
        set rb := B2b - hb_lo; set rj := B2j - hj_lo; set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
        set w39 := if tag == 36 then expandTag36 rb rj rt w else w
        by_cases hc39 : checkTag39_24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 B2b B2j B2t
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w39 = true
        · unfold checkTag39_24k at hc39; dsimp only at hc39
          have hpre : ¬ (s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
              hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo) = true := by
            intro hbad; rw [ite_eq_left hbad] at hc39; simp at hc39
          rw [ite_eq_right hpre] at hc39
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hpre
          have hs_lo_pos : 0 < s_lo := by omega
          have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
            dsimp only [rc]; rw [show (s_lo == 0) = false from beq_false_of_ne (by omega)]; simp
          set t_cut := (w39 >>> 6) &&& 8191
          set j_cut := (w39 >>> 19) &&& 16383
          set b_cut := (w39 >>> 33) &&& 32767
          set lb1 := (w39 >>> 48) &&& 31
          set fk1 := (w39 >>> 53) &&& 3
          set lb2 := (w39 >>> 55) &&& 31
          set fk2 := (w39 >>> 60) &&& 3
          have hcut_ok : ¬ (rb < b_cut || rj < j_cut || rt < t_cut || j_cut < 3 * t_cut ||
              B2b - hb_hi < rj || B2j - hj_hi < 3 * rt) = true := by
            intro hbad; rw [ite_eq_left hbad] at hc39; simp at hc39
          rw [ite_eq_right hcut_ok] at hc39
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcut_ok
          set sq_hi := greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
          set sq_sl := greedySSlope24k MA_u W_lo hb_hi hj_hi ht_hi r s_hi
          set lim_hi := sq_hi * (480 * CAP_UNIT)
          set c_s_bez := sq_sl * (480 * CAP_UNIT)
          set p := baLinWeights G b_cut j_cut t_cut
          set ba0 := evalBALin p rb rj rt
          set ok2 := if ba0 < lim_hi then true else if lb2 == 31 then false else
            verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
              p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2 fk2 true
          have hok2 : ok2 = true := by
            cases ho : ok2
            · rw [ho] at hc39; simp at hc39
            · rfl
          rw [hok2] at hc39; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc39
          -- Condition 1: produce `q1 ∈ U, q1 ≠ 0` with `shape4 q1 ≤ (b_cut, j_cut, t_cut)`!
          set lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
          set sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          have hstrip : ambCount24000_ub4_shift rb rj rt hb_lo ≤
              lb_x + (dim2 - 1) + sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) +
                sl.2.2 * ((shape4 h).t - ht_lo) := by
            by_cases htriv : rc ≤ lb_x + (dim2 - 1)
            · rw [hrc_eq] at htriv; omega
            · rw [ite_eq_right htriv] at hc39
              by_cases hlb1 : (lb1 == 31) = true
              · rw [ite_eq_left hlb1] at hc39; simp at hc39
              · rw [ite_eq_right hlb1] at hc39
                have hf1 := verifyFarkasWit24k_sound ctx ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
                  hM hex halpha hh0 hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi
                  (by dsimp [T_MAX24000] at hB2t; omega) hc39
                simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hf1
                have hle : (rc - lb_x - (dim2 - 1)) * ctx.M ≤
                    (sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) + sl.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by
                  calc (rc - lb_x - (dim2 - 1)) * ctx.M
                      ≤ sl.1 * (((shape4 h).b - hb_lo) * ctx.M) + sl.2.1 * (((shape4 h).j - hj_lo) * ctx.M) +
                          sl.2.2 * (((shape4 h).t - ht_lo) * ctx.M) := hf1
                    _ = (sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) +
                          sl.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by ring
                have hle' := Nat.le_of_mul_le_mul_right hle hM_pos
                rw [hrc_eq] at hle' htriv; omega
          obtain ⟨q1, hq1U, hq10, hq1b, hq1j, hq1t⟩ := exists_q1_in_cut_box hB2b hB2j hB2t
            hhb_lo hhb_hi hpre.1.1.1.1.1.2 hhj_lo hhj_hi hpre.1.1.1.1.2 hht_lo hht_hi hht_hi_B2
            hcut_ok.1.1.1.1.1 hcut_ok.1.1.1.1.2 hcut_ok.1.1.1.2 (by omega) hU_dim hU_le_exact hstrip
          -- Condition 2: Bézout contradiction on coprime `(q1, q2)` using `greedySq4M_blk_s_slope_sound`!
          obtain ⟨q2, hq2U, hq20, hrel⟩ := hU_coprime q1 hq1U hq10
          obtain ⟨hq2b, hq2j, hq2t⟩ := hq_shape_exact q2 hq2U hq20
          have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
            hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q1 q2 hq10 hq20 hrel
          have hsum_sq : ∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i ≤
              ∑ i ∈ ctx.T, ctx.vP i q1 * ctx.vP i q2 * ctx.w i :=
            Finset.sum_le_sum fun i hi => by
              rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hq_vP q1 hq1U hq10 i hi) (hq_vP q2 hq2U hq20 i hi))
          have hsq := greedySq4M_blk_s_slope_sound ctx hWlo_pos hWlo hM hh0 hhb_hi hhj_hi hht_hi hs_hi
          have hBA_le : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
              evalBALin p (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) := by
            have hq1_in : InBox (chShape (shape4 q1)) ⟨max b_cut j_cut, j_cut, min t_cut (j_cut / 3)⟩ := by
              have h3t := shape4_three_t_le_j q1
              exact ⟨max_le_max hq1b hq1j, hq1j, le_min hq1t (show (shape4 q1).t ≤ j_cut / 3 by omega)⟩
            have h1 : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
                B_A g0B (chShape (shape4 q2)) ⟨max b_cut j_cut, j_cut, min t_cut (j_cut / 3)⟩ := by
              rw [B_A_symm]
              exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hq1_in
            have h2 := (evalBALin_eq_B_A (g0 := g0B) (p := shape4 q2) (qb := b_cut) (qj := j_cut) (qt := t_cut)
              hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j q2)).symm
            have h3 : evalBALin p (shape4 q2).b (shape4 q2).j (shape4 q2).t ≤
                evalBALin p (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) := by
              unfold evalBALin
              exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hq2b hq2j))
                (Nat.mul_le_mul_left _ hq2j)) (Nat.mul_le_mul_left _ hq2t)
            exact h1.trans (h2.le.trans h3)
          have heval_add : evalBALin p (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) +
              (p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) = ba0 := by
            dsimp only [ba0, rb, rj, rt]; unfold evalBALin
            have hmax1 : max (B2b - (shape4 h).b) (B2j - (shape4 h).j) = B2b - (shape4 h).b := max_eq_left (by omega)
            have hmax2 : max (B2b - hb_lo) (B2j - hj_lo) = B2b - hb_lo := max_eq_left (by omega)
            rw [hmax1, hmax2]
            zify [show (shape4 h).b ≤ B2b by omega, show (shape4 h).j ≤ B2j by omega, show (shape4 h).t ≤ B2t by omega,
              show hb_lo ≤ B2b by omega, show hj_lo ≤ B2j by omega, show ht_lo ≤ B2t by omega, hhb_lo, hhj_lo, hht_lo]
            ring
          have hbez_ub : lim_hi * ctx.M + c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) +
              (p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) * ctx.M ≤
              ba0 * ctx.M := by
            have h1 : lim_hi * ctx.M + c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤
                evalBALin p (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) * ctx.M :=
              hsq.trans (Nat.mul_le_mul_right ctx.M ((Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le)))
            rw [← heval_add]
            exact (Nat.add_le_add_right h1 _).trans_eq (Nat.add_mul _ _ _).symm
          dsimp only [ok2] at hok2
          by_cases hlt0 : ba0 < lim_hi
          · have hltM : ba0 * ctx.M < lim_hi * ctx.M := Nat.mul_lt_mul_of_pos_right hlt0 hM_pos
            have hleM : lim_hi * ctx.M ≤ ba0 * ctx.M :=
              (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hbez_ub)
            exact Nat.not_lt.mpr hleM hltM
          · rw [ite_eq_right hlt0] at hok2
            by_cases hlb2 : (lb2 == 31) = true
            · rw [ite_eq_left hlb2] at hok2; simp at hok2
            · rw [ite_eq_right hlb2] at hok2
              have hf2 := verifyFarkasWit24k_sound ctx ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
                hM hex halpha hh0 hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi
                (by dsimp [T_MAX24000] at hB2t; omega) hok2
              simp only [↓reduceIte] at hf2
              have hcs_eq : c_s_bez * (if 0 < c_s_bez then s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i else 0) =
                  c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := by
                split_ifs with hc
                · rfl
                · have : c_s_bez = 0 := Nat.eq_zero_of_not_pos hc
                  simp [this]
              rw [hcs_eq] at hf2
              have hlin_mul : p.1 * (((shape4 h).b - hb_lo) * ctx.M) + p.2.1 * (((shape4 h).j - hj_lo) * ctx.M) +
                  p.2.2 * (((shape4 h).t - ht_lo) * ctx.M) =
                  (p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by ring
              rw [Nat.sub_mul, hlin_mul] at hf2
              have hge_lim : lim_hi * ctx.M ≤ ba0 * ctx.M := Nat.mul_le_mul_right ctx.M (Nat.le_of_not_lt hlt0)
              have hba_lt : ba0 * ctx.M < lim_hi * ctx.M +
                  ((p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) * ctx.M +
                    c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) := by
                have hadd := Nat.add_lt_add_left hf2 (lim_hi * ctx.M)
                rwa [Nat.add_sub_of_le hge_lim] at hadd
              have hcomm : lim_hi * ctx.M +
                  ((p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) * ctx.M +
                    c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) =
                  lim_hi * ctx.M + c_s_bez * (s_hi * ctx.M - 4 * ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) +
                    (p.1 * ((shape4 h).b - hb_lo) + p.2.1 * ((shape4 h).j - hj_lo) + p.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by ring
              rw [hcomm] at hba_lt
              exact Nat.not_lt.mpr hbez_ub hba_lt
        · rw [ite_eq_right hc39] at hchk; cases hchk
      rw [ite_eq_right ht39] at hchk
      -- Tag 35 / 37: 3-strip cut + `Wf1` weight-floor kill!
      by_cases ht35 : (tag == 35 || tag == 37) = true
      · rw [ite_eq_left ht35] at hchk
        set rb := B2b - hb_lo; set rj := B2j - hj_lo; set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
        set w35 := if tag == 37 then expandTag37 MA_u W_r_need r s_hi hb_hi hj_hi ht_hi rb rj rt w else w
        by_cases hc35 : checkTag35_24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w35 = true
        · unfold checkTag35_24k at hc35; dsimp only at hc35
          have hpre : ¬ (s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
              hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo) = true := by
            intro hbad; rw [ite_eq_left hbad] at hc35; simp at hc35
          rw [ite_eq_right hpre] at hc35
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hpre
          have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
            dsimp only [rc]; rw [show (s_lo == 0) = false from beq_false_of_ne (by omega)]; simp
          set t_cut := (w35 >>> 6) &&& 8191
          set j_cut := (w35 >>> 19) &&& 16383
          set b_cut := (w35 >>> 33) &&& 32767
          set lb1 := (w35 >>> 48) &&& 31
          set fk1 := (w35 >>> 53) &&& 3
          set m_wf1 := (w35 >>> 55) &&& 255
          have hcut_ok : ¬ (rb < b_cut || rj < j_cut || rt < t_cut || j_cut < 3 * t_cut) = true := by
            intro hbad; rw [ite_eq_left hbad] at hc35; simp at hc35
          rw [ite_eq_right hcut_ok] at hc35
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcut_ok
          set wf1 := computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
          have hwf1_lt : b_cut + 5 * j_cut + 9 * t_cut < wf1 := by
            by_contra hge; rw [ite_eq_left (by omega : wf1 ≤ b_cut + 5 * j_cut + 9 * t_cut)] at hc35; simp at hc35
          rw [ite_eq_right (by omega : ¬ wf1 ≤ b_cut + 5 * j_cut + 9 * t_cut)] at hc35
          set lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
          set sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          have hstrip : ambCount24000_ub4_shift rb rj rt hb_lo ≤
              lb_x + (dim2 - 1) + sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) +
                sl.2.2 * ((shape4 h).t - ht_lo) := by
            by_cases htriv : rc ≤ lb_x + (dim2 - 1)
            · rw [hrc_eq] at htriv; omega
            · rw [ite_eq_right htriv] at hc35
              by_cases hlb1 : (lb1 == 31) = true
              · rw [ite_eq_left hlb1] at hc35; simp at hc35
              · rw [ite_eq_right hlb1] at hc35
                have hf1 := verifyFarkasWit24k_sound ctx ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
                  hM hex halpha hh0 hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi
                  (by dsimp [T_MAX24000] at hB2t; omega) hc35
                simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hf1
                have hle : (rc - lb_x - (dim2 - 1)) * ctx.M ≤
                    (sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) + sl.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by
                  calc (rc - lb_x - (dim2 - 1)) * ctx.M
                      ≤ sl.1 * (((shape4 h).b - hb_lo) * ctx.M) + sl.2.1 * (((shape4 h).j - hj_lo) * ctx.M) +
                          sl.2.2 * (((shape4 h).t - ht_lo) * ctx.M) := hf1
                    _ = (sl.1 * ((shape4 h).b - hb_lo) + sl.2.1 * ((shape4 h).j - hj_lo) +
                          sl.2.2 * ((shape4 h).t - ht_lo)) * ctx.M := by ring
                have hle' := Nat.le_of_mul_le_mul_right hle hM_pos
                rw [hrc_eq] at hle' htriv; omega
          obtain ⟨q1, hq1U, hq10, hq1b, hq1j, hq1t⟩ := exists_q1_in_cut_box hB2b hB2j hB2t
            hhb_lo hhb_hi hpre.1.1.1.1.1.2 hhj_lo hhj_hi hpre.1.1.1.1.2 hht_lo hht_hi hht_hi_B2
            hcut_ok.1.1.1 hcut_ok.1.1.2 hcut_ok.1.2 (by omega) hU_dim hU_le_exact hstrip
          have hwf1_le := computeWf1ForM_le_linWeight ctx (m := m_wf1) hWlo_pos hWlo hM (by omega) hh0 hq10
            hhb_hi hhj_hi hht_hi hs_hi (hU_mem q1 hq1U).2
          have hWq1 : linWeight 1 5 9 (shape4 q1) ≤ b_cut + 5 * j_cut + 9 * t_cut := by unfold linWeight; omega
          exact Nat.not_lt.mpr (hwf1_le.trans hWq1) hwf1_lt
        · rw [ite_eq_right hc35] at hchk; cases hchk
      rw [ite_eq_right ht35] at hchk
      -- All other leaf tags (`10, 12, 13, 14..27, 30, 32, 33, 34`): 1-line delegation to `checkHStream24k_sound`!
      cases hdel : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] with
      | none => rw [hdel] at hchk; cases hchk
      | some r1 =>
        cases r1 with
        | nil =>
          exact checkHStream24k_sound ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos hblo hjlo htlo hbhi hjhi hthi
            hWlo hM hex halpha hr3 hdim2 hcard2 hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            1 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi [w] [] hdel
            hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        | cons _ _ => rw [hdel] at hchk; cases hchk

/-! ### Function-Table (`if`-Tree) Verifier & Soundness (`WSubValid24kF`, `B2TabValid24kF`) -/

def WSubValid24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 11720 →
    let e := wSubF i
    e.2.2.2 ≤ ambCount24000 e.1 e.2.1 e.2.2.1

def B2TabValid24kF (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ) : Prop :=
  ∀ i : ℕ, i < b2Size →
    let e := b2F i
    e.2.2.2 = ambCount24000 e.1 e.2.1 e.2.2.1

def wCapCountN24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L then 0
  else
    let idx := min (L / WSUB_STEP24000) 11720
    let entry := wSubF idx
    if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then S4_24000 - entry.2.2.2 else S4_24000

def typeALoop24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA1920 : ℕ) (wG0 : ℕ × ℕ × ℕ) :
    ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN24kF wSubF r W_lo
    if wc == 0 then (tot, true)
    else
      match typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r (r + 1) 0 with
      | none => (tot, true)
      | some e0 =>
        let c0 := if e0 == 0 then S4_24000
                  else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * tile.b_lo)
                    (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        let c := min wc c0
        if c == 0 then (tot, true)
        else typeALoop24kF wSubF tile W_lo MA1920 wG0 fuel (r + 1) (tot + c)

def checkTypeAN24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA_u : ℕ) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let MA1920 := 1920 * MA_u * CAP_UNIT
  let (tot, stopped) := typeALoop24kF wSubF tile W_lo MA1920 wG0 4800 3 0
  stopped && (tot < NEED_EFF_2370)

def typeBLoop24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (W_lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, cur, tot => (tot, cur == 0)
  | fuel + 1, r, cur, tot =>
    let wc := wCapCountN24kF wSubF r W_lo
    let cur' := bpsMinAt r bps cur
    let c := min cur' wc
    if c == 0 then (tot, true)
    else typeBLoop24kF wSubF bps W_lo fuel (r + 1) cur' (tot + c)

def checkTypeBN24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (tile : TileCert) (W_lo MA_u : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let bpsOk := tile.bps.toList.all fun bp =>
    let r := bp.1
    let Nr := bp.2.1
    let b2i := bp.2.2.1
    let subi := bp.2.2.2.1
    let ws := bp.2.2.2.2
    (3 ≤ r) &&
    if 0 ≤ b2i then
      let box := b2F b2i.toNat
      let dim2 := box.2.2.2 + Nr - S4_24000
      let W_r_need := (r * W_lo + 1) / 2
      (b2i.toNat < b2Size) &&
      (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
      match checkHStream24kV2 tile.b_lo tile.j_lo tile.t_lo W_lo MA_u tile.ex_num G wG0 tile.alpha_N
        r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
        0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
      | some [] => true
      | _ => false
    else if 0 ≤ subi then
      let box := b2F subi.toNat
      (subi.toNat < b2Size) &&
      (S4_24000 - box.2.2.2 ≤ Nr) &&
      !(canFitN24k tile.b_lo tile.j_lo tile.t_lo W_lo MA_u tile.ex_num wG0 tile.alpha_N
        box.1 box.2.1 box.2.2.1 (4 * r) r)
    else if Nr == 0 then
      !(canFitN24k tile.b_lo tile.j_lo tile.t_lo W_lo MA_u tile.ex_num wG0 tile.alpha_N
        B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
    else
      wCapCountN24kF wSubF r W_lo ≤ Nr
  if !bpsOk then false
  else
    let (tot, stopped) := typeBLoop24kF wSubF tile.bps.toList W_lo 1500 3 S4_24000 0
    stopped && (tot < NEED_EFF_2370)

def checkTileCert24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (gOwnRow : Array ℕ) (tile : TileCert) : Bool :=
  if tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
     tile.t_lo == 0 || tile.t_hi > 22 then false
  else
    let W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX
    let W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
    let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
    let G := tile.gram
    if !((mkBAGram g0).beq G) then false
    else
      let wG0 := baLinWeights G g0.b g0.j g0.t
      let MA_u := capW8000 W_lo
      checkExNumN W_lo W_hi tile.t_lo g0 G tile.ex_num &&
      checkAlphaAllN W_lo g0 G gOwnRow tile.alpha_N &&
      (if tile.isTypeA then checkTypeAN24kF wSubF tile W_lo MA_u wG0
       else checkTypeBN24kF wSubF b2F b2Size tile W_lo MA_u G wG0)

def checkBranch1Kill24kLoopF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (CW_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN24kF wSubF r CW_kill
    if wc == 0 then (tot, true)
    else checkBranch1Kill24kLoopF wSubF CW_kill fuel (r + 1) (tot + wc)

def checkBranch1Kill24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (CW_kill : ℕ) : Bool :=
  let (tot, stopped) := checkBranch1Kill24kLoopF wSubF CW_kill 1500 3 0
  stopped && (tot < NEED_EFF_2370)

-- Bridge `wSubF` to `WSubTable` via `mkWSubTable` for zero-duplication soundness!
def mkWSubTable (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) : WSubTable :=
  Array.ofFn fun (r : Fin 184) => Array.ofFn fun (c : Fin 64) => wSubF (r.val * 64 + c.val)

private theorem wSubGet_mkWSubTable (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) {i : ℕ} (hi : i ≤ 11720) :
    wSubGet (mkWSubTable wSubF) i = wSubF i := by
  unfold wSubGet mkWSubTable
  have hr : i >>> 6 = i / 64 := Nat.shiftRight_eq_div_pow i 6
  have hc : i &&& 63 = i % 64 := Nat.and_two_pow_sub_one_eq_mod i 6
  have hr_lt : i / 64 < 184 := by omega
  have hc_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
  rw [hr, hc]
  simp only [getElem!_pos, Array.size_ofFn, hr_lt, hc_lt, Array.getElem_ofFn]
  congr 1; omega

theorem mkWSubTable_valid {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (h : WSubValid24kF wSubF) :
    WSubValid24k (mkWSubTable wSubF) := fun i hi => by
  rw [wSubGet_mkWSubTable wSubF hi]; exact h i hi

theorem wCapCountN24kF_eq (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) :
    wCapCountN24kF wSubF r W_lo = wCapCountN24k (mkWSubTable wSubF) r W_lo := by
  unfold wCapCountN24kF wCapCountN24k
  dsimp only
  by_cases h1 : B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < (if r == 1 then W_lo else (r * W_lo + 1) / 2)
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    rw [wSubGet_mkWSubTable wSubF (min_le_right _ _)]

theorem typeALoop24kF_eq (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA1920 : ℕ)
    (wG0 : ℕ × ℕ × ℕ) : ∀ fuel r tot,
    typeALoop24kF wSubF tile W_lo MA1920 wG0 fuel r tot =
      typeALoop24k (mkWSubTable wSubF) tile W_lo MA1920 wG0 fuel r tot
  | 0, _, _ => rfl
  | fuel + 1, r, tot => by
    unfold typeALoop24kF typeALoop24k
    rw [wCapCountN24kF_eq]
    dsimp only
    by_cases hwc : (wCapCountN24k (mkWSubTable wSubF) r W_lo == 0) = true
    · rw [ite_eq_left hwc, ite_eq_left hwc]
    · rw [ite_eq_right hwc, ite_eq_right hwc]
      cases typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r (r + 1) 0 with
      | none => rfl
      | some e0 =>
        dsimp only
        set c0 := if e0 == 0 then S4_24000 else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * tile.b_lo)
          (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        by_cases hc0 : (min (wCapCountN24k (mkWSubTable wSubF) r W_lo) c0 == 0) = true
        · rw [ite_eq_left hc0, ite_eq_left hc0]
        · rw [ite_eq_right hc0, ite_eq_right hc0]
          exact typeALoop24kF_eq wSubF tile W_lo MA1920 wG0 fuel (r + 1) _

private theorem checkBranch1Kill24kLoopF_eq (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (CW_kill : ℕ) : ∀ fuel r tot,
    checkBranch1Kill24kLoopF wSubF CW_kill fuel r tot =
      checkBranch1Kill24kLoop (mkWSubTable wSubF) CW_kill fuel r tot
  | 0, _, _ => rfl
  | fuel + 1, r, tot => by
    unfold checkBranch1Kill24kLoopF checkBranch1Kill24kLoop
    rw [wCapCountN24kF_eq]; dsimp only
    split_ifs; rfl; exact checkBranch1Kill24kLoopF_eq wSubF CW_kill fuel (r + 1) _

theorem branch1_kill_sound24kF {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) (hchk : checkBranch1Kill24kF wSubF CW_kill = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  have heq : checkBranch1Kill24kF wSubF CW_kill = checkBranch1Kill24k (mkWSubTable wSubF) CW_kill := by
    unfold checkBranch1Kill24kF checkBranch1Kill24k; rw [checkBranch1Kill24kLoopF_eq]
  rw [heq] at hchk
  exact branch1_kill_sound24k ctx (mkWSubTable_valid hwSub) hCW hchk

theorem typeBLoop24kF_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {W_lo : ℕ} (hWlo : W_lo ≤ ctx.CW) {bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ)}
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ fuel r0 cur acc, 1 ≤ r0 →
      (∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cur) →
      (typeBLoop24kF wSubF bps W_lo fuel r0 cur acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeBLoop24kF wSubF bps W_lo fuel r0 cur acc).1 := by
  have hcur_step : ∀ r0 cur,
      (∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cur) →
      ∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ bpsMinAt r0 bps cur := by
    intro r0 cur hcur r hr
    have hfold : ∀ (l : List (ℕ × ℕ × ℤ × ℤ × List ℕ)) (acc : ℕ),
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ acc →
        (∀ bp ∈ l, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) →
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
          bpsMinAt r0 l acc := by
      intro l; induction l with
      | nil => intro acc h _; exact h
      | cons bp t ih =>
        intro acc h hl; unfold bpsMinAt
        refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        by_cases heq : (bp.1 == r0) = true
        · rw [ite_eq_left heq]
          have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
          have hr_eq : bp.1 = r0 := beq_iff_eq.mp heq
          have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
              Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) :=
            Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (by omega)))
          exact le_min h (hmono.trans (hl bp (List.mem_cons_self ..)))
        · rw [ite_eq_right heq]; exact h
    exact hfold bps cur (hcur r hr) hbps
  intro fuel; induction fuel with
  | zero =>
    intro r0 cur acc _ hcur hstop
    simp only [typeBLoop24kF, beq_iff_eq] at hstop ⊢
    have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 :=
      Finset.sum_eq_zero fun r hr => by have := hcur r (Finset.mem_Icc.mp hr).1; omega
    rw [hz, add_zero]
  | succ m ih =>
    intro r0 cur acc hr0 hcur hstop
    unfold typeBLoop24kF at hstop ⊢; dsimp only at hstop ⊢
    have hwc : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        wCapCountN24kF wSubF r0 W_lo := by
      rw [wCapCountN24kF_eq]; exact wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) hr0 hWlo
    have hcur' := hcur_step r0 cur hcur
    have hr0_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        min (bpsMinAt r0 bps cur) (wCapCountN24kF wSubF r0 W_lo) := le_min (hcur' r0 le_rfl) hwc
    split_ifs at hstop ⊢ with hc0
    · have h0 : min (bpsMinAt r0 bps cur) (wCapCountN24kF wSubF r0 W_lo) = 0 := beq_iff_eq.mp hc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
          have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
              Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
            Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
          omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (bpsMinAt r0 bps cur)
        (acc + min (bpsMinAt r0 bps cur) (wCapCountN24kF wSubF r0 W_lo)) (by omega)
        (fun r hr => hcur' r (by omega)) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]; omega
      · have h1 : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have h2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h1, Finset.sum_empty]; rw [h2, Finset.sum_empty, add_zero] at hrec; omega

theorem checkTileCert24kF_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {b2F : ℕ → ℕ × ℕ × ℕ × ℕ} {b2Size : ℕ}
    {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24kF wSubF) (hb2Tab : B2TabValid24kF b2F b2Size)
    (hb2_bounds : ∀ i < b2Size,
      (b2F i).1 ≤ B_MAX24000 ∧ (b2F i).2.1 ≤ J_MAX24000 ∧ (b2F i).2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) gOwnRow)
    (hM : capW8000 (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert24kF wSubF b2F b2Size gOwnRow tile = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  by_cases htypeA : tile.isTypeA = true
  · -- Type A delegates in 2 lines to `checkTileCert24k_sound`!
    have heq : checkTileCert24kF wSubF b2F b2Size gOwnRow tile =
        checkTileCert24k (mkWSubTable wSubF) #[] gOwnRow tile := by
      unfold checkTileCert24kF checkTileCert24k
      simp only [htypeA, ↓reduceIte]
      unfold checkTypeAN24kF checkTypeAN24k
      simp only [typeALoop24kF_eq]
    rw [heq] at hchk
    exact checkTileCert24k_sound ctx (mkWSubTable_valid hwSub)
      (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
      hblo hbhi hjlo hjhi htlo hthi hblo_pos hjlo_pos hgOwn hM hchk
  · -- Type B: unpack header + apply `checkHStream24kV2_sound`, `canFitN_eq_false_of_canFitN24k`, `typeBLoop24kF_sound`!
    unfold checkTileCert24kF at hchk; dsimp only at hchk
    have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
        tile.t_lo == 0 || tile.t_hi > 22) = true := by
      intro h; rw [ite_eq_left h] at hchk; simp at hchk
    rw [ite_eq_right hvalid] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
    have htlo_pos : 1 ≤ tile.t_lo := by omega
    have hthi22 : tile.t_hi ≤ 22 := by omega
    set W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX
    set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
    set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
    have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_MAX]; omega
    have hWlo_le : W_lo ≤ ctx.CW := by
      have : tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; omega
      exact (min_le_left _ _).trans this
    have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
    have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
      intro h; rw [ite_eq_left h] at hchk; simp at hchk
    rw [ite_eq_right hgram_ok] at hchk
    have hGeq : tile.gram = mkBAGram g0B := by
      have h1 : (mkBAGram g0B).beq tile.gram = true := by
        cases hb : (mkBAGram g0B).beq tile.gram
        · exfalso; exact hgram_ok (by simp [hb])
        · rfl
      exact ((BAGram.beq_iff _ _).mp h1).symm
    rw [hGeq] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hex_chk, halpha_chk⟩, hmain_chk⟩ := hchk
    have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
    have halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
        ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
          tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M :=
      fun f hf0 hndiv hft =>
        checkAlphaAllN_sound24k ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_chk hf0 hndiv hft
    rw [ite_eq_right htypeA] at hmain_chk
    unfold checkTypeBN24kF at hmain_chk; dsimp only at hmain_chk
    split_ifs at hmain_chk with hbps_neg
    have hbps_ok : (tile.bps.toList.all fun bp =>
        let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
        (3 ≤ r) &&
        if 0 ≤ b2i then
          let box := b2F b2i.toNat
          let dim2 := box.2.2.2 + Nr - S4_24000
          let W_r_need := (r * W_lo + 1) / 2
          (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
          match checkHStream24kV2 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
          | some [] => true
          | _ => false
        else if 0 ≤ subi then
          let box := b2F subi.toNat
          (subi.toNat < b2Size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
          !(canFitN24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N box.1 box.2.1 box.2.2.1 (4 * r) r)
        else if Nr == 0 then
          !(canFitN24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
        else wCapCountN24kF wSubF r W_lo ≤ Nr) = true :=
      Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hbps_sound : ∀ bp ∈ tile.bps.toList,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
      intro bp hbp
      have hok := List.all_eq_true.mp hbps_ok bp hbp
      dsimp only at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hr1, hbranch⟩ := hok
      set r := bp.1; set Nr := bp.2.1; set b2i := bp.2.2.1; set subi := bp.2.2.2.1; set ws := bp.2.2.2.2
      by_cases hb2i : 0 ≤ b2i
      · rw [ite_eq_left hb2i] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
        set box := b2F b2i.toNat
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
        have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
        by_contra hgt; push Not at hgt
        set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
        set B2 := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1
        set W2 := W ⊓ B2
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k) (W := W) (B₂ := B2)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        set dim2 := box.2.2.2 + Nr - S4_24000
        have hW2_dim : dim2 ≤ Module.finrank k W2 := by
          have hW_gt : Nr < Module.finrank k W := hgt
          have hgr' : Module.finrank k W + box.2.2.2 ≤ S4_24000 + Module.finrank k W2 := hgr
          omega
        have hW2_nz : ∃ f ∈ W2, f ≠ 0 := by
          have hne_bot : W2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hW2_dim; omega
          by_contra hno; push Not at hno; exact hne_bot (eq_bot_iff.mpr hno)
        obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
        set U := quotientSubmodule W2 h
        have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
        have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU => ⟨hqU.2, hqU.1.2⟩
        have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := fun q hqU hq0 =>
          exists_coprime_in_submodule_infinite hU_cop hqU hq0
        have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
        obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
          by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
        have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
        have hsm0 := shape4_mul_eq hh0 hq0_ne
        have hh_le_b : (shape4 h).b ≤ box.1 := by have := hsm0.1; omega
        have hh_le_j : (shape4 h).j ≤ box.2.1 := by have := hsm0.2.1; omega
        have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by have := hsm0.2.2; omega
        have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
          have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
          calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
            _ = 4 * r * ctx.M := by ring
        cases hres : checkHStream24kV2 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
          0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
        | none => rw [hres] at hstream; cases hstream
        | some rest =>
          exact checkHStream24kV2_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha hr1 (by omega)
            hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            ws.length 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws rest hres
            (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
      rw [ite_eq_right hb2i] at hbranch
      by_cases hsubi : 0 ≤ subi
      · rw [ite_eq_left hsubi] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
        obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf24⟩ := hbranch
        have hcf := canFitN_eq_false_of_canFitN24k hcf24
        set box := b2F subi.toNat
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
        have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
        have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
            jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨⟨_, hfr⟩, hfb⟩; by_contra hf0
          have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k)
          (W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          (B₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        omega
      rw [ite_eq_right hsubi] at hbranch
      by_cases hNr0 : (Nr == 0) = true
      · rw [ite_eq_left hNr0] at hbranch
        have hcf24 : canFitN24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by simpa [Bool.not_eq_true'] using hbranch
        have hcf := canFitN_eq_false_of_canFitN24k hcf24
        have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfB, hfr⟩; by_contra hf0
          have hfb : (shape4 f).b ≤ B_MAX24000 := by
            simp only [shape4, MvPolynomial.totalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
            have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
            rw [hg]; exact this
          have hfj : (shape4 f).j ≤ J_MAX24000 := by
            simp only [shape4, MvPolynomial.weightedTotalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
            have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
            rw [ho]; exact this
          have hft : (shape4 f).t ≤ T_MAX24000 := by
            simp only [shape4, MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        rw [hbot, finrank_bot]; exact Nat.zero_le _
      · rw [ite_eq_right hNr0] at hbranch
        rw [wCapCountN24kF_eq] at hbranch
        exact (wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) (by omega) hWlo_le).trans (of_decide_eq_true hbranch)
    have hS4_all : ∀ r ≥ 3, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
      intro r _
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
    have hsum := typeBLoop24kF_sound ctx hwSub hWlo_le hbps_sound 1500 3 S4_24000 0 (by omega) hS4_all hmain_chk.1
    rw [zero_add] at hsum; exact hsum.trans_lt hmain_chk.2

/-! ## Section 7: Zero-Allocation Pure-`Nat` Stream Decoder (`dn1` / `dn`) -/

def dn1 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | n + 1, v, acc =>
    let code := v &&& 15
    if code < 4 then
      dn1 n (v >>> 4) ((40 + code) :: acc)
    else if code < 8 then
      dn1 n (v >>> 4) ((6 + code) :: acc)
    else if code == 8 then
      dn1 n (v >>> 12) ((33 ||| (((v >>> 4) &&& 255) <<< 6)) :: acc)
    else if code == 9 then
      dn1 n (v >>> 12) ((34 ||| (((v >>> 4) &&& 255) <<< 6)) :: acc)
    else if code == 10 then
      dn1 n (v >>> 8) ((14 + ((v >>> 4) &&& 15)) :: acc)
    else if code == 11 then
      let tg := (v >>> 4) &&& 3
      let mid := (v >>> 6) &&& 32767
      dn1 n (v >>> 21) ((tg ||| (mid <<< 6)) :: acc)
    else if code == 12 then
      dn1 n (v >>> 46) ((30 ||| (((v >>> 4) &&& 4398046511103) <<< 6)) :: acc)
    else if code == 13 then
      dn1 n (v >>> 46) ((31 ||| (((v >>> 4) &&& 4398046511103) <<< 6)) :: acc)
    else if code == 14 then
      dn1 n (v >>> 54) ((32 ||| (((v >>> 4) &&& 1125899906842623) <<< 6)) :: acc)
    else
      let sub := (v >>> 4) &&& 1
      if sub == 0 then
        dn1 n (v >>> 61) ((39 ||| (((v >>> 5) &&& 72057594037927935) <<< 6)) :: acc)
      else
        dn1 n (v >>> 62) ((35 ||| (((v >>> 5) &&& 144115188075855871) <<< 6)) :: acc)

def dn (chunks : List (ℕ × ℕ)) : List ℕ :=
  chunks.foldr (fun p acc => dn1 p.1 p.2 acc) []

/-- Compact Prong-1 Huffman pure-`Nat` stream decoder (`3`-bit midpoint splits & `10..12` leaves,
    compact `tag 36` / `tag 37` with 4-bit `P[16]` & 8-bit `b_cut` ratio, `512`-bit hex chunks). -/
def dn1_v3 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | n + 1, v, acc =>
    if (v &&& 1) == 0 then
      dn1_v3 n (v >>> 3) ((40 + ((v >>> 1) &&& 3)) :: acc)
    else
      let c2 := (v >>> 1) &&& 3
      if c2 < 3 then
        dn1_v3 n (v >>> 3) ((10 + c2) :: acc)
      else
        let sub := (v >>> 3) &&& 3
        if sub == 0 then
          dn1_v3 n (v >>> 13) ((33 ||| (((v >>> 5) &&& 255) <<< 6)) :: acc)
        else if sub == 1 then
          dn1_v3 n (v >>> 13) ((34 ||| (((v >>> 5) &&& 255) <<< 6)) :: acc)
        else if sub == 2 then
          let pi := (v >>> 5) &&& 15
          let v1 := v >>> 9
          let (bmode, bval, v2) :=
            if (v1 &&& 1) == 1 then
              (1, (v1 >>> 1) &&& 32767, v1 >>> 16)
            else if ((v1 >>> 1) &&& 1) == 0 then
              (0, 256, v1 >>> 2)
            else
              (0, (v1 >>> 2) &&& 255, v1 >>> 10)
          let (lb1, fk1, v3) :=
            if (v2 &&& 1) == 0 then (31, 0, v2 >>> 1)
            else
              let l := (v2 >>> 1) &&& 31
              if ((v2 >>> 6) &&& 1) == 0 then (l, 3, v2 >>> 7)
              else (l, (v2 >>> 7) &&& 3, v2 >>> 9)
          let (lb2, fk2, v4) :=
            if (v3 &&& 1) == 0 then (31, 0, v3 >>> 1)
            else
              let l := (v3 >>> 1) &&& 31
              if ((v3 >>> 6) &&& 1) == 0 then (l, 3, v3 >>> 7)
              else (l, (v3 >>> 7) &&& 3, v3 >>> 9)
          let w := 36 ||| (pi <<< 6) ||| (lb1 <<< 10) ||| (fk1 <<< 15) |||
            (lb2 <<< 17) ||| (fk2 <<< 22) ||| (bmode <<< 24) ||| (bval <<< 25)
          dn1_v3 n v4 (w :: acc)
        else
          let ext := (v >>> 5) &&& 7
          let v0 := v >>> 8
          if ext == 0 then
            dn1_v3 n v0 (13 :: acc)
          else if ext == 1 then
            dn1_v3 n (v0 >>> 4) ((14 + (v0 &&& 15)) :: acc)
          else if ext == 2 then
            let pi := v0 &&& 15
            let v1 := v0 >>> 4
            let (m, v2) := if (v1 &&& 1) == 0 then (255, v1 >>> 1) else ((v1 >>> 1) &&& 255, v1 >>> 9)
            let (lb1, fk1, v3) :=
              if (v2 &&& 1) == 0 then (31, 0, v2 >>> 1)
              else
                let l := (v2 >>> 1) &&& 31
                if ((v2 >>> 6) &&& 1) == 0 then (l, 3, v2 >>> 7)
                else (l, (v2 >>> 7) &&& 3, v2 >>> 9)
            let w := 37 ||| (pi <<< 6) ||| (lb1 <<< 10) ||| (fk1 <<< 15) ||| (m <<< 17)
            dn1_v3 n v3 (w :: acc)
          else if ext == 3 then
            let tg := v0 &&& 3
            let mid := (v0 >>> 2) &&& 32767
            dn1_v3 n (v0 >>> 17) ((tg ||| (mid <<< 6)) :: acc)
          else if ext == 4 then
            dn1_v3 n (v0 >>> 42) ((30 ||| ((v0 &&& 4398046511103) <<< 6)) :: acc)
          else if ext == 5 then
            dn1_v3 n (v0 >>> 42) ((31 ||| ((v0 &&& 4398046511103) <<< 6)) :: acc)
          else if ext == 6 then
            dn1_v3 n (v0 >>> 50) ((32 ||| ((v0 &&& 1125899906842623) <<< 6)) :: acc)
          else
            if (v0 &&& 1) == 0 then
              dn1_v3 n (v0 >>> 57) ((39 ||| (((v0 >>> 1) &&& 72057594037927935) <<< 6)) :: acc)
            else
              dn1_v3 n (v0 >>> 58) ((35 ||| (((v0 >>> 1) &&& 144115188075855871) <<< 6)) :: acc)

def dn_v3 (chunks : List (ℕ × ℕ)) : List ℕ :=
  chunks.foldr (fun p acc => dn1_v3 p.1 p.2 acc) []

end Koala6978.Jet4.Subcase2bSound24k_V2

end

-- merged module: Jet4_Subcase2bSound24k_Alpha
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bSound24k_Alpha

open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open K1_13 (Shape InBox)
open scoped BigOperators

private theorem nadd_eq_a (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub_eq_a (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul_eq_a (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv_eq_a (a b : ℕ) : Nat.div a b = a / b := rfl
@[inline] private def nmaxA (a b : ℕ) : ℕ := bif Nat.ble a b then b else a
private theorem nmaxA_eq (a b : ℕ) : nmaxA a b = max a b := by
  unfold nmaxA; cases hb : Nat.ble a b
  · simp only [Bool.cond_false]; have := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb); omega
  · simp only [Bool.cond_true]; have := Nat.le_of_ble_eq_true hb; omega

/-- Pure-`Nat.*` `evalBAGram` (avoids `Add`/`Mul`/`Sub` typeclass dispatch). -/
@[inline] def evalBAGramFast (G : BAGram) (pb pj pt qb qj qt : ℕ) : ℕ :=
  let up := Nat.sub pb pj
  let vp := Nat.sub pj (Nat.mul 3 pt)
  let uq := Nat.sub qb qj
  let vq := Nat.sub qj (Nat.mul 3 qt)
  Nat.add (Nat.add
    (Nat.mul up (Nat.add (Nat.add (Nat.mul G.g00 uq) (Nat.mul G.g01 vq)) (Nat.mul G.g02 qt)))
    (Nat.mul vp (Nat.add (Nat.add (Nat.mul G.g01 uq) (Nat.mul G.g11 vq)) (Nat.mul G.g12 qt))))
    (Nat.mul pt (Nat.add (Nat.add (Nat.mul G.g02 uq) (Nat.mul G.g12 vq)) (Nat.mul G.g22 qt)))

private theorem evalBAGramFast_eq (G : BAGram) (pb pj pt qb qj qt : ℕ) :
    evalBAGramFast G pb pj pt qb qj qt = evalBAGram G pb pj pt qb qj qt := by
  unfold evalBAGramFast evalBAGram; simp only [nadd_eq_a, nsub_eq_a, nmul_eq_a]

/-- Pure-`Nat.*` `slopeVal`. -/
def slopeValFast (k b j t : ℕ) : ℕ :=
  match k with
  | 0 => Nat.add (Nat.add b (Nat.mul 5 j)) (Nat.mul 9 t)
  | 1 => Nat.add (Nat.add b (Nat.mul 10 j)) (Nat.mul 18 t)
  | 2 => Nat.add (Nat.add b (Nat.mul 20 j)) (Nat.mul 35 t)
  | 3 => Nat.add (Nat.add (Nat.mul 2 b) (Nat.mul 5 j)) (Nat.mul 10 t)
  | 4 => Nat.add (Nat.add b (Nat.mul 3 j)) (Nat.mul 18 t)
  | 5 => Nat.add (Nat.add b (Nat.mul 8 j)) (Nat.mul 5 t)
  | 6 => Nat.add b (Nat.mul 5 j)
  | 7 => Nat.add b (Nat.mul 10 j)
  | 8 => Nat.add b (Nat.mul 16 j)
  | 9 => Nat.add b (Nat.mul 25 j)
  | 10 => Nat.add b (Nat.mul 40 j)
  | 11 => Nat.add b (Nat.mul 70 j)
  | 12 => Nat.add b (Nat.mul 2 j)
  | _ => b

private theorem slopeValFast_eq (k b j t : ℕ) : slopeValFast k b j t = slopeVal k b j t := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    unfold slopeValFast slopeVal; simp only [nadd_eq_a, nmul_eq_a]
  | k + 13 =>
    unfold slopeValFast slopeVal; rfl

/-- Precomputed per-subcone data for `checkAlphaAllN24kFast` (computed once per tile, not 14×!). -/
private structure SubPre24k where
  v0 : ℕ × ℕ × ℕ
  v1 : ℕ × ℕ × ℕ
  v2 : ℕ × ℕ × ℕ
  L0 : ℕ
  L1 : ℕ
  L2 : ℕ
  W0 : ℕ
  W1 : ℕ
  W2 : ℕ
  q00 : ℕ
  q11 : ℕ
  q22 : ℕ
  q01 : ℕ
  q02 : ℕ
  q12 : ℕ

@[inline] private def alphaMNN (cPos cNeg cQ Si Sm Wi Wm Qim : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul cNeg (Nat.add (Nat.mul Si Wm) (Nat.mul Sm Wi))) (Nat.mul cQ Qim))
    (Nat.mul cPos (Nat.mul Si Sm))

/-- Single-subcone check for `checkAlphaAllN24kFast`:
    1) Pure-`ℕ` linear fast-path (`74.9%`),
    2) Pure-`ℕ` all-nonneg `M_{im} ≥ 0` fast-path (`23.1%`),
    3) Fallback `checkCopos3` (`2.0%`) reusing precomputed `W0..W2`, `q00..q12` (zero `evalBAGram`!). -/
private def checkAlphaSub24k (scAN cPos cNeg cQ : ℕ) (MA1920 U0 scA : ℤ) (k aN aM : ℕ)
    (e : SubPre24k) : Bool :=
  let S0N := slopeValFast k e.v0.1 e.v0.2.1 e.v0.2.2
  let S1N := slopeValFast k e.v1.1 e.v1.2.1 e.v1.2.2
  let S2N := slopeValFast k e.v2.1 e.v2.2.1 e.v2.2.2
  bif Nat.ble (Nat.mul e.L0 scAN) (Nat.mul aM S0N) &&
      Nat.ble (Nat.mul e.L1 scAN) (Nat.mul aM S1N) &&
      Nat.ble (Nat.mul e.L2 scAN) (Nat.mul aM S2N) then
    true
  else
    bif alphaMNN cPos cNeg cQ S0N S0N e.W0 e.W0 e.q00 &&
        alphaMNN cPos cNeg cQ S1N S1N e.W1 e.W1 e.q11 &&
        alphaMNN cPos cNeg cQ S2N S2N e.W2 e.W2 e.q22 &&
        alphaMNN cPos cNeg cQ S0N S1N e.W0 e.W1 e.q01 &&
        alphaMNN cPos cNeg cQ S0N S2N e.W0 e.W2 e.q02 &&
        alphaMNN cPos cNeg cQ S1N S2N e.W1 e.W2 e.q12 then
      true
    else
      let aZ : ℤ := (aN : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := (e.W0 : ℤ); let W1 : ℤ := (e.W1 : ℤ); let W2 : ℤ := (e.W2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      checkCopos3
        (mkM S0 S0 W0 W0 (e.q00 : ℤ)) (mkM S1 S1 W1 W1 (e.q11 : ℤ)) (mkM S2 S2 W2 W2 (e.q22 : ℤ))
        (mkM S0 S1 W0 W1 (e.q01 : ℤ)) (mkM S0 S2 W0 W2 (e.q02 : ℤ)) (mkM S1 S2 W1 W2 (e.q12 : ℤ))

private def mkSubPre24k (G : BAGram) (g0 : Shape)
    (sc : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : SubPre24k :=
  let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
  let c0b := nmaxA v0.1 v0.2.1; let c1b := nmaxA v1.1 v1.2.1; let c2b := nmaxA v2.1 v2.2.1
  let L0 := evalBAGramFast G g0.b g0.j g0.t c0b v0.2.1 v0.2.2
  let L1 := evalBAGramFast G g0.b g0.j g0.t c1b v1.2.1 v1.2.2
  let L2 := evalBAGramFast G g0.b g0.j g0.t c2b v2.2.1 v2.2.2
  let W0 := Nat.add (Nat.add v0.1 (Nat.mul 5 v0.2.1)) (Nat.mul 9 v0.2.2)
  let W1 := Nat.add (Nat.add v1.1 (Nat.mul 5 v1.2.1)) (Nat.mul 9 v1.2.2)
  let W2 := Nat.add (Nat.add v2.1 (Nat.mul 5 v2.2.1)) (Nat.mul 9 v2.2.2)
  let q00 := evalBAGramFast G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2
  let q11 := evalBAGramFast G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2
  let q22 := evalBAGramFast G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2
  let q01 := evalBAGramFast G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2
  let q02 := evalBAGramFast G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2
  let q12 := evalBAGramFast G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2
  ⟨v0, v1, v2, L0, L1, L2, W0, W1, W2, q00, q11, q22, q01, q02, q12⟩

private def checkAlphaGo24k (W_lo MA_u MA1920N cQ : ℕ) (MA1920 U0 scA : ℤ)
    (subPre : List SubPre24k) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | k, aN :: aRest, gO :: gRest =>
    bif Nat.beq aN 0 || !(Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)) then false
    else
      let aM := Nat.mul aN MA1920N
      let cPos := Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) aM
      let cNeg := Nat.mul aM SCALE_A
      bif subPre.all (checkAlphaSub24k SCALE_A cPos cNeg cQ MA1920 U0 scA k aN aM) then
        checkAlphaGo24k W_lo MA_u MA1920N cQ MA1920 U0 scA subPre (Nat.add k 1) aRest gRest
      else false
  | _, _, _ => false

/-- Zero-`Array[i]!`, pure-`ℕ` linear + `mNonneg` fast-path `checkAlphaAllN` (precomputes 27 subcones once per tile!). -/
def checkAlphaAllN24kFast (W_lo MA_u : ℕ) (g0 : Shape) (G : BAGram)
    (gOwnRow : Array ℕ) (alpha_N : Array ℕ) : Bool :=
  if alpha_N.size != 14 || gOwnRow.size != 14 then false
  else
    let MA1920N := Nat.mul (Nat.mul 1920 MA_u) CAP_UNIT
    let cQ := Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A)
    checkAlphaGo24k W_lo MA_u MA1920N cQ (MA1920N : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
      (subcones27.toList.map (mkSubPre24k G g0)) 0 alpha_N.toList gOwnRow.toList

private theorem subcones27_props_a :
    ∀ idx : Fin 27,
      let sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
      let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
      (3 * v0.2.2 ≤ v0.2.1 ∧ 3 * v1.2.2 ≤ v1.2.1 ∧ 3 * v2.2.2 ≤ v2.2.1) ∧
      (sc.1 = 0 → v0.2.1 ≤ v0.1 ∧ v1.2.1 ≤ v1.1 ∧ v2.2.1 ≤ v2.1) ∧
      (sc.1 ≠ 0 → v0.1 ≤ v0.2.1 ∧ v1.1 ≤ v1.2.1 ∧ v2.1 ≤ v2.2.1) := by
  decide

private theorem evalBAGram_lin_comb_3_a (G : BAGram)
    {g0b g0j g0t pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    6 * evalBAGram G g0b g0j g0t pb pj pt =
      x * evalBAGram G g0b g0j g0t c0b c0j c0t +
      y * evalBAGram G g0b g0j g0t c1b c1j c1t +
      z * evalBAGram G g0b g0j g0t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set ug : ℤ := ((g0b - g0j : ℕ) : ℤ)
  set vg : ℤ := ((g0j - 3 * g0t : ℕ) : ℤ)
  have hup : 6 * ((pb : ℤ) - pj) = x * ((c0b : ℤ) - c0j) + y * ((c1b : ℤ) - c1j) + z * ((c2b : ℤ) - c2j) := by linarith
  have hvp : 6 * ((pj : ℤ) - 3 * pt) = x * ((c0j : ℤ) - 3 * c0t) + y * ((c1j : ℤ) - 3 * c1t) + z * ((c2j : ℤ) - 3 * c2t) := by linarith
  linear_combination
    (ug * G.g00 + vg * G.g01 + (g0t : ℤ) * G.g02) * hup +
    (ug * G.g01 + vg * G.g11 + (g0t : ℤ) * G.g12) * hvp +
    (ug * G.g02 + vg * G.g12 + (g0t : ℤ) * G.g22) * ht

private theorem evalBAGram_quad_comb_3_a (G : BAGram)
    {pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    36 * evalBAGram G pb pj pt pb pj pt =
      x * x * evalBAGram G c0b c0j c0t c0b c0j c0t +
      y * y * evalBAGram G c1b c1j c1t c1b c1j c1t +
      z * z * evalBAGram G c2b c2j c2t c2b c2j c2t +
      2 * x * y * evalBAGram G c0b c0j c0t c1b c1j c1t +
      2 * x * z * evalBAGram G c0b c0j c0t c2b c2j c2t +
      2 * y * z * evalBAGram G c1b c1j c1t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set up : ℤ := (pb : ℤ) - pj; set vp : ℤ := (pj : ℤ) - 3 * pt
  set u0 : ℤ := (c0b : ℤ) - c0j; set v0 : ℤ := (c0j : ℤ) - 3 * c0t
  set u1 : ℤ := (c1b : ℤ) - c1j; set v1 : ℤ := (c1j : ℤ) - 3 * c1t
  set u2 : ℤ := (c2b : ℤ) - c2j; set v2 : ℤ := (c2j : ℤ) - 3 * c2t
  have hup : 6 * up = x * u0 + y * u1 + z * u2 := by dsimp [up, u0, u1, u2]; linarith
  have hvp : 6 * vp = x * v0 + y * v1 + z * v2 := by dsimp [vp, v0, v1, v2]; linarith
  have htp : 6 * (pt : ℤ) = x * c0t + y * c1t + z * c2t := ht
  change 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
    (x : ℤ) * x * (u0 * (G.g00 * u0 + G.g01 * v0 + G.g02 * c0t) +
      v0 * (G.g01 * u0 + G.g11 * v0 + G.g12 * c0t) +
      c0t * (G.g02 * u0 + G.g12 * v0 + G.g22 * c0t)) +
    (y : ℤ) * y * (u1 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v1 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c1t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    (z : ℤ) * z * (u2 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v2 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c2t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * x * y * (u0 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v0 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c0t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    2 * x * z * (u0 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v0 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c0t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * y * z * (u1 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v1 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c1t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t))
  have hlhs : 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
      (6 * up) * (G.g00 * (6 * up) + G.g01 * (6 * vp) + G.g02 * (6 * pt)) +
      (6 * vp) * (G.g01 * (6 * up) + G.g11 * (6 * vp) + G.g12 * (6 * pt)) +
      (6 * pt) * (G.g02 * (6 * up) + G.g12 * (6 * vp) + G.g22 * (6 * pt)) := by ring
  rw [hlhs, hup, hvp, htp]
  ring

private theorem alphaMNN_sound {scAN cPos cNeg cQ MA1920N W_lo aN Si Sm Wi Wm Qim : ℕ}
    (hcPos : cPos = 2 * W_lo * aN * (aN * MA1920N))
    (hcNeg : cNeg = aN * MA1920N * scAN)
    (hcQ : cQ = 2 * W_lo * (scAN * scAN))
    (h : alphaMNN cPos cNeg cQ Si Sm Wi Wm Qim = true) :
    (0 : ℤ) ≤ (MA1920N : ℤ) * (2 * (W_lo : ℤ) * (aN : ℤ) * (aN : ℤ) * (Si : ℤ) * (Sm : ℤ) -
      (aN : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ))) -
      2 * (W_lo : ℤ) * (scAN : ℤ) * (scAN : ℤ) * (Qim : ℤ) := by
  unfold alphaMNN at h
  simp only [nadd_eq_a, nmul_eq_a] at h
  rw [hcPos, hcNeg, hcQ] at h
  have hle : aN * MA1920N * scAN * (Si * Wm + Sm * Wi) + 2 * W_lo * (scAN * scAN) * Qim ≤
      2 * W_lo * aN * (aN * MA1920N) * (Si * Sm) := Nat.le_of_ble_eq_true h
  have hleZ : (aN : ℤ) * (MA1920N : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ)) +
      2 * (W_lo : ℤ) * ((scAN : ℤ) * (scAN : ℤ)) * (Qim : ℤ) ≤
      2 * (W_lo : ℤ) * (aN : ℤ) * ((aN : ℤ) * (MA1920N : ℤ)) * ((Si : ℤ) * (Sm : ℤ)) := by
    exact_mod_cast hle
  have hgoal : (MA1920N : ℤ) * (2 * (W_lo : ℤ) * (aN : ℤ) * (aN : ℤ) * (Si : ℤ) * (Sm : ℤ) -
      (aN : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ))) -
      2 * (W_lo : ℤ) * (scAN : ℤ) * (scAN : ℤ) * (Qim : ℤ) =
      2 * (W_lo : ℤ) * (aN : ℤ) * ((aN : ℤ) * (MA1920N : ℤ)) * ((Si : ℤ) * (Sm : ℤ)) -
      ((aN : ℤ) * (MA1920N : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ)) +
       2 * (W_lo : ℤ) * ((scAN : ℤ) * (scAN : ℤ)) * (Qim : ℤ)) := by ring
  rw [hgoal]
  exact sub_nonneg.mpr hleZ

private theorem quad_of_all_nonneg {m00 m11 m22 m01 m02 m12 x y z : ℤ}
    (h00 : 0 ≤ m00) (h11 : 0 ≤ m11) (h22 : 0 ≤ m22)
    (h01 : 0 ≤ m01) (h02 : 0 ≤ m02) (h12 : 0 ≤ m12)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ m00 * x * x + m11 * y * y + m22 * z * z + 2 * m01 * x * y + 2 * m02 * x * z + 2 * m12 * y * z :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg h00 hx) hx)
    (mul_nonneg (mul_nonneg h11 hy) hy))
    (mul_nonneg (mul_nonneg h22 hz) hz))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h01) hx) hy))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h02) hx) hz))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h12) hy) hz)

private theorem and3_eq_true {b1 b2 b3 : Bool} (h : (b1 && b2 && b3) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

private theorem and6_eq_true {b1 b2 b3 b4 b5 b6 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp_all

private theorem checkAlphaSub24k_core_sound {scAN cPos cNeg cQ aM MA1920N W_lo k aN : ℕ}
    (haM : aM = aN * MA1920N)
    (hcPos : cPos = 2 * W_lo * aN * (aN * MA1920N))
    (hcNeg : cNeg = aN * MA1920N * scAN)
    (hcQ : cQ = 2 * W_lo * (scAN * scAN))
    (e : SubPre24k)
    (hmem : checkAlphaSub24k scAN cPos cNeg cQ (MA1920N : ℤ) (W_lo : ℤ) (scAN : ℤ) k aN aM e = true) :
    let S0N := slopeVal k e.v0.1 e.v0.2.1 e.v0.2.2
    let S1N := slopeVal k e.v1.1 e.v1.2.1 e.v1.2.2
    let S2N := slopeVal k e.v2.1 e.v2.2.1 e.v2.2.2
    (e.L0 * scAN ≤ aN * S0N * MA1920N ∧
     e.L1 * scAN ≤ aN * S1N * MA1920N ∧
     e.L2 * scAN ≤ aN * S2N * MA1920N) ∨
    (∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      let aZ : ℤ := (aN : ℤ); let MA1920 : ℤ := (MA1920N : ℤ)
      let U0 : ℤ := (W_lo : ℤ); let scA : ℤ := (scAN : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := (e.W0 : ℤ); let W1 : ℤ := (e.W1 : ℤ); let W2 : ℤ := (e.W2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      0 ≤ mkM S0 S0 W0 W0 (e.q00 : ℤ) * x * x + mkM S1 S1 W1 W1 (e.q11 : ℤ) * y * y +
        mkM S2 S2 W2 W2 (e.q22 : ℤ) * z * z +
        2 * mkM S0 S1 W0 W1 (e.q01 : ℤ) * x * y + 2 * mkM S0 S2 W0 W2 (e.q02 : ℤ) * x * z +
        2 * mkM S1 S2 W1 W2 (e.q12 : ℤ) * y * z) := by
  unfold checkAlphaSub24k at hmem; dsimp only at hmem
  simp only [slopeValFast_eq] at hmem
  set S0N := slopeVal k e.v0.1 e.v0.2.1 e.v0.2.2
  set S1N := slopeVal k e.v1.1 e.v1.2.1 e.v1.2.2
  set S2N := slopeVal k e.v2.1 e.v2.2.1 e.v2.2.2
  cases hlin : (Nat.ble (Nat.mul e.L0 scAN) (Nat.mul aM S0N) &&
      Nat.ble (Nat.mul e.L1 scAN) (Nat.mul aM S1N) &&
      Nat.ble (Nat.mul e.L2 scAN) (Nat.mul aM S2N))
  · rw [hlin] at hmem; simp only [Bool.cond_false] at hmem
    right
    cases hnn : (alphaMNN cPos cNeg cQ S0N S0N e.W0 e.W0 e.q00 &&
        alphaMNN cPos cNeg cQ S1N S1N e.W1 e.W1 e.q11 &&
        alphaMNN cPos cNeg cQ S2N S2N e.W2 e.W2 e.q22 &&
        alphaMNN cPos cNeg cQ S0N S1N e.W0 e.W1 e.q01 &&
        alphaMNN cPos cNeg cQ S0N S2N e.W0 e.W2 e.q02 &&
        alphaMNN cPos cNeg cQ S1N S2N e.W1 e.W2 e.q12)
    · rw [hnn] at hmem; simp only [Bool.cond_false] at hmem
      intro x y z hx hy hz
      exact checkCopos3_sound hx hy hz hmem
    · obtain ⟨h00, h11, h22, h01, h02, h12⟩ := and6_eq_true hnn
      intro x y z hx hy hz
      exact quad_of_all_nonneg
        (alphaMNN_sound hcPos hcNeg hcQ h00) (alphaMNN_sound hcPos hcNeg hcQ h11)
        (alphaMNN_sound hcPos hcNeg hcQ h22) (alphaMNN_sound hcPos hcNeg hcQ h01)
        (alphaMNN_sound hcPos hcNeg hcQ h02) (alphaMNN_sound hcPos hcNeg hcQ h12) hx hy hz
  · left
    obtain ⟨h0, h1, h2⟩ := and3_eq_true hlin
    simp only [nmul_eq_a] at h0 h1 h2
    rw [haM] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h0
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h1
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h2

private theorem checkAlphaSub24k_sound (G : BAGram) (g0 : Shape) (MA1920N W_lo k aN : ℕ)
    (sc : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (hmem : checkAlphaSub24k SCALE_A (Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) (Nat.mul aN MA1920N))
      (Nat.mul (Nat.mul aN MA1920N) SCALE_A) (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
      (MA1920N : ℤ) (W_lo : ℤ) (SCALE_A : ℤ) k aN (Nat.mul aN MA1920N)
      (mkSubPre24k G g0 sc) = true) :
    let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
    let c0b := max v0.1 v0.2.1; let c1b := max v1.1 v1.2.1; let c2b := max v2.1 v2.2.1
    let S0N := slopeVal k v0.1 v0.2.1 v0.2.2
    let S1N := slopeVal k v1.1 v1.2.1 v1.2.2
    let S2N := slopeVal k v2.1 v2.2.1 v2.2.2
    (evalBAGram G g0.b g0.j g0.t c0b v0.2.1 v0.2.2 * SCALE_A ≤ aN * S0N * MA1920N ∧
     evalBAGram G g0.b g0.j g0.t c1b v1.2.1 v1.2.2 * SCALE_A ≤ aN * S1N * MA1920N ∧
     evalBAGram G g0.b g0.j g0.t c2b v2.2.1 v2.2.2 * SCALE_A ≤ aN * S2N * MA1920N) ∨
    (∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      let aZ : ℤ := (aN : ℤ); let MA1920 : ℤ := (MA1920N : ℤ)
      let U0 : ℤ := (W_lo : ℤ); let scA : ℤ := (SCALE_A : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := ((v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ) : ℤ)
      let W1 : ℤ := ((v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ) : ℤ)
      let W2 : ℤ := ((v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ) : ℤ)
      let q00 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℤ)
      let q11 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℤ)
      let q22 : ℤ := (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let q01 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℤ)
      let q02 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let q12 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      0 ≤ mkM S0 S0 W0 W0 q00 * x * x + mkM S1 S1 W1 W1 q11 * y * y + mkM S2 S2 W2 W2 q22 * z * z +
        2 * mkM S0 S1 W0 W1 q01 * x * y + 2 * mkM S0 S2 W0 W2 q02 * x * z +
        2 * mkM S1 S2 W1 W2 q12 * y * z) := by
  have h := checkAlphaSub24k_core_sound (by simp only [nmul_eq_a]) (by simp only [nmul_eq_a])
    (by simp only [nmul_eq_a]) (by simp only [nmul_eq_a]) (mkSubPre24k G g0 sc) hmem
  simpa only [mkSubPre24k, evalBAGramFast_eq, nmaxA_eq, nadd_eq_a, nmul_eq_a] using h

private theorem checkAlphaGo24k_sound (W_lo MA_u MA1920N cQ : ℕ) (MA1920 U0 scA : ℤ)
    (subPre : List SubPre24k) :
    ∀ k (la lg : List ℕ) (_hlen : la.length = lg.length),
      checkAlphaGo24k W_lo MA_u MA1920N cQ MA1920 U0 scA subPre k la lg = true →
      ∀ (i : ℕ) (hi : i < la.length),
        0 < la[i] ∧ lg[i]'(by omega) * 1000 ≤ la[i] * MA_u ∧
        ∀ e ∈ subPre, checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) la[i]) (Nat.mul la[i] MA1920N))
          (Nat.mul (Nat.mul la[i] MA1920N) SCALE_A) cQ MA1920 U0 scA
          (k + i) la[i] (Nat.mul la[i] MA1920N) e = true := by
  intro k la
  induction la generalizing k with
  | nil => intro lg _ _ i hi; simp at hi
  | cons aN aRest ih =>
    intro lg hlen hcur i hi
    cases lg with
    | nil => simp at hlen
    | cons gO gRest =>
      unfold checkAlphaGo24k at hcur; dsimp only at hcur
      cases hbad : (Nat.beq aN 0 || !(Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)))
      · rw [hbad] at hcur; simp only [Bool.cond_false] at hcur
        have haN_pos : 0 < aN := by
          by_contra h0
          have hbe : Nat.beq aN 0 = true := by simp [show aN = 0 by omega]
          rw [hbe] at hbad; simp at hbad
        have hgO_le : gO * 1000 ≤ aN * MA_u := by
          by_contra hlt
          have hbf : Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u) = false := by
            cases hb : Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)
            · rfl
            · exfalso; simp only [nmul_eq_a] at hb; exact hlt (Nat.le_of_ble_eq_true hb)
          rw [hbf] at hbad; simp at hbad
        cases hok_sub : subPre.all (checkAlphaSub24k SCALE_A
            (Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) (Nat.mul aN MA1920N))
            (Nat.mul (Nat.mul aN MA1920N) SCALE_A) cQ MA1920 U0 scA k aN (Nat.mul aN MA1920N))
        · rw [hok_sub] at hcur; simp at hcur
        · rw [hok_sub] at hcur; simp only [Bool.cond_true] at hcur
          cases i with
          | zero =>
            refine ⟨haN_pos, hgO_le, fun e he => ?_⟩
            simpa only [Nat.add_zero, List.getElem_cons_zero] using List.all_eq_true.mp hok_sub e he
          | succ i' =>
            have hrec := ih (Nat.add k 1) gRest (by simp at hlen; exact hlen) hcur i' (by simp at hi; omega)
            simpa only [List.getElem_cons_succ, nadd_eq_a, show k + 1 + i' = k + (i' + 1) by omega] using hrec
      · rw [hbad] at hcur; simp at hcur

private theorem isRelPrime_of_irreducible_not_dvd_a {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Irreducible p) (hndiv : ¬ (p ∣ f)) : IsRelPrime p f := by
  intro d hdp hdf
  obtain ⟨c, hc⟩ := hdp
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso
    obtain ⟨u, rfl⟩ := hcu
    have hpd : p ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndiv (hpd.trans hdf)

private theorem shape4_pos_of_irreducible_a {k : Type*} [Field k] {f : MvPolynomial (Fin 4) k} (hf : Irreducible f) :
    0 < (shape4 f).b + (shape4 f).j + (shape4 f).t := by
  by_contra h0
  have hb0 : (shape4 f).b = 0 := by omega
  have htd0 : f.totalDegree = 0 := hb0
  have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hfC; exact hf.ne_zero hfC
  have hu : IsUnit f := by rw [hfC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
  exact hf.not_isUnit hu

private theorem checkAlphaAllN24kFast_irred {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hsz_a : alpha_N.size = 14) (hsz_g : gOwnRow.size = 14)
    (hall : ∀ (i : ℕ) (hi : i < alpha_N.toList.length),
      0 < alpha_N.toList[i] ∧ gOwnRow.toList[i]'(by simp [hsz_g]; simp [hsz_a] at hi; omega) * 1000 ≤ alpha_N.toList[i] * capW8000 W_lo ∧
      ∀ e ∈ subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)),
        checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) alpha_N.toList[i]) (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)))
          (Nat.mul (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) SCALE_A)
          (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
          ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
          i alpha_N.toList[i] (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) e = true)
    {q : MvPolynomial (Fin 4) k} (hq : Irreducible q) (hndiv : ¬ (ctx.g0 ∣ q)) (hqt : (shape4 q).t ≤ 4320)
    (kIdx : ℕ) (hk : kIdx < 14) :
    SCALE_A * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) ≤
      alpha_N[kIdx]! * slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M := by
  set MA_u := capW8000 W_lo
  set MA1920 := 1920 * MA_u * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set aN := alpha_N[kIdx]!
  set S := slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t
  set E := ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i
  set W := linWeight 1 5 9 (shape4 q)
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide); omega
  have hk' : kIdx < alpha_N.toList.length := by simpa [hsz_a] using hk
  obtain ⟨haN_pos', hown_le', hsub_ok⟩ := hall kIdx hk'
  have ha_eq : aN = alpha_N.toList[kIdx]'hk' := by
    dsimp [aN]; rw [getElem!_pos alpha_N kIdx (by omega : kIdx < alpha_N.size)]
  have hg_eq : gOwnRow[kIdx]! = gOwnRow.toList[kIdx]'(by simpa [hsz_g] using hk) := by
    rw [getElem!_pos gOwnRow kIdx (by omega : kIdx < gOwnRow.size)]; rfl
  have haN_pos : 0 < aN := by rw [ha_eq]; exact haN_pos'
  have hown_le : gOwnRow[kIdx]! * 1000 ≤ aN * MA_u := by rw [ha_eq, hg_eq]; exact hown_le'
  by_cases hWlt : W < W_lo
  · have hgo := hgOwn.2 q hq hWlt hqt kIdx hk
    have hmul : SCALE_A * E * MA_u ≤ aN * S * ctx.M * MA_u := by
      calc SCALE_A * E * MA_u
          = 1000 * (1000000 * E) * MA_u := by unfold SCALE_A; ring
        _ ≤ 1000 * (gOwnRow[kIdx]! * S * CAP_UNIT) * MA_u :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgo)
        _ = (gOwnRow[kIdx]! * 1000) * S * (MA_u * CAP_UNIT) := by ring
        _ ≤ (aN * MA_u) * S * ctx.M :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hown_le) hM
        _ = aN * S * ctx.M * MA_u := by ring
    exact Nat.le_of_mul_le_mul_right hmul hMA_pos
  · have hWge : W_lo ≤ W := by omega
    by_cases hE0 : E = 0
    · rw [hE0, mul_zero]; exact Nat.zero_le _
    have hE_pos : 0 < E := Nat.pos_of_ne_zero hE0
    have hS_pos : 0 < S := by
      have hex : ∃ i ∈ ctx.T, 0 < ctx.vP i q * ctx.w i := by
        by_contra hno; push Not at hno
        exact hE0 (Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hno i hi))
      obtain ⟨i0, hi0, hpos0⟩ := hex
      have hvpos : 0 < ctx.vP i0 q := Nat.pos_of_mul_pos_right hpos0
      have hqP : q ∈ ctx.P i0 := by
        by_contra hnm; have := ctx.vP_zero_of_not_mem i0 hi0 q hnm; omega
      have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 q hqP hq.ne_zero
      dsimp only [S]; unfold slopeVal; split <;> omega
    obtain ⟨idx, x, y, z, hsc0, hsc1, h6b, h6j, h6t⟩ := cone_decomp_27
      (shape4 q).b (shape4 q).j (shape4 q).t
      (shape4_three_t_le_j q) (shape4_j_le_two_b_add_t q) (shape4_pos_of_irreducible_a hq)
    set sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
    have hsc_mem : sc ∈ subcones27.toList := Array.getElem_mem_toList (idx.isLt.trans_le (by decide))
    have hmem := hsub_ok (mkSubPre24k G g0B sc) (List.mem_map_of_mem hsc_mem)
    rw [← ha_eq] at hmem
    have hbranch := checkAlphaSub24k_sound G g0B MA1920 W_lo kIdx aN sc hmem
    obtain ⟨⟨h0t, h1t, h2t⟩, hsc0v, hsc1v⟩ := subcones27_props_a idx
    set v0 := sc.2.1; set v1 := sc.2.2.1; set v2 := sc.2.2.2
    set c0b := max v0.1 v0.2.1; set c1b := max v1.1 v1.2.1; set c2b := max v2.1 v2.2.1
    have h6cb : 6 * (chShape (shape4 q)).b = x * c0b + y * c1b + z * c2b := by
      unfold chShape
      by_cases h0 : sc.1 = 0
      · have hjb := hsc0 h0; have ⟨hv0, hv1, hv2⟩ := hsc0v h0
        rw [max_eq_left hjb, show c0b = v0.1 from max_eq_left hv0,
            show c1b = v1.1 from max_eq_left hv1, show c2b = v2.1 from max_eq_left hv2]; exact h6b
      · have hbj := hsc1 h0; have ⟨hv0, hv1, hv2⟩ := hsc1v h0
        rw [max_eq_right hbj, show c0b = v0.2.1 from max_eq_right hv0,
            show c1b = v1.2.1 from max_eq_right hv1, show c2b = v2.2.1 from max_eq_right hv2]; exact h6j
    have h6S : 6 * S = x * slopeVal kIdx v0.1 v0.2.1 v0.2.2 +
        y * slopeVal kIdx v1.1 v1.2.1 v1.2.2 + z * slopeVal kIdx v2.1 v2.2.1 v2.2.2 := by
      calc 6 * S = slopeVal kIdx (6 * (shape4 q).b) (6 * (shape4 q).j) (6 * (shape4 q).t) :=
            (slopeVal_mul kIdx 6 _ _ _).symm
        _ = slopeVal kIdx (x * v0.1 + y * v1.1 + z * v2.1)
              (x * v0.2.1 + y * v1.2.1 + z * v2.2.1) (x * v0.2.2 + y * v1.2.2 + z * v2.2.2) := by
            rw [h6b, h6j, h6t]
        _ = _ := by rw [slopeVal_add, slopeVal_add, slopeVal_mul, slopeVal_mul, slopeVal_mul]
    have h6W : 6 * W = x * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2) +
        y * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2) + z * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2) := by
      dsimp only [W]; unfold linWeight; linarith [h6b, h6j, h6t]
    have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) hthi_pos
    have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
    have hq_ch : (chShape (shape4 q)).j ≤ (chShape (shape4 q)).b ∧
        3 * (chShape (shape4 q)).t ≤ (chShape (shape4 q)).j := chShape_chamber (shape4_three_t_le_j q)
    rcases hbranch with ⟨hL0', hL1', hL2'⟩ | hcop_all
    · have hlin_comb := evalBAGram_lin_comb_3_a G (g0b := g0B.b) (g0j := g0B.j) (g0t := g0B.t)
        hq_ch.1 hq_ch.2 (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t
        h6cb h6j h6t
      have hrel : IsRelPrime ctx.g0 q := isRelPrime_of_irreducible_not_dvd_a ctx.hg0_irred hndiv
      have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
        hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 q ctx.hg0_irred.ne_zero hq.ne_zero hrel
      have hE_le : 1920 * E ≤ evalBAGram G g0B.b g0B.j g0B.t
          (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t := by
        rw [evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ⟨hg0_ch.1, by omega⟩ hq_ch]
        have hsum_le : E ≤ ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc ctx.vP i q * ctx.w i = 1 * ctx.vP i q * ctx.w i := by ring
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        exact (Nat.mul_le_mul_left 1920 hsum_le).trans
          (hbent.trans (B_A_mono_left hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hch_g0))
      have htot : (6 * 1920) * (SCALE_A * E) ≤ (6 * 1920) * (aN * S * ctx.M) := by
        calc (6 * 1920) * (SCALE_A * E)
            = 6 * (1920 * E) * SCALE_A := by ring
          _ ≤ 6 * evalBAGram G g0B.b g0B.j g0B.t
                (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t * SCALE_A :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hE_le)
          _ = (x * evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 +
               y * evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 +
               z * evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2) * SCALE_A := by rw [hlin_comb]
          _ = x * (evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 * SCALE_A) +
              y * (evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 * SCALE_A) +
              z * (evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2 * SCALE_A) := by ring
          _ ≤ x * (aN * slopeVal kIdx v0.1 v0.2.1 v0.2.2 * MA1920) +
              y * (aN * slopeVal kIdx v1.1 v1.2.1 v1.2.2 * MA1920) +
              z * (aN * slopeVal kIdx v2.1 v2.2.1 v2.2.2 * MA1920) :=
              Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left x hL0') (Nat.mul_le_mul_left y hL1'))
                (Nat.mul_le_mul_left z hL2')
          _ = aN * (6 * S) * (1920 * (MA_u * CAP_UNIT)) := by dsimp [MA1920]; rw [h6S]; ring
          _ ≤ aN * (6 * S) * (1920 * ctx.M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hM)
          _ = (6 * 1920) * (aN * S * ctx.M) := by ring
      exact Nat.le_of_mul_le_mul_left htot (by decide)
    · have hcop := hcop_all (x : ℤ) (y : ℤ) (z : ℤ) (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)
      set Qq := evalBAGram G (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
        (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
      have hquad_comb := evalBAGram_quad_comb_3_a G hq_ch.1 hq_ch.2
        (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t h6cb h6j h6t
      have hcop_nat : W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
          MA1920 * W_lo * aN * aN * S * S := by
        have h6Sz : (6 : ℤ) * (S : ℤ) = (x : ℤ) * (slopeVal kIdx v0.1 v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * (slopeVal kIdx v1.1 v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * (slopeVal kIdx v2.1 v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast h6S
        have h6Wz : (6 : ℤ) * (W : ℤ) = (x : ℤ) * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ) +
            (y : ℤ) * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ) +
            (z : ℤ) * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ) := by exact_mod_cast h6W
        have h36Qz : (36 : ℤ) * (Qq : ℤ) =
            (x : ℤ) * x * (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * y * (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * z * (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * x * y * (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            2 * x * z * (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * y * z * (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast hquad_comb
        have h72 : (0 : ℤ) ≤ (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
            ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) := by
          have hid : (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
              ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) =
              (MA1920 : ℤ) * (2 * W_lo * aN * aN * ((6 : ℤ) * S) * ((6 : ℤ) * S) -
                2 * aN * SCALE_A * ((6 : ℤ) * S) * ((6 : ℤ) * W)) -
              2 * W_lo * SCALE_A * SCALE_A * ((36 : ℤ) * Qq) := by ring
          rw [hid, h6Sz, h6Wz, h36Qz]
          dsimp only at hcop
          linarith
        have hz : (W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
            MA1920 * W_lo * aN * aN * S * S := by linarith
        exact_mod_cast hz
      have hself : 1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) ≤ Qq := by
        by_cases ht0 : (shape4 q).t = 0
        · have hz : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hle1 := ctx.vP_row3_le_one i hi q hq ht0
            have : ctx.vP i q - 1 = 0 := by omega
            simp [this]
          rw [hz, mul_zero]; exact Nat.zero_le _
        · have ht_pos : 1 ≤ (shape4 q).t := by omega
          have ht_p : (shape4 q).t < K1.p := by
            have : 15000 < K1.p := by decide
            omega
          have hder_ne := (pderiv3_ne_zero_and_t ht_pos ht_p).1
          have hrel := isRelPrime_pderiv3 hq ht_pos ht_p
          have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
            hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q (MvPolynomial.pderiv 3 q) hq.ne_zero hder_ne hrel
          have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i ≤
              ∑ i ∈ ctx.T, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i :=
            Finset.sum_le_sum fun i hi =>
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ctx.vP_deriv3 i hi q hq.ne_zero hder_ne))
          have hdp := shape4_pderiv3_le q
          have hdp_in : InBox (chShape (shape4 (MvPolynomial.pderiv 3 q))) (chShape (shape4 q)) := by
            refine ⟨max_le ((hdp.1.trans (Nat.sub_le _ _)).trans (le_max_left _ _))
                ((hdp.2.1.trans (Nat.sub_le _ _)).trans (le_max_right _ _)),
              hdp.2.1.trans (Nat.sub_le _ _), hdp.2.2.trans (Nat.sub_le _ _)⟩
          have hBA_le : B_A g0B (chShape (shape4 q)) (chShape (shape4 (MvPolynomial.pderiv 3 q))) ≤ Qq := by
            rw [show Qq = B_A g0B (chShape (shape4 q)) (chShape (shape4 q)) from
              evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hq_ch]
            exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hdp_in
          exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans hBA_le)
      have hcs_quad : 1920 * (E * E) ≤ ctx.M * Qq + 1920 * ctx.M * E := by
        have hcs := nat_weighted_cauchy_schwarz ctx.T (fun i => ctx.vP i q) ctx.w
        have hsq_eq : ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i =
            (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + E := by
          dsimp only [E]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hv0 : ctx.vP i q = 0
          · simp [hv0]
          · have hv1 : 1 ≤ ctx.vP i q := by omega
            zify [hv1]; ring
        have h1 : 1920 * (E * E) ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
          calc 1920 * (E * E) = 1920 * E ^ 2 := by ring
            _ ≤ 1920 * (ctx.M * ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i) := Nat.mul_le_mul_left 1920 hcs
            _ = ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
                rw [hsq_eq]; ring
        calc 1920 * (E * E)
            ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := h1
          _ ≤ ctx.M * (Qq + 1920 * E) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hself _)
          _ = ctx.M * Qq + 1920 * ctx.M * E := by ring
      have hMA1920_pos : 0 < MA1920 := by
        dsimp only [MA1920]; exact Nat.mul_pos (Nat.mul_pos (by decide) hMA_pos) (by decide)
      have hMA1920_le : MA1920 ≤ 1920 * ctx.M := by
        calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
          _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM
      have hscale_le : SCALE_A ≤ aN * S := by
        have h1 : (MA1920 * W_lo * aN * S) * SCALE_A ≤ (MA1920 * W_lo * aN * S) * (aN * S) := by
          calc (MA1920 * W_lo * aN * S) * SCALE_A
              = MA1920 * aN * SCALE_A * S * W_lo := by ring
            _ ≤ MA1920 * aN * SCALE_A * S * W := Nat.mul_le_mul_left _ hWge
            _ ≤ W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W := Nat.le_add_left _ _
            _ ≤ MA1920 * W_lo * aN * aN * S * S := hcop_nat
            _ = (MA1920 * W_lo * aN * S) * (aN * S) := by ring
        have hpos : 0 < MA1920 * W_lo * aN * S :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMA1920_pos hWlo_pos) haN_pos) hS_pos
        exact Nat.le_of_mul_le_mul_left h1 hpos
      by_contra hlt; push Not at hlt
      have hME : ctx.M < E := by
        have h1 : SCALE_A * ctx.M < SCALE_A * E :=
          (Nat.mul_le_mul_right ctx.M hscale_le).trans_lt hlt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hsub_le : 1920 * (E * (E - ctx.M)) ≤ ctx.M * Qq := by
        have : 1920 * (E * (E - ctx.M)) + 1920 * ctx.M * E = 1920 * (E * E) := by zify [hME.le]; ring
        omega
      have hQ_ub : W_lo * SCALE_A * SCALE_A * Qq ≤
          1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo) := by
        have h1 : W_lo * SCALE_A * SCALE_A * Qq ≤ MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) := by
          have hmul_sub : MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) =
              MA1920 * W_lo * aN * aN * S * S - MA1920 * aN * SCALE_A * S * W := by
            rw [Nat.mul_sub]; congr 1 <;> ring
          rw [hmul_sub]; exact Nat.le_sub_of_add_le hcop_nat
        have h2 : W_lo * aN * aN * S * S - aN * SCALE_A * S * W ≤
            W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hWge) _
        exact h1.trans (Nat.mul_le_mul hMA1920_le h2)
      have hchain : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) ≤
          (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) := by
        have hl : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) =
            W_lo * SCALE_A * SCALE_A * (1920 * (E * (E - ctx.M))) := by
          zify [hME.le, Nat.mul_le_mul_left SCALE_A hME.le]; ring
        have hr : (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) =
            ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) := by
          have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
          have hge2 : aN * SCALE_A * S * W_lo ≤ W_lo * aN * aN * S * S := by
            calc aN * SCALE_A * S * W_lo = W_lo * aN * S * SCALE_A := by ring
              _ ≤ W_lo * aN * S * (aN * S) := Nat.mul_le_mul_left _ hscale_le
              _ = W_lo * aN * aN * S * S := by ring
          zify [hge1, hge2]; ring
        rw [hl, hr]
        exact (Nat.mul_le_mul_left _ hsub_le).trans (by
          calc W_lo * SCALE_A * SCALE_A * (ctx.M * Qq) = ctx.M * (W_lo * SCALE_A * SCALE_A * Qq) := by ring
            _ ≤ ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) :=
                Nat.mul_le_mul_left _ hQ_ub)
      have hstep := Nat.le_of_mul_le_mul_left hchain (Nat.mul_pos (by decide) hWlo_pos)
      have hsub_lt : aN * S * ctx.M - SCALE_A * ctx.M < SCALE_A * E - SCALE_A * ctx.M := by
        have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
        omega
      have hstrict : (aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M) <
          (SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hsub_lt
      omega

theorem checkAlphaAllN24kFast_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (h : checkAlphaAllN24kFast W_lo (capW8000 W_lo) (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true) :
    alpha_N.size = 14 ∧ (∀ kIdx < 14, 0 < alpha_N[kIdx]!) ∧
    ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M := by
  unfold checkAlphaAllN24kFast at h
  have hsz_cond : ¬ (alpha_N.size != 14 || gOwnRow.size != 14) = true := by
    intro hb; rw [ite_eq_left hb] at h; simp at h
  rw [ite_eq_right hsz_cond] at h
  have hsz_a : alpha_N.size = 14 := by by_contra hne; exact hsz_cond (by simp [hne])
  have hsz_g : gOwnRow.size = 14 := by by_contra hne; exact hsz_cond (by simp [hne])
  have hMA_eq : Nat.mul (Nat.mul 1920 (capW8000 W_lo)) CAP_UNIT = 1920 * capW8000 W_lo * CAP_UNIT := by
    simp only [nmul_eq_a]
  rw [hMA_eq] at h
  have hall := checkAlphaGo24k_sound W_lo (capW8000 W_lo) (1920 * capW8000 W_lo * CAP_UNIT)
    (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
    ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
    (subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)))
    0 alpha_N.toList gOwnRow.toList (by simp [hsz_a, hsz_g]) h
  have hall0 : ∀ (i : ℕ) (hi : i < alpha_N.toList.length),
      0 < alpha_N.toList[i] ∧ gOwnRow.toList[i]'(by simp [hsz_g]; simp [hsz_a] at hi; omega) * 1000 ≤ alpha_N.toList[i] * capW8000 W_lo ∧
      ∀ e ∈ subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)),
        checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) alpha_N.toList[i]) (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)))
          (Nat.mul (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) SCALE_A)
          (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
          ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
          i alpha_N.toList[i] (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) e = true :=
    fun i hi => by simpa only [Nat.zero_add] using hall i hi
  refine ⟨hsz_a, fun kIdx hk => ?_, fun f hf0 hndiv hft => ?_⟩
  · have hk' : kIdx < alpha_N.toList.length := by simpa [hsz_a] using hk
    rw [getElem!_pos alpha_N kIdx (by omega : kIdx < alpha_N.size)]
    exact (hall0 kIdx hk').1
  · induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf0 rfl).elim
    | h₂ u hu =>
      intro kIdx _
      have hz : ∑ i ∈ ctx.T, ctx.vP i u * ctx.w i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnm : u ∉ ctx.P i := fun hmem => (ctx.hP i hi).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
        simp [ctx.vP_zero_of_not_mem i hi u hnm]
      rw [hz, mul_zero]; exact Nat.zero_le _
    | h₃ a p ha0 hp ih =>
      intro kIdx hk
      have hp_irred : Irreducible p := hp.irreducible
      have hndiv_a : ¬ (ctx.g0 ∣ a) := fun h => hndiv (dvd_mul_of_dvd_right h p)
      have hndiv_p : ¬ (ctx.g0 ∣ p) := fun h => hndiv (dvd_mul_of_dvd_left h a)
      have hsm := shape4_mul_eq hp_irred.ne_zero ha0
      have hat : (shape4 a).t ≤ 4320 := by have := hsm.2.2; omega
      have hpt : (shape4 p).t ≤ 4320 := by have := hsm.2.2; omega
      have h1 := ih ha0 hndiv_a hat kIdx hk
      have h2 := checkAlphaAllN24kFast_irred ctx hthi_pos hWlo_pos hbhi hjhi hthi hM hgOwn hsz_a hsz_g hall0 hp_irred hndiv_p hpt kIdx hk
      have hsum : ∑ i ∈ ctx.T, ctx.vP i (p * a) * ctx.w i =
          (∑ i ∈ ctx.T, ctx.vP i p * ctx.w i) + ∑ i ∈ ctx.T, ctx.vP i a * ctx.w i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ctx.vP_mul i hi p a hp_irred.ne_zero ha0, add_mul]
      have hslope : slopeVal kIdx (shape4 (p * a)).b (shape4 (p * a)).j (shape4 (p * a)).t =
          slopeVal kIdx (shape4 p).b (shape4 p).j (shape4 p).t +
          slopeVal kIdx (shape4 a).b (shape4 a).j (shape4 a).t := by
        rw [hsm.1, hsm.2.1, hsm.2.2]; exact slopeVal_add kIdx _ _ _ _ _ _
      rw [hsum, hslope, mul_add, mul_add, add_mul]
      exact Nat.add_le_add h2 h1

end Koala6978.Jet4.Subcase2bSound24k_Alpha

end

-- merged module: Jet4_Subcase2bSound24k_V4
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bSound24k_V4

open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_Alpha
open K1_13 (Shape InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank24000 (cap24000 maxOrder24000 layerNeed24000 symCount24000)
open scoped BigOperators

/-! # `V4-BC8` Fast Pure-`Nat` Bytecode Verifier for `m_p = 24000, s = 2, 69.76 (A = 179672, h ≤ 2350, D = 133421), shift = 1`

Locked constants:
- `LAYER_NEED_6976  = 724709925348046239`
- `NEED_SHIFT1_6976 = LAYER_NEED_6976 - symCount24000 = 722798583063412009`
- `NEED_EFF_SHIFT1  = 718975898494143549` (`NEED_EFF_SHIFT1 + 2 * S4_24000 = NEED_SHIFT1_6976`)
- `W_KILL_SHIFT1    = 535` (covers `W ≤ 534`)
- `capW24k w        = min (capW8000 w) 27356` (tiles clamp `W_cap := min W_raw 546` so
  `capW8000 W_cap ≤ capW8000 546 = 27356 = CAP_W24K_MAX` and `capW8000 W_cap ≤ capW24k ctx.CW`)
-/

/-! ## Section 1: Locked `69.76` `shift = 1` Constants & `capW24k` -/

def LAYER_NEED_6976 : ℕ := 724709925348046239
def NEED_SHIFT1_6976 : ℕ := LAYER_NEED_6976 - symCount24000
def NEED_EFF_SHIFT1 : ℕ := 718975898494143549
def W_KILL_SHIFT1 : ℕ := 535
def W_MAX_COVER_SHIFT1 : ℕ := 534
def W_CAP_EFF_MAX : ℕ := 546
def CAP_W24K_MAX : ℕ := 27356

def capW24k (w : ℕ) : ℕ := min (capW8000 w) CAP_W24K_MAX

theorem capW24k_mono : Monotone capW24k := fun _ _ h =>
  min_le_min_right _ (capW8000_mono h)

theorem capW8000_le_capW24k_of_le_551 {w1 w2 : ℕ} (h1 : w1 ≤ W_CAP_EFF_MAX) (h2 : w1 ≤ w2) :
    capW8000 w1 ≤ capW24k w2 :=
  le_min (capW8000_mono h2) ((capW8000_mono h1).trans (by decide : capW8000 W_CAP_EFF_MAX ≤ CAP_W24K_MAX))

theorem sum_Icc1_lt_of_sum_Icc3_lt_shift1 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    (h3 : ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_SHIFT1) :
    ∑ r ∈ Finset.Icc 1 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) <
      NEED_SHIFT1_6976 := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  have h1 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 1) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h2 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 2) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h3m : 3 ≤ maxOrder24000 := by decide
  have hsp : Finset.Icc 1 maxOrder24000 = insert 1 (insert 2 (Finset.Icc 3 maxOrder24000)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hneed : NEED_EFF_SHIFT1 + 2 * S4_24000 = NEED_SHIFT1_6976 := by decide
  omega

theorem sum_Icc1_le_of_sum_Icc1_lt_shift1 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {N : ℕ} (hN : N ≤ maxOrder24000)
    (h3 : ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_SHIFT1) :
    ∑ r ∈ Finset.Icc 1 N,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) <
      NEED_SHIFT1_6976 :=
  (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hN)).trans_lt
    (sum_Icc1_lt_of_sum_Icc3_lt_shift1 ctx h3)

/-! ## Section 2: Pure-`Nat.*` Fast Math Engine & Equivalence Lemmas -/

@[inline] def nmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b
@[inline] def nmax (a b : ℕ) : ℕ := bif Nat.ble a b then b else a
@[inline] def nlt (a b : ℕ) : Bool := Nat.ble (Nat.add a 1) b

private theorem ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h

private theorem ble_false_not_le {a b : ℕ} (h : Nat.ble a b = false) : ¬ (a ≤ b) :=
  Nat.not_le_of_gt (ble_false_lt h)

private theorem beq_false_ne {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

private theorem beq_true_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; cases h : Nat.ble a b
  · have hgt : b < a := ble_false_lt h
    simp [Nat.min_eq_right (le_of_lt hgt)]
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.min_eq_left hle]

private theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; cases h : Nat.ble a b
  · have hgt : b < a := ble_false_lt h
    simp [Nat.max_eq_left (le_of_lt hgt)]
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.max_eq_right hle]

private theorem nlt_eq (a b : ℕ) : nlt a b = decide (a < b) := by
  unfold nlt
  cases h : Nat.ble (Nat.add a 1) b
  · have : ¬ (a + 1 ≤ b) := ble_false_not_le h
    simp [show ¬ (a < b) by omega]
  · have : a + 1 ≤ b := Nat.le_of_ble_eq_true h
    simp [show a < b by omega]

private theorem nadd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nmod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def capW_blk0F (w : ℕ) : ℕ := (match Nat.ble w 15 with | true => (match Nat.ble w 7 with | true => (match Nat.ble w 3 with | true => (match Nat.ble w 1 with | true => (match Nat.ble w 0 with | true => 0 | false => 1) | false => (match Nat.ble w 2 with | true => 2 | false => 3)) | false => (match Nat.ble w 5 with | true => (match Nat.ble w 4 with | true => 4 | false => 5) | false => (match Nat.ble w 6 with | true => 6 | false => 7))) | false => (match Nat.ble w 11 with | true => (match Nat.ble w 9 with | true => (match Nat.ble w 8 with | true => 8 | false => 9) | false => (match Nat.ble w 10 with | true => 10 | false => 11)) | false => (match Nat.ble w 13 with | true => (match Nat.ble w 12 with | true => 12 | false => 13) | false => (match Nat.ble w 14 with | true => 14 | false => 15)))) | false => (match Nat.ble w 23 with | true => (match Nat.ble w 19 with | true => (match Nat.ble w 17 with | true => (match Nat.ble w 16 with | true => 16 | false => 17) | false => (match Nat.ble w 18 with | true => 18 | false => 19)) | false => (match Nat.ble w 21 with | true => (match Nat.ble w 20 with | true => 20 | false => 21) | false => (match Nat.ble w 22 with | true => 22 | false => 23))) | false => (match Nat.ble w 27 with | true => (match Nat.ble w 25 with | true => (match Nat.ble w 24 with | true => 24 | false => 25) | false => (match Nat.ble w 26 with | true => 26 | false => 27)) | false => (match Nat.ble w 29 with | true => (match Nat.ble w 28 with | true => 28 | false => 29) | false => (match Nat.ble w 30 with | true => 30 | false => 31)))))
private def capW_blk1F (w : ℕ) : ℕ := (match Nat.ble w 47 with | true => (match Nat.ble w 39 with | true => (match Nat.ble w 35 with | true => (match Nat.ble w 33 with | true => (match Nat.ble w 32 with | true => 32 | false => 33) | false => (match Nat.ble w 34 with | true => 34 | false => 35)) | false => (match Nat.ble w 37 with | true => (match Nat.ble w 36 with | true => 36 | false => 37) | false => (match Nat.ble w 38 with | true => 38 | false => 39))) | false => (match Nat.ble w 43 with | true => (match Nat.ble w 41 with | true => (match Nat.ble w 40 with | true => 40 | false => 41) | false => (match Nat.ble w 42 with | true => 42 | false => 43)) | false => (match Nat.ble w 45 with | true => (match Nat.ble w 44 with | true => 44 | false => 45) | false => (match Nat.ble w 46 with | true => 46 | false => 47)))) | false => (match Nat.ble w 55 with | true => (match Nat.ble w 51 with | true => (match Nat.ble w 49 with | true => (match Nat.ble w 48 with | true => 48 | false => 49) | false => (match Nat.ble w 50 with | true => 50 | false => 51)) | false => (match Nat.ble w 53 with | true => (match Nat.ble w 52 with | true => 52 | false => 53) | false => (match Nat.ble w 54 with | true => 54 | false => 55))) | false => (match Nat.ble w 59 with | true => (match Nat.ble w 57 with | true => (match Nat.ble w 56 with | true => 56 | false => 57) | false => (match Nat.ble w 58 with | true => 58 | false => 59)) | false => (match Nat.ble w 61 with | true => (match Nat.ble w 60 with | true => 60 | false => 140) | false => (match Nat.ble w 62 with | true => 220 | false => 300)))))
private def capW_blk2F (w : ℕ) : ℕ := (match Nat.ble w 79 with | true => (match Nat.ble w 71 with | true => (match Nat.ble w 67 with | true => (match Nat.ble w 65 with | true => (match Nat.ble w 64 with | true => 380 | false => 460) | false => (match Nat.ble w 66 with | true => 540 | false => 620)) | false => (match Nat.ble w 69 with | true => (match Nat.ble w 68 with | true => 700 | false => 780) | false => (match Nat.ble w 70 with | true => 860 | false => 940))) | false => (match Nat.ble w 75 with | true => (match Nat.ble w 73 with | true => (match Nat.ble w 72 with | true => 1020 | false => 1100) | false => (match Nat.ble w 74 with | true => 1180 | false => 1260)) | false => (match Nat.ble w 77 with | true => (match Nat.ble w 76 with | true => 1340 | false => 1420) | false => (match Nat.ble w 78 with | true => 1500 | false => 1580)))) | false => (match Nat.ble w 87 with | true => (match Nat.ble w 83 with | true => (match Nat.ble w 81 with | true => (match Nat.ble w 80 with | true => 1660 | false => 1740) | false => (match Nat.ble w 82 with | true => 1820 | false => 1900)) | false => (match Nat.ble w 85 with | true => (match Nat.ble w 84 with | true => 1980 | false => 2060) | false => (match Nat.ble w 86 with | true => 2140 | false => 2178))) | false => (match Nat.ble w 91 with | true => (match Nat.ble w 89 with | true => (match Nat.ble w 88 with | true => 2216 | false => 2254) | false => (match Nat.ble w 90 with | true => 2292 | false => 2293)) | false => (match Nat.ble w 93 with | true => (match Nat.ble w 92 with | true => 2294 | false => 2295) | false => (match Nat.ble w 94 with | true => 2296 | false => 2297)))))
private def capW_blk3F (w : ℕ) : ℕ := (match Nat.ble w 111 with | true => (match Nat.ble w 103 with | true => (match Nat.ble w 99 with | true => (match Nat.ble w 97 with | true => (match Nat.ble w 96 with | true => 2298 | false => 2299) | false => (match Nat.ble w 98 with | true => 2300 | false => 2301)) | false => (match Nat.ble w 101 with | true => (match Nat.ble w 100 with | true => 2302 | false => 2303) | false => (match Nat.ble w 102 with | true => 2304 | false => 2305))) | false => (match Nat.ble w 107 with | true => (match Nat.ble w 105 with | true => (match Nat.ble w 104 with | true => 2306 | false => 2307) | false => (match Nat.ble w 106 with | true => 2308 | false => 2309)) | false => (match Nat.ble w 109 with | true => (match Nat.ble w 108 with | true => 2310 | false => 2311) | false => (match Nat.ble w 110 with | true => 2312 | false => 2313)))) | false => (match Nat.ble w 119 with | true => (match Nat.ble w 115 with | true => (match Nat.ble w 113 with | true => (match Nat.ble w 112 with | true => 2314 | false => 2315) | false => (match Nat.ble w 114 with | true => 2316 | false => 2317)) | false => (match Nat.ble w 117 with | true => (match Nat.ble w 116 with | true => 2318 | false => 2319) | false => (match Nat.ble w 118 with | true => 2320 | false => 2321))) | false => (match Nat.ble w 123 with | true => (match Nat.ble w 121 with | true => (match Nat.ble w 120 with | true => 2322 | false => 2323) | false => (match Nat.ble w 122 with | true => 2324 | false => 2325)) | false => (match Nat.ble w 125 with | true => (match Nat.ble w 124 with | true => 2326 | false => 2327) | false => (match Nat.ble w 126 with | true => 2328 | false => 2329)))))
private def capW_blk4F (w : ℕ) : ℕ := (match Nat.ble w 143 with | true => (match Nat.ble w 135 with | true => (match Nat.ble w 131 with | true => (match Nat.ble w 129 with | true => (match Nat.ble w 128 with | true => 2330 | false => 2331) | false => (match Nat.ble w 130 with | true => 2332 | false => 2333)) | false => (match Nat.ble w 133 with | true => (match Nat.ble w 132 with | true => 2334 | false => 2335) | false => (match Nat.ble w 134 with | true => 2336 | false => 2337))) | false => (match Nat.ble w 139 with | true => (match Nat.ble w 137 with | true => (match Nat.ble w 136 with | true => 2338 | false => 2339) | false => (match Nat.ble w 138 with | true => 2340 | false => 2341)) | false => (match Nat.ble w 141 with | true => (match Nat.ble w 140 with | true => 2342 | false => 2343) | false => (match Nat.ble w 142 with | true => 2344 | false => 2345)))) | false => (match Nat.ble w 151 with | true => (match Nat.ble w 147 with | true => (match Nat.ble w 145 with | true => (match Nat.ble w 144 with | true => 2346 | false => 2347) | false => (match Nat.ble w 146 with | true => 2348 | false => 2349)) | false => (match Nat.ble w 149 with | true => (match Nat.ble w 148 with | true => 2360 | false => 2440) | false => (match Nat.ble w 150 with | true => 2520 | false => 2600))) | false => (match Nat.ble w 155 with | true => (match Nat.ble w 153 with | true => (match Nat.ble w 152 with | true => 2680 | false => 2760) | false => (match Nat.ble w 154 with | true => 2840 | false => 2920)) | false => (match Nat.ble w 157 with | true => (match Nat.ble w 156 with | true => 3000 | false => 3080) | false => (match Nat.ble w 158 with | true => 3160 | false => 3240)))))
private def capW_blk5F (w : ℕ) : ℕ := (match Nat.ble w 175 with | true => (match Nat.ble w 167 with | true => (match Nat.ble w 163 with | true => (match Nat.ble w 161 with | true => (match Nat.ble w 160 with | true => 3320 | false => 3400) | false => (match Nat.ble w 162 with | true => 3480 | false => 3560)) | false => (match Nat.ble w 165 with | true => (match Nat.ble w 164 with | true => 3640 | false => 3720) | false => (match Nat.ble w 166 with | true => 3800 | false => 3880))) | false => (match Nat.ble w 171 with | true => (match Nat.ble w 169 with | true => (match Nat.ble w 168 with | true => 3960 | false => 4040) | false => (match Nat.ble w 170 with | true => 4120 | false => 4200)) | false => (match Nat.ble w 173 with | true => (match Nat.ble w 172 with | true => 4280 | false => 4318) | false => (match Nat.ble w 174 with | true => 4356 | false => 4394)))) | false => (match Nat.ble w 183 with | true => (match Nat.ble w 179 with | true => (match Nat.ble w 177 with | true => (match Nat.ble w 176 with | true => 4432 | false => 4470) | false => (match Nat.ble w 178 with | true => 4508 | false => 4546)) | false => (match Nat.ble w 181 with | true => (match Nat.ble w 180 with | true => 4584 | false => 4585) | false => (match Nat.ble w 182 with | true => 4586 | false => 4587))) | false => (match Nat.ble w 187 with | true => (match Nat.ble w 185 with | true => (match Nat.ble w 184 with | true => 4588 | false => 4589) | false => (match Nat.ble w 186 with | true => 4590 | false => 4591)) | false => (match Nat.ble w 189 with | true => (match Nat.ble w 188 with | true => 4592 | false => 4593) | false => (match Nat.ble w 190 with | true => 4594 | false => 4595)))))
private def capW_blk6F (w : ℕ) : ℕ := (match Nat.ble w 207 with | true => (match Nat.ble w 199 with | true => (match Nat.ble w 195 with | true => (match Nat.ble w 193 with | true => (match Nat.ble w 192 with | true => 4596 | false => 4597) | false => (match Nat.ble w 194 with | true => 4598 | false => 4599)) | false => (match Nat.ble w 197 with | true => (match Nat.ble w 196 with | true => 4600 | false => 4601) | false => (match Nat.ble w 198 with | true => 4602 | false => 4603))) | false => (match Nat.ble w 203 with | true => (match Nat.ble w 201 with | true => (match Nat.ble w 200 with | true => 4604 | false => 4605) | false => (match Nat.ble w 202 with | true => 4606 | false => 4607)) | false => (match Nat.ble w 205 with | true => (match Nat.ble w 204 with | true => 4608 | false => 4609) | false => (match Nat.ble w 206 with | true => 4610 | false => 4630)))) | false => (match Nat.ble w 215 with | true => (match Nat.ble w 211 with | true => (match Nat.ble w 209 with | true => (match Nat.ble w 208 with | true => 4700 | false => 4767) | false => (match Nat.ble w 210 with | true => 4833 | false => 4902)) | false => (match Nat.ble w 213 with | true => (match Nat.ble w 212 with | true => 4969 | false => 5037) | false => (match Nat.ble w 214 with | true => 5108 | false => 5183))) | false => (match Nat.ble w 219 with | true => (match Nat.ble w 217 with | true => (match Nat.ble w 216 with | true => 5257 | false => 5330) | false => (match Nat.ble w 218 with | true => 5403 | false => 5476)) | false => (match Nat.ble w 221 with | true => (match Nat.ble w 220 with | true => 5548 | false => 5622) | false => (match Nat.ble w 222 with | true => 5696 | false => 5777)))))
private def capW_blk7F (w : ℕ) : ℕ := (match Nat.ble w 239 with | true => (match Nat.ble w 231 with | true => (match Nat.ble w 227 with | true => (match Nat.ble w 225 with | true => (match Nat.ble w 224 with | true => 5858 | false => 5937) | false => (match Nat.ble w 226 with | true => 6017 | false => 6096)) | false => (match Nat.ble w 229 with | true => (match Nat.ble w 228 with | true => 6175 | false => 6254) | false => (match Nat.ble w 230 with | true => 6334 | false => 6420))) | false => (match Nat.ble w 235 with | true => (match Nat.ble w 233 with | true => (match Nat.ble w 232 with | true => 6505 | false => 6591) | false => (match Nat.ble w 234 with | true => 6677 | false => 6764)) | false => (match Nat.ble w 237 with | true => (match Nat.ble w 236 with | true => 6849 | false => 6933) | false => (match Nat.ble w 238 with | true => 7018 | false => 7109)))) | false => (match Nat.ble w 247 with | true => (match Nat.ble w 243 with | true => (match Nat.ble w 241 with | true => (match Nat.ble w 240 with | true => 7200 | false => 7292) | false => (match Nat.ble w 242 with | true => 7388 | false => 7479)) | false => (match Nat.ble w 245 with | true => (match Nat.ble w 244 with | true => 7571 | false => 7663) | false => (match Nat.ble w 246 with | true => 7754 | false => 7849))) | false => (match Nat.ble w 251 with | true => (match Nat.ble w 249 with | true => (match Nat.ble w 248 with | true => 7949 | false => 8046) | false => (match Nat.ble w 250 with | true => 8145 | false => 8243)) | false => (match Nat.ble w 253 with | true => (match Nat.ble w 252 with | true => 8342 | false => 8437) | false => (match Nat.ble w 254 with | true => 8533 | false => 8632)))))
private def capW_blk8F (w : ℕ) : ℕ := (match Nat.ble w 271 with | true => (match Nat.ble w 263 with | true => (match Nat.ble w 259 with | true => (match Nat.ble w 257 with | true => (match Nat.ble w 256 with | true => 8738 | false => 8841) | false => (match Nat.ble w 258 with | true => 8945 | false => 9047)) | false => (match Nat.ble w 261 with | true => (match Nat.ble w 260 with | true => 9150 | false => 9253) | false => (match Nat.ble w 262 with | true => 9358 | false => 9457))) | false => (match Nat.ble w 267 with | true => (match Nat.ble w 265 with | true => (match Nat.ble w 264 with | true => 9570 | false => 9684) | false => (match Nat.ble w 266 with | true => 9794 | false => 9904)) | false => (match Nat.ble w 269 with | true => (match Nat.ble w 268 with | true => 10016 | false => 10124) | false => (match Nat.ble w 270 with | true => 10235 | false => 10343)))) | false => (match Nat.ble w 279 with | true => (match Nat.ble w 275 with | true => (match Nat.ble w 273 with | true => (match Nat.ble w 272 with | true => 10457 | false => 10577) | false => (match Nat.ble w 274 with | true => 10697 | false => 10816)) | false => (match Nat.ble w 277 with | true => (match Nat.ble w 276 with | true => 10936 | false => 11056) | false => (match Nat.ble w 278 with | true => 11173 | false => 11286))) | false => (match Nat.ble w 283 with | true => (match Nat.ble w 281 with | true => (match Nat.ble w 280 with | true => 11409 | false => 12410) | false => (match Nat.ble w 282 with | true => 12459 | false => 12460)) | false => (match Nat.ble w 285 with | true => (match Nat.ble w 284 with | true => 12510 | false => 12559) | false => (match Nat.ble w 286 with | true => 12560 | false => 12609)))))
private def capW_blk9F (w : ℕ) : ℕ := (match Nat.ble w 303 with | true => (match Nat.ble w 295 with | true => (match Nat.ble w 291 with | true => (match Nat.ble w 289 with | true => (match Nat.ble w 288 with | true => 12610 | false => 12659) | false => (match Nat.ble w 290 with | true => 12660 | false => 12710)) | false => (match Nat.ble w 293 with | true => (match Nat.ble w 292 with | true => 12760 | false => 12809) | false => (match Nat.ble w 294 with | true => 12810 | false => 12859))) | false => (match Nat.ble w 299 with | true => (match Nat.ble w 297 with | true => (match Nat.ble w 296 with | true => 12860 | false => 12910) | false => (match Nat.ble w 298 with | true => 12959 | false => 12960)) | false => (match Nat.ble w 301 with | true => (match Nat.ble w 300 with | true => 13010 | false => 13060) | false => (match Nat.ble w 302 with | true => 13109 | false => 13110)))) | false => (match Nat.ble w 311 with | true => (match Nat.ble w 307 with | true => (match Nat.ble w 305 with | true => (match Nat.ble w 304 with | true => 13160 | false => 13210) | false => (match Nat.ble w 306 with | true => 13258 | false => 13259)) | false => (match Nat.ble w 309 with | true => (match Nat.ble w 308 with | true => 13260 | false => 13310) | false => (match Nat.ble w 310 with | true => 13360 | false => 13409))) | false => (match Nat.ble w 315 with | true => (match Nat.ble w 313 with | true => (match Nat.ble w 312 with | true => 13410 | false => 13460) | false => (match Nat.ble w 314 with | true => 13510 | false => 13559)) | false => (match Nat.ble w 317 with | true => (match Nat.ble w 316 with | true => 13560 | false => 13609) | false => (match Nat.ble w 318 with | true => 13610 | false => 13660)))))
private def capW_blk10F (w : ℕ) : ℕ := (match Nat.ble w 335 with | true => (match Nat.ble w 327 with | true => (match Nat.ble w 323 with | true => (match Nat.ble w 321 with | true => (match Nat.ble w 320 with | true => 13709 | false => 13710) | false => (match Nat.ble w 322 with | true => 13760 | false => 13810)) | false => (match Nat.ble w 325 with | true => (match Nat.ble w 324 with | true => 13860 | false => 13909) | false => (match Nat.ble w 326 with | true => 13910 | false => 13960))) | false => (match Nat.ble w 331 with | true => (match Nat.ble w 329 with | true => (match Nat.ble w 328 with | true => 14010 | false => 14059) | false => (match Nat.ble w 330 with | true => 14060 | false => 14110)) | false => (match Nat.ble w 333 with | true => (match Nat.ble w 332 with | true => 14158 | false => 14159) | false => (match Nat.ble w 334 with | true => 14160 | false => 14210)))) | false => (match Nat.ble w 343 with | true => (match Nat.ble w 339 with | true => (match Nat.ble w 337 with | true => (match Nat.ble w 336 with | true => 14260 | false => 14310) | false => (match Nat.ble w 338 with | true => 14360 | false => 14409)) | false => (match Nat.ble w 341 with | true => (match Nat.ble w 340 with | true => 14410 | false => 17459) | false => (match Nat.ble w 342 with | true => 17460 | false => 17510))) | false => (match Nat.ble w 347 with | true => (match Nat.ble w 345 with | true => (match Nat.ble w 344 with | true => 17559 | false => 17560) | false => (match Nat.ble w 346 with | true => 17610 | false => 17659)) | false => (match Nat.ble w 349 with | true => (match Nat.ble w 348 with | true => 17660 | false => 17710) | false => (match Nat.ble w 350 with | true => 17759 | false => 17760)))))
private def capW_blk11F (w : ℕ) : ℕ := (match Nat.ble w 367 with | true => (match Nat.ble w 359 with | true => (match Nat.ble w 355 with | true => (match Nat.ble w 353 with | true => (match Nat.ble w 352 with | true => 17809 | false => 17810) | false => (match Nat.ble w 354 with | true => 17859 | false => 17860)) | false => (match Nat.ble w 357 with | true => (match Nat.ble w 356 with | true => 17909 | false => 17910) | false => (match Nat.ble w 358 with | true => 17959 | false => 17960))) | false => (match Nat.ble w 363 with | true => (match Nat.ble w 361 with | true => (match Nat.ble w 360 with | true => 18009 | false => 18010) | false => (match Nat.ble w 362 with | true => 18060 | false => 18109)) | false => (match Nat.ble w 365 with | true => (match Nat.ble w 364 with | true => 18110 | false => 18159) | false => (match Nat.ble w 366 with | true => 18160 | false => 18209)))) | false => (match Nat.ble w 375 with | true => (match Nat.ble w 371 with | true => (match Nat.ble w 369 with | true => (match Nat.ble w 368 with | true => 18210 | false => 18260) | false => (match Nat.ble w 370 with | true => 18310 | false => 18359)) | false => (match Nat.ble w 373 with | true => (match Nat.ble w 372 with | true => 18360 | false => 18409) | false => (match Nat.ble w 374 with | true => 18410 | false => 20759))) | false => (match Nat.ble w 379 with | true => (match Nat.ble w 377 with | true => (match Nat.ble w 376 with | true => 20760 | false => 20810) | false => (match Nat.ble w 378 with | true => 20859 | false => 20860)) | false => (match Nat.ble w 381 with | true => (match Nat.ble w 380 with | true => 20907 | false => 20908) | false => (match Nat.ble w 382 with | true => 20909 | false => 20910)))))
private def capW_blk12F (w : ℕ) : ℕ := (match Nat.ble w 399 with | true => (match Nat.ble w 391 with | true => (match Nat.ble w 387 with | true => (match Nat.ble w 385 with | true => (match Nat.ble w 384 with | true => 20959 | false => 20960) | false => (match Nat.ble w 386 with | true => 21009 | false => 21010)) | false => (match Nat.ble w 389 with | true => (match Nat.ble w 388 with | true => 21060 | false => 21109) | false => (match Nat.ble w 390 with | true => 21110 | false => 21157))) | false => (match Nat.ble w 395 with | true => (match Nat.ble w 393 with | true => (match Nat.ble w 392 with | true => 21158 | false => 21159) | false => (match Nat.ble w 394 with | true => 21160 | false => 21210)) | false => (match Nat.ble w 397 with | true => (match Nat.ble w 396 with | true => 21260 | false => 21309) | false => (match Nat.ble w 398 with | true => 21310 | false => 21360)))) | false => (match Nat.ble w 407 with | true => (match Nat.ble w 403 with | true => (match Nat.ble w 401 with | true => (match Nat.ble w 400 with | true => 21409 | false => 21410) | false => (match Nat.ble w 402 with | true => 23059 | false => 23060)) | false => (match Nat.ble w 405 with | true => (match Nat.ble w 404 with | true => 23108 | false => 23109) | false => (match Nat.ble w 406 with | true => 23110 | false => 23158))) | false => (match Nat.ble w 411 with | true => (match Nat.ble w 409 with | true => (match Nat.ble w 408 with | true => 23159 | false => 23160) | false => (match Nat.ble w 410 with | true => 23208 | false => 23209)) | false => (match Nat.ble w 413 with | true => (match Nat.ble w 412 with | true => 23210 | false => 24107) | false => (match Nat.ble w 414 with | true => 24108 | false => 24109)))))
private def capW_blk13F (w : ℕ) : ℕ := (match Nat.ble w 431 with | true => (match Nat.ble w 423 with | true => (match Nat.ble w 419 with | true => (match Nat.ble w 417 with | true => (match Nat.ble w 416 with | true => 24110 | false => 24157) | false => (match Nat.ble w 418 with | true => 24158 | false => 24159)) | false => (match Nat.ble w 421 with | true => (match Nat.ble w 420 with | true => 24160 | false => 24208) | false => (match Nat.ble w 422 with | true => 24209 | false => 24210))) | false => (match Nat.ble w 427 with | true => (match Nat.ble w 425 with | true => (match Nat.ble w 424 with | true => 24258 | false => 24259) | false => (match Nat.ble w 426 with | true => 24260 | false => 24308)) | false => (match Nat.ble w 429 with | true => (match Nat.ble w 428 with | true => 24309 | false => 24310) | false => (match Nat.ble w 430 with | true => 24358 | false => 24359)))) | false => (match Nat.ble w 439 with | true => (match Nat.ble w 435 with | true => (match Nat.ble w 433 with | true => (match Nat.ble w 432 with | true => 24360 | false => 24407) | false => (match Nat.ble w 434 with | true => 24408 | false => 24409)) | false => (match Nat.ble w 437 with | true => (match Nat.ble w 436 with | true => 24410 | false => 24950) | false => (match Nat.ble w 438 with | true => 24956 | false => 24962))) | false => (match Nat.ble w 443 with | true => (match Nat.ble w 441 with | true => (match Nat.ble w 440 with | true => 24968 | false => 24974) | false => (match Nat.ble w 442 with | true => 24980 | false => 24986)) | false => (match Nat.ble w 445 with | true => (match Nat.ble w 444 with | true => 24992 | false => 24998) | false => (match Nat.ble w 446 with | true => 25004 | false => 25010)))))
private def capW_blk14F (w : ℕ) : ℕ := (match Nat.ble w 463 with | true => (match Nat.ble w 455 with | true => (match Nat.ble w 451 with | true => (match Nat.ble w 449 with | true => (match Nat.ble w 448 with | true => 25016 | false => 25022) | false => (match Nat.ble w 450 with | true => 25028 | false => 25034)) | false => (match Nat.ble w 453 with | true => (match Nat.ble w 452 with | true => 25040 | false => 25046) | false => (match Nat.ble w 454 with | true => 25052 | false => 25058))) | false => (match Nat.ble w 459 with | true => (match Nat.ble w 457 with | true => (match Nat.ble w 456 with | true => 25064 | false => 25070) | false => (match Nat.ble w 458 with | true => 25076 | false => 25082)) | false => (match Nat.ble w 461 with | true => (match Nat.ble w 460 with | true => 25088 | false => 25094) | false => (match Nat.ble w 462 with | true => 25100 | false => 25106)))) | false => (match Nat.ble w 471 with | true => (match Nat.ble w 467 with | true => (match Nat.ble w 465 with | true => (match Nat.ble w 464 with | true => 25112 | false => 25118) | false => (match Nat.ble w 466 with | true => 25124 | false => 25130)) | false => (match Nat.ble w 469 with | true => (match Nat.ble w 468 with | true => 25136 | false => 25142) | false => (match Nat.ble w 470 with | true => 25148 | false => 25186))) | false => (match Nat.ble w 475 with | true => (match Nat.ble w 473 with | true => (match Nat.ble w 472 with | true => 25224 | false => 25262) | false => (match Nat.ble w 474 with | true => 25300 | false => 25380)) | false => (match Nat.ble w 477 with | true => (match Nat.ble w 476 with | true => 25460 | false => 25540) | false => (match Nat.ble w 478 with | true => 25620 | false => 25700)))))
private def capW_blk15F (w : ℕ) : ℕ := (match Nat.ble w 495 with | true => (match Nat.ble w 487 with | true => (match Nat.ble w 483 with | true => (match Nat.ble w 481 with | true => (match Nat.ble w 480 with | true => 25780 | false => 25860) | false => (match Nat.ble w 482 with | true => 25940 | false => 26020)) | false => (match Nat.ble w 485 with | true => (match Nat.ble w 484 with | true => 26100 | false => 26180) | false => (match Nat.ble w 486 with | true => 26260 | false => 26340))) | false => (match Nat.ble w 491 with | true => (match Nat.ble w 489 with | true => (match Nat.ble w 488 with | true => 26420 | false => 26500) | false => (match Nat.ble w 490 with | true => 26580 | false => 26660)) | false => (match Nat.ble w 493 with | true => (match Nat.ble w 492 with | true => 26740 | false => 26820) | false => (match Nat.ble w 494 with | true => 26900 | false => 26940)))) | false => (match Nat.ble w 503 with | true => (match Nat.ble w 499 with | true => (match Nat.ble w 497 with | true => (match Nat.ble w 496 with | true => 26968 | false => 26996) | false => (match Nat.ble w 498 with | true => 27024 | false => 27052)) | false => (match Nat.ble w 501 with | true => (match Nat.ble w 500 with | true => 27080 | false => 27086) | false => (match Nat.ble w 502 with | true => 27092 | false => 27098))) | false => (match Nat.ble w 507 with | true => (match Nat.ble w 505 with | true => (match Nat.ble w 504 with | true => 27104 | false => 27110) | false => (match Nat.ble w 506 with | true => 27116 | false => 27122)) | false => (match Nat.ble w 509 with | true => (match Nat.ble w 508 with | true => 27128 | false => 27134) | false => (match Nat.ble w 510 with | true => 27140 | false => 27146)))))
private def capW_blk16F (w : ℕ) : ℕ := (match Nat.ble w 527 with | true => (match Nat.ble w 519 with | true => (match Nat.ble w 515 with | true => (match Nat.ble w 513 with | true => (match Nat.ble w 512 with | true => 27152 | false => 27158) | false => (match Nat.ble w 514 with | true => 27164 | false => 27170)) | false => (match Nat.ble w 517 with | true => (match Nat.ble w 516 with | true => 27176 | false => 27182) | false => (match Nat.ble w 518 with | true => 27188 | false => 27194))) | false => (match Nat.ble w 523 with | true => (match Nat.ble w 521 with | true => (match Nat.ble w 520 with | true => 27200 | false => 27206) | false => (match Nat.ble w 522 with | true => 27212 | false => 27218)) | false => (match Nat.ble w 525 with | true => (match Nat.ble w 524 with | true => 27224 | false => 27230) | false => (match Nat.ble w 526 with | true => 27236 | false => 27242)))) | false => (match Nat.ble w 535 with | true => (match Nat.ble w 531 with | true => (match Nat.ble w 529 with | true => (match Nat.ble w 528 with | true => 27248 | false => 27254) | false => (match Nat.ble w 530 with | true => 27260 | false => 27266)) | false => (match Nat.ble w 533 with | true => (match Nat.ble w 532 with | true => 27272 | false => 27278) | false => (match Nat.ble w 534 with | true => 27284 | false => 27290))) | false => (match Nat.ble w 539 with | true => (match Nat.ble w 537 with | true => (match Nat.ble w 536 with | true => 27296 | false => 27302) | false => (match Nat.ble w 538 with | true => 27308 | false => 27314)) | false => (match Nat.ble w 541 with | true => (match Nat.ble w 540 with | true => 27320 | false => 27326) | false => (match Nat.ble w 542 with | true => 27332 | false => 27338)))))
private def capW_blk17F (w : ℕ) : ℕ := (match Nat.ble w 551 with | true => (match Nat.ble w 547 with | true => (match Nat.ble w 545 with | true => (match Nat.ble w 544 with | true => 27344 | false => 27350) | false => (match Nat.ble w 546 with | true => 27356 | false => 27362)) | false => (match Nat.ble w 549 with | true => (match Nat.ble w 548 with | true => 27368 | false => 27374) | false => (match Nat.ble w 550 with | true => 27380 | false => 27386))) | false => (match Nat.ble w 555 with | true => (match Nat.ble w 553 with | true => (match Nat.ble w 552 with | true => 27392 | false => 27398) | false => (match Nat.ble w 554 with | true => 27404 | false => 27410)) | false => (match Nat.ble w 557 with | true => (match Nat.ble w 556 with | true => 27416 | false => 27422) | false => (match Nat.ble w 558 with | true => 27428 | false => 27434))))

def capW8000F (w : ℕ) : ℕ := (match Nat.ble w 559 with | true => (match Nat.ble w 287 with | true => (match Nat.ble w 159 with | true => (match Nat.ble w 95 with | true => (match Nat.ble w 63 with | true => (match Nat.ble w 31 with | true => capW_blk0F w | false => capW_blk1F w) | false => capW_blk2F w) | false => (match Nat.ble w 127 with | true => capW_blk3F w | false => capW_blk4F w)) | false => (match Nat.ble w 223 with | true => (match Nat.ble w 191 with | true => capW_blk5F w | false => capW_blk6F w) | false => (match Nat.ble w 255 with | true => capW_blk7F w | false => capW_blk8F w))) | false => (match Nat.ble w 447 with | true => (match Nat.ble w 383 with | true => (match Nat.ble w 351 with | true => (match Nat.ble w 319 with | true => capW_blk9F w | false => capW_blk10F w) | false => capW_blk11F w) | false => (match Nat.ble w 415 with | true => capW_blk12F w | false => capW_blk13F w)) | false => (match Nat.ble w 511 with | true => (match Nat.ble w 479 with | true => capW_blk14F w | false => capW_blk15F w) | false => (match Nat.ble w 543 with | true => capW_blk16F w | false => capW_blk17F w)))) | false => 27440)

private theorem capW8000F_eq_chk : ((List.range 560).all fun w => capW8000F w == capW8000 w) = true := by
  decide +kernel

theorem capW8000F_eq (w : ℕ) : capW8000F w = capW8000 w := by
  by_cases hw : w ≤ 559
  · have h := List.all_eq_true.mp capW8000F_eq_chk w (List.mem_range.mpr (by omega))
    exact beq_iff_eq.mp h
  · unfold capW8000F capW8000
    have hble : Nat.ble w 559 = false := by
      cases hb : Nat.ble w 559
      · rfl
      · exfalso; exact hw (Nat.le_of_ble_eq_true hb)
    simp [hble, hw]

structure Alpha14 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ

def Alpha14.ofList : List ℕ → Alpha14
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] =>
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Alpha14.get (a : Alpha14) : ℕ → ℕ
  | 0 => a.a0 | 1 => a.a1 | 2 => a.a2 | 3 => a.a3 | 4 => a.a4 | 5 => a.a5 | 6 => a.a6
  | 7 => a.a7 | 8 => a.a8 | 9 => a.a9 | 10 => a.a10 | 11 => a.a11 | 12 => a.a12 | _ => a.a13

private theorem Alpha14.get_ofList_eq {arr : Array ℕ} (hsz : arr.size = 14) {k : ℕ} (hk : k < 14) :
    (Alpha14.ofList arr.toList).get k = arr[k]! := by
  rcases arr with ⟨l⟩
  have hlen : l.length = 14 := hsz
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hlen; done) | (rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _; all_goals first | omega | rfl)

def slopeCoeffsF : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 5, 9)   | 1 => (1, 10, 18) | 2 => (1, 20, 35) | 3 => (2, 5, 10)
  | 4 => (1, 3, 18)  | 5 => (1, 8, 5)   | 6 => (1, 5, 0)   | 7 => (1, 10, 0)
  | 8 => (1, 16, 0)  | 9 => (1, 25, 0)  | 10 => (1, 40, 0) | 11 => (1, 70, 0)
  | 12 => (1, 2, 0)  | _ => (1, 0, 0)

private theorem slopeCoeffsF_eq (k : ℕ) : slopeCoeffsF k = slopeCoeffs k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

@[inline] def denomNatFast (u : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul u (Nat.add (Nat.mul u (Nat.add (Nat.mul 2 u) 21)) 66)) 72) 72

private theorem denomNatFast_eq (u : ℕ) : denomNatFast u = denomNat u := by
  by_cases hu12 : u < 12
  · rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first | omega | decide
  · unfold denomNatFast denomNat
    set q := u / 6
    set r := u % 6
    have hu : u = 6 * q + r := by omega
    have hr : r < 6 := Nat.mod_lt u (by decide)
    have hq : 2 ≤ q := by omega
    have heven : ∃ t, q * (q - 1) = 2 * t := by
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (q - 1), by rw [hk]; ring⟩
      · exact ⟨q * k, by rw [show q - 1 = 2 * k by omega]; ring⟩
    obtain ⟨t, ht⟩ := heven
    have hq2 : q * (q - 1) / 2 = t := by rw [ht]; omega
    rw [hu]
    rcases r with _ | _ | _ | _ | _ | _ | _
    · -- r = 0
      change ((6 * q + 0) * ((6 * q + 0) * (2 * (6 * q + 0) + 21) + 66) + 72) / 72 =
        1 + 0 * (0 + 1) / 2 + q * (22 + 7 * 0 + 0 * (0 - 1) / 2) + (57 + 6 * 0) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 0) * ((6 * q + 0) * (2 * (6 * q + 0) + 21) + 66) + 72 =
          72 * (1 + 22 * q + 57 * t + 6 * q * (q - 1) * (q - 2)) := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · -- r = 1
      change ((6 * q + 1) * ((6 * q + 1) * (2 * (6 * q + 1) + 21) + 66) + 72) / 72 =
        1 + 1 * (1 + 1) / 2 + q * (22 + 7 * 1 + 1 * (1 - 1) / 2) + (57 + 6 * 1) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 1) * ((6 * q + 1) * (2 * (6 * q + 1) + 21) + 66) + 72 =
          72 * (2 + 29 * q + 63 * t + 6 * q * (q - 1) * (q - 2)) + 17 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · -- r = 2
      change ((6 * q + 2) * ((6 * q + 2) * (2 * (6 * q + 2) + 21) + 66) + 72) / 72 =
        1 + 2 * (2 + 1) / 2 + q * (22 + 7 * 2 + 2 * (2 - 1) / 2) + (57 + 6 * 2) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 2) * ((6 * q + 2) * (2 * (6 * q + 2) + 21) + 66) + 72 =
          72 * (4 + 37 * q + 69 * t + 6 * q * (q - 1) * (q - 2)) + 16 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · -- r = 3
      change ((6 * q + 3) * ((6 * q + 3) * (2 * (6 * q + 3) + 21) + 66) + 72) / 72 =
        1 + 3 * (3 + 1) / 2 + q * (22 + 7 * 3 + 3 * (3 - 1) / 2) + (57 + 6 * 3) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 3) * ((6 * q + 3) * (2 * (6 * q + 3) + 21) + 66) + 72 =
          72 * (7 + 46 * q + 75 * t + 6 * q * (q - 1) * (q - 2)) + 9 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · -- r = 4
      change ((6 * q + 4) * ((6 * q + 4) * (2 * (6 * q + 4) + 21) + 66) + 72) / 72 =
        1 + 4 * (4 + 1) / 2 + q * (22 + 7 * 4 + 4 * (4 - 1) / 2) + (57 + 6 * 4) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 4) * ((6 * q + 4) * (2 * (6 * q + 4) + 21) + 66) + 72 =
          72 * (11 + 56 * q + 81 * t + 6 * q * (q - 1) * (q - 2)) + 8 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · -- r = 5
      change ((6 * q + 5) * ((6 * q + 5) * (2 * (6 * q + 5) + 21) + 66) + 72) / 72 =
        1 + 5 * (5 + 1) / 2 + q * (22 + 7 * 5 + 5 * (5 - 1) / 2) + (57 + 6 * 5) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 5) * ((6 * q + 5) * (2 * (6 * q + 5) + 21) + 66) + 72 =
          72 * (16 + 67 * q + 87 * t + 6 * q * (q - 1) * (q - 2)) + 25 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · omega

@[inline] def denomSubFast (v sub : ℕ) : ℕ :=
  bif Nat.ble sub v then denomNatFast (Nat.sub v sub) else 0

private theorem denomSubFast_eq (v sub : ℕ) : denomSubFast v sub = denomSub v sub := by
  unfold denomSubFast denomSub
  cases h : Nat.ble sub v
  · have hlt : v < sub := ble_false_lt h
    simp [hlt]
  · have hle : sub ≤ v := Nat.le_of_ble_eq_true h
    simp [show ¬ (v < sub) by omega, denomNatFast_eq]

def cumulNatPureFast (d u : ℕ) : ℕ :=
  let v := nmin u (Nat.mul 3 d)
  bif Nat.ble v d then denomNatFast v else
  let neg := Nat.add (Nat.add (denomNatFast (Nat.sub v (Nat.add d 1))) (denomSubFast v (Nat.add d 2)))
                     (denomSubFast v (Nat.add d 3))
  let d2 := Nat.mul 2 d
  bif Nat.ble v (Nat.add d2 2) then Nat.sub (denomNatFast v) neg else
  let pos := Nat.add (Nat.add (denomNatFast v) (denomNatFast (Nat.sub v (Nat.add d2 3))))
                     (Nat.add (denomSubFast v (Nat.add d2 4)) (denomSubFast v (Nat.add d2 5)))
  Nat.sub pos neg

private theorem cumulNatPureFast_eq (d u : ℕ) : cumulNatPureFast d u = cumulNatPure d u := by
  unfold cumulNatPureFast cumulNatPure
  simp only [nadd_eq, nsub_eq, nmul_eq, nmin_eq]
  set v := min u (3 * d)
  have hv3 : v ≤ 3 * d := min_le_right u (3 * d)
  have hds6 : denomSub v (3 * d + 6) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
  cases h1 : Nat.ble v d
  · have hvd : d < v := ble_false_lt h1
    have hds1 : denomSub v (d + 1) = denomNat (v - (d + 1)) := by unfold denomSub; rw [ite_eq_right (by omega)]
    cases h2 : Nat.ble v (2 * d + 2)
    · have hv2 : 2 * d + 2 < v := ble_false_lt h2
      have hds23 : denomSub v (2 * d + 3) = denomNat (v - (2 * d + 3)) := by unfold denomSub; rw [ite_eq_right (by omega)]
      simp only [Bool.cond_false, denomNatFast_eq, denomSubFast_eq]
      rw [hds6, hds1, hds23]; omega
    · have hv2 : v ≤ 2 * d + 2 := Nat.le_of_ble_eq_true h2
      have hds23 : denomSub v (2 * d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      have hds24 : denomSub v (2 * d + 4) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      have hds25 : denomSub v (2 * d + 5) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      simp only [Bool.cond_false, Bool.cond_true, denomNatFast_eq, denomSubFast_eq]
      rw [hds6, hds1, hds23, hds24, hds25]; omega
  · have hvd : v ≤ d := Nat.le_of_ble_eq_true h1
    have hds1 : denomSub v (d + 1) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds2 : denomSub v (d + 2) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds3 : denomSub v (d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds23 : denomSub v (2 * d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds24 : denomSub v (2 * d + 4) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds25 : denomSub v (2 * d + 5) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    simp only [Bool.cond_true, denomNatFast_eq]
    rw [hds1, hds2, hds3, hds6, hds23, hds24, hds25]; omega

def cappedNatPureFast (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPureFast d u
  let cp1 := Nat.add cap 1
  let s := Nat.mul 3 cp1
  match Nat.ble cp1 d with
  | false => c1
  | true => bif Nat.ble s u then Nat.sub c1 (cumulNatPureFast (Nat.sub d cp1) (Nat.sub u s)) else c1

private theorem cappedNatPureFast_eq (d u cap : ℕ) : cappedNatPureFast d u cap = cappedNatPure d u cap := by
  unfold cappedNatPureFast cappedNatPure
  simp only [cumulNatPureFast_eq]
  cases h1 : Nat.ble (Nat.add cap 1) d
  · have hlt : d < cap + 1 := ble_false_lt h1
    simp [hlt]
  · have hle : cap + 1 ≤ d := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble (Nat.mul 3 (Nat.add cap 1)) u
    · have hlt : u < 3 * (cap + 1) := ble_false_lt h2
      simp [hlt]
    · have hle2 : 3 * (cap + 1) ≤ u := Nat.le_of_ble_eq_true h2
      have hsub : d - (cap + 1) = d - cap - 1 := by omega
      simp [show ¬ (d < cap + 1) by omega, show ¬ (u < 3 * (cap + 1)) by omega, hsub]

private theorem cappedNatPure_mono_d {d1 d2 u cap : ℕ} (h : d1 ≤ d2) :
    cappedNatPure d1 u cap ≤ cappedNatPure d2 u cap := by
  rw [cappedNatPure_eq, cappedNatPure_eq]
  exact Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast h))

def exact4dO1Fast (b j t : ℕ) : ℕ :=
  let K := Nat.add (nmin (nmin t b) (Nat.div j 3)) 1
  let Km1 := Nat.sub K 1
  let d1 := Nat.div (Nat.mul K Km1) 2
  let d2 := Nat.div (Nat.mul (Nat.mul K Km1) (Nat.sub (Nat.mul 2 K) 1)) 6
  let d3 := Nat.mul d1 d1
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) K)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) K)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  let jpar := Nat.mod j 2
  let k0 := Nat.sub 1 jpar
  let cntOdd := Nat.div (Nat.add K jpar) 2
  let sumK := Nat.mul cntOdd (Nat.sub (Nat.add k0 cntOdd) 1)
  let oddCorr := Nat.add (Nat.mul (Nat.sub bb2 j) cntOdd) sumK
  Nat.div (Nat.sub (Nat.sub pos neg) oddCorr) 8

private theorem exact4dO1Fast_eq (b j t : ℕ) : exact4dO1Fast b j t = exact4dO1_8000 b j t := by
  unfold exact4dO1Fast exact4dO1_8000
  simp only [nmin_eq]
  rfl

/-- Faster upper bound on `exact4dO1_8000` (omits `- oddCorr`, saving 12 ops per call!). -/
def exact4dO1NoOdd (b j t : ℕ) : ℕ :=
  let K := Nat.add (nmin (nmin t b) (Nat.div j 3)) 1
  let Km1 := Nat.sub K 1
  let d1 := Nat.div (Nat.mul K Km1) 2
  let d2 := Nat.div (Nat.mul (Nat.mul K Km1) (Nat.sub (Nat.mul 2 K) 1)) 6
  let d3 := Nat.mul d1 d1
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) K)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) K)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  Nat.div (Nat.sub pos neg) 8

private theorem exact4dO1_8000_le_noOdd (b j t : ℕ) : exact4dO1_8000 b j t ≤ exact4dO1NoOdd b j t := by
  unfold exact4dO1_8000 exact4dO1NoOdd
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq]
  exact Nat.div_le_div_right (Nat.sub_le _ _)

def exact4dUltraFast (b j t : ℕ) : ℕ :=
  let K := nmin (nmin t b) (Nat.div j 3); let n := Nat.add K 1
  let d1_2 := Nat.mul n K; let d2_6 := Nat.mul d1_2 (Nat.add (Nat.mul 2 K) 1); let d3_4 := Nat.mul d1_2 d1_2
  let C := Nat.add j 2; let C2 := Nat.mul C C; let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos12 := Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 bb2) C2) n)
                                (Nat.mul (Nat.mul 6 (Nat.add C2 (Nat.mul (Nat.mul 6 j) C))) d1_2))
                       (Nat.add (Nat.mul (Nat.mul 18 bb2) d2_6) (Nat.mul 27 d3_4))
  let neg12 := Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 j) C2) n)
                                (Nat.mul (Nat.mul (Nat.mul 36 bb2) C) d1_2))
                       (Nat.add (Nat.mul (Nat.mul 2 (Nat.add (Nat.mul 9 j) (Nat.mul 6 C))) d2_6)
                                (Nat.mul (Nat.mul 12 n) (Nat.add (Nat.sub bb2 j) n)))
  Nat.div (Nat.sub pos12 neg12) 96

private theorem exact4dUltraFast_eq (b j t : ℕ) : exact4dUltraFast b j t = exact4dUltra_lb b j t := by
  unfold exact4dUltraFast exact4dUltra_lb
  simp only [nmin_eq]
  change ((((12 * (2 * b + 2) * ((j + 2) * (j + 2)) * (min (min t b) (j / 3) + 1) +
    6 * ((j + 2) * (j + 2) + 6 * j * (j + 2)) * ((min (min t b) (j / 3) + 1) * min (min t b) (j / 3))) +
    (18 * (2 * b + 2) * ((min (min t b) (j / 3) + 1) * min (min t b) (j / 3) * (2 * min (min t b) (j / 3) + 1)) +
    27 * (((min (min t b) (j / 3) + 1) * min (min t b) (j / 3)) * ((min (min t b) (j / 3) + 1) * min (min t b) (j / 3))))) -
    ((12 * j * ((j + 2) * (j + 2)) * (min (min t b) (j / 3) + 1) +
    36 * (2 * b + 2) * (j + 2) * ((min (min t b) (j / 3) + 1) * min (min t b) (j / 3))) +
    (2 * (9 * j + 6 * (j + 2)) * ((min (min t b) (j / 3) + 1) * min (min t b) (j / 3) * (2 * min (min t b) (j / 3) + 1)) +
    12 * (min (min t b) (j / 3) + 1) * (2 * b + 2 - j + (min (min t b) (j / 3) + 1))))) / 96) = _
  congr 1; congr 1 <;> ring

def polyJUltraFast (u T : ℕ) : ℕ :=
  let K := nmin T (Nat.div u 3); let n := Nat.add K 1; let up2 := Nat.add u 2
  let pos := Nat.add (Nat.mul (Nat.mul (Nat.mul 6 up2) up2) n) (Nat.mul 9 (Nat.mul (Nat.mul n K) (Nat.add (Nat.mul 2 K) 1)))
  let neg := Nat.add (Nat.mul (Nat.mul 18 up2) (Nat.mul n K)) (Nat.mul 6 n)
  Nat.div (Nat.sub pos neg) 24

private theorem polyJUltraFast_eq (u T : ℕ) : polyJUltraFast u T = polyJUltra_lb u T := by
  unfold polyJUltraFast polyJUltra_lb
  simp only [nmin_eq]; rfl

def puNatUltraFast (u T : ℕ) : ℕ :=
  let K := nmin T (Nat.div u 3); let n := Nat.add K 1
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 (Nat.add u 2)) n) (Nat.add (Nat.mul (Nat.mul 3 n) K) (Nat.mul 2 n))) 4

private theorem puNatUltraFast_eq (u T : ℕ) : puNatUltraFast u T = puNatUltra_lb u T := by
  unfold puNatUltraFast puNatUltra_lb
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq]

@[inline] def cap24kFast (q : ℕ) : ℕ :=
  bif Nat.ble 28800 q then Nat.div (Nat.sub 1041100 (Nat.mul 26 q)) 25 else 13920

private theorem cap24kFast_eq (q : ℕ) : cap24kFast q = cap24000 q := by
  unfold cap24kFast cap24000
  simp only [nsub_eq, nmul_eq, ndiv_eq]
  cases h : Nat.ble 28800 q
  · have hlt : q < 28800 := ble_false_lt h
    simp [hlt]
  · have hle : 28800 ≤ q := Nat.le_of_ble_eq_true h
    simp [show ¬ (q < 28800) by omega]

@[inline] def capLinShiftFast (q shift : ℕ) : ℕ :=
  nmax (nmin 13920 (Nat.div (Nat.sub (Nat.sub 211601797 (Nat.mul 5723 shift)) (Nat.mul 5723 q)) 3361)) (cap24kFast q)

private theorem capLinShiftFast_eq (q shift : ℕ) : capLinShiftFast q shift = capLinShift24000 q shift := by
  unfold capLinShiftFast capLinShift24000
  simp only [nsub_eq, nmul_eq, ndiv_eq, nmax_eq, nmin_eq, cap24kFast_eq]

def ambUb4Fast (rb rj rt shift : ℕ) : ℕ :=
  let Bb := nmin rb 32160; let Jj := nmin rj 13920; let Tt := nmin rt 4320
  match Nat.ble 28800 Bb with
  | false => match Nat.ble Jj Bb with
    | true => exact4dO1Fast Bb Jj Tt
    | false =>
      let base := cappedNatPureFast 0 Jj Tt
      match Nat.beq Bb 0 with
      | true => nmin base S4_24000
      | false =>
        let nblk := nmin Bb 4; let c1 := Nat.div Bb nblk; let t1 := Nat.mul c1 (cappedNatPureFast c1 Jj Tt)
        let tail := match nblk with
          | 1 => t1
          | 2 => Nat.add t1 (Nat.mul (Nat.sub Bb c1) (cappedNatPureFast Bb Jj Tt))
          | 3 => let c2 := Nat.div (Nat.mul Bb 2) 3
                 Nat.add (Nat.add t1 (Nat.mul (Nat.sub c2 c1) (cappedNatPureFast c2 Jj Tt)))
                         (Nat.mul (Nat.sub Bb c2) (cappedNatPureFast Bb Jj Tt))
          | _ => let c2 := Nat.div (Nat.mul Bb 2) 4; let c3 := Nat.div (Nat.mul Bb 3) 4
                 Nat.add (Nat.add t1 (Nat.mul (Nat.sub c2 c1) (cappedNatPureFast c2 Jj Tt)))
                         (Nat.add (Nat.mul (Nat.sub c3 c2) (cappedNatPureFast c3 Jj Tt))
                                  (Nat.mul (Nat.sub Bb c3) (cappedNatPureFast Bb Jj Tt)))
        nmin (Nat.add base tail) S4_24000
  | true =>
    let rem := Nat.sub Bb 28799
    let p1 := Nat.add 28799 (Nat.div rem 4)
    let p2 := Nat.add 28799 (Nat.div (Nat.mul rem 2) 4)
    let p3 := Nat.add 28799 (Nat.div (Nat.mul rem 3) 4)
    Nat.add (exact4dO1Fast 28799 Jj Tt)
      (Nat.add (Nat.add (Nat.mul (Nat.sub p1 28799) (cappedNatPureFast (capLinShiftFast 28800 shift) Jj Tt))
                        (Nat.mul (Nat.sub p2 p1) (cappedNatPureFast (capLinShiftFast (Nat.add p1 1) shift) Jj Tt)))
               (Nat.add (Nat.mul (Nat.sub p3 p2) (cappedNatPureFast (capLinShiftFast (Nat.add p2 1) shift) Jj Tt))
                        (Nat.mul (Nat.sub Bb p3) (cappedNatPureFast (capLinShiftFast (Nat.add p3 1) shift) Jj Tt))))

theorem ambCount24000_ub4_shift_le_ambUb4Fast (rb rj rt shift : ℕ) :
    ambCount24000_ub4_shift rb rj rt shift ≤ ambUb4Fast rb rj rt shift := by
  unfold ambCount24000_ub4_shift ambUb4Fast
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, exact4dO1Fast_eq, cappedNatPureFast_eq, capLinShiftFast_eq]
  set Bb := min rb 32160; set Jj := min rj 13920; set Tt := min rt 4320
  cases hB : Nat.ble 28800 Bb
  · have hBlt : Bb < 28800 := ble_false_lt hB
    rw [ite_eq_left hBlt]
    cases hJ : Nat.ble Jj Bb
    · have hBJ : Bb < Jj := ble_false_lt hJ
      rw [ite_eq_left hBJ]; unfold flatSmallUB4
      cases h0 : Nat.beq Bb 0
      · have hBne : Bb ≠ 0 := beq_false_ne h0
        rw [ite_eq_right (by simp [hBne])]
        by_cases h1 : Bb = 1
        · dsimp only; rw [h1]; simp [List.range_succ]
        · by_cases h2 : Bb = 2
          · dsimp only; rw [h2]; simp [List.range_succ]
          · by_cases h3 : Bb = 3
            · dsimp only; rw [h3]; simp [List.range_succ]
            · have h4 : min Bb 4 = 4 := by omega
              dsimp only; rw [h4]
              simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.foldl_cons, List.foldl_nil]
              have hc1 : Bb * 1 / 4 = Bb / 4 := by ring_nf
              have hc2 : Bb * 2 / 4 = 2 * Bb / 4 := by ring_nf
              have hc3 : Bb * 3 / 4 = 3 * Bb / 4 := by ring_nf
              have hc4 : Bb * 4 / 4 = Bb := by omega
              have hz0 : Bb * 0 / 4 = 0 := by simp
              rw [hc1, hc2, hc3, hc4, hz0]
              apply min_le_min_right
              have heq_s : cappedNatPure 0 Jj Tt +
                  (0 + (Bb / 4 - 0) * cappedNatPure (Bb / 4) Jj Tt +
                   (2 * Bb / 4 - Bb / 4) * cappedNatPure (2 * Bb / 4) Jj Tt +
                   (3 * Bb / 4 - 2 * Bb / 4) * cappedNatPure (3 * Bb / 4) Jj Tt +
                   (Bb - 3 * Bb / 4) * cappedNatPure Bb Jj Tt) =
                cappedNatPure 0 Jj Tt +
                  ((Bb / 4 * cappedNatPure (Bb / 4) Jj Tt +
                    (2 * Bb / 4 - Bb / 4) * cappedNatPure (2 * Bb / 4) Jj Tt) +
                   ((3 * Bb / 4 - 2 * Bb / 4) * cappedNatPure (3 * Bb / 4) Jj Tt +
                    (Bb - 3 * Bb / 4) * cappedNatPure Bb Jj Tt)) := by
                simp only [Nat.sub_zero, Nat.zero_add]; omega
              exact le_of_eq heq_s
      · have hBeq : Bb = 0 := beq_true_eq h0
        dsimp only; rw [hBeq]; simp
    · have hJB : Jj ≤ Bb := Nat.le_of_ble_eq_true hJ
      rw [ite_eq_right (by omega)]
  · have hBge : 28800 ≤ Bb := Nat.le_of_ble_eq_true hB
    rw [ite_eq_right (by omega)]
    dsimp only
    simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.foldl_cons, List.foldl_nil,
      show (0 : ℕ) + 1 = 1 by decide, show (1 : ℕ) + 1 = 2 by decide,
      show (2 : ℕ) + 1 = 3 by decide, show (3 : ℕ) + 1 = 4 by decide,
      Nat.mul_zero, Nat.zero_div, Nat.add_zero, Nat.mul_one, Nat.zero_add]
    have hq4 : 28799 + (Bb - 28799) * 4 / 4 = Bb := by omega
    rw [hq4, show (28799 : ℕ) + 1 = 28800 by decide]
    omega

private theorem capLinShift24000_anti {q1 q2 shift : ℕ} (h : q1 ≤ q2) :
    capLinShift24000 q2 shift ≤ capLinShift24000 q1 shift := by
  unfold capLinShift24000 cap24000
  apply max_le_max
  · apply min_le_min_left
    exact Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left 5723 h) _)
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact le_trans (Nat.div_le_div_right (by omega : 1041100 - 26 * q2 ≤ 1041100 - 26 * 28800)) (by decide)
    · exact Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left 26 h) _)

/-- 1-block `ambUb1Fast` (`3.4×` faster than `ambUb4Fast` when `Bb ≥ 28800`, `97.8%` hit rate!). -/
def ambUb1Fast (rb rj rt shift : ℕ) : ℕ :=
  let Bb := nmin rb 32160; let Jj := nmin rj 13920; let Tt := nmin rt 4320
  match Nat.ble 28800 Bb with
  | false => match Nat.ble Jj Bb with
    | true => exact4dO1NoOdd Bb Jj Tt
    | false => nmin (Nat.add (cappedNatPureFast 0 Jj Tt) (Nat.mul Bb (cappedNatPureFast Bb Jj Tt))) S4_24000
  | true =>
    Nat.add (exact4dO1NoOdd 28799 Jj Tt) (Nat.mul (Nat.sub Bb 28799) (cappedNatPureFast (capLinShiftFast 28800 shift) Jj Tt))

theorem ambUb4Fast_le_ambUb1Fast (rb rj rt shift : ℕ) :
    ambUb4Fast rb rj rt shift ≤ ambUb1Fast rb rj rt shift := by
  unfold ambUb4Fast ambUb1Fast
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, exact4dO1Fast_eq, cappedNatPureFast_eq, capLinShiftFast_eq]
  set Bb := min rb 32160; set Jj := min rj 13920; set Tt := min rt 4320
  cases hB : Nat.ble 28800 Bb
  · cases hJ : Nat.ble Jj Bb
    · cases h0 : Nat.beq Bb 0
      · apply min_le_min_right
        apply Nat.add_le_add_left
        have h1 : Bb / min Bb 4 ≤ Bb := Nat.div_le_self Bb _
        have h2 : Bb * 2 / 3 ≤ Bb := by omega
        have h3 : Bb * 2 / 4 ≤ Bb := by omega
        have h4 : Bb * 3 / 4 ≤ Bb := by omega
        have hm := fun {d : ℕ} (hd : d ≤ Bb) => cappedNatPure_mono_d (u := Jj) (cap := Tt) hd
        match hnb : min Bb 4 with
        | 1 =>
          have hBb1 : Bb = 1 := by omega
          rw [hBb1]; simp
        | 2 =>
          have : Bb / 2 * cappedNatPure (Bb / 2) Jj Tt ≤ Bb / 2 * cappedNatPure Bb Jj Tt :=
            Nat.mul_le_mul_left _ (hm (Nat.div_le_self Bb 2))
          have hsum : Bb / 2 + (Bb - Bb / 2) = Bb := by omega
          calc Bb / 2 * cappedNatPure (Bb / 2) Jj Tt + (Bb - Bb / 2) * cappedNatPure Bb Jj Tt
              ≤ Bb / 2 * cappedNatPure Bb Jj Tt + (Bb - Bb / 2) * cappedNatPure Bb Jj Tt := Nat.add_le_add_right this _
            _ = (Bb / 2 + (Bb - Bb / 2)) * cappedNatPure Bb Jj Tt := (Nat.add_mul _ _ _).symm
            _ = Bb * cappedNatPure Bb Jj Tt := by rw [hsum]
        | 3 =>
          have ha := Nat.mul_le_mul_left (Bb / 3) (hm (Nat.div_le_self Bb 3))
          have hb := Nat.mul_le_mul_left (Bb * 2 / 3 - Bb / 3) (hm (by omega : Bb * 2 / 3 ≤ Bb))
          have hsum : Bb / 3 + (Bb * 2 / 3 - Bb / 3) + (Bb - Bb * 2 / 3) = Bb := by omega
          have hle1 : Bb / 3 * cappedNatPure (Bb / 3) Jj Tt + (Bb * 2 / 3 - Bb / 3) * cappedNatPure (Bb * 2 / 3) Jj Tt +
              (Bb - Bb * 2 / 3) * cappedNatPure Bb Jj Tt ≤
              (Bb / 3 + (Bb * 2 / 3 - Bb / 3) + (Bb - Bb * 2 / 3)) * cappedNatPure Bb Jj Tt := by
            simp only [Nat.add_mul]; omega
          rwa [hsum] at hle1
        | 0 =>
          have hBb_ne : Bb ≠ 0 := beq_false_ne h0
          omega
        | k + 4 =>
          have hk0 : k = 0 := by omega
          subst hk0
          have ha := Nat.mul_le_mul_left (Bb / 4) (hm (Nat.div_le_self Bb 4))
          have hb := Nat.mul_le_mul_left (Bb * 2 / 4 - Bb / 4) (hm (by omega : Bb * 2 / 4 ≤ Bb))
          have hc := Nat.mul_le_mul_left (Bb * 3 / 4 - Bb * 2 / 4) (hm (by omega : Bb * 3 / 4 ≤ Bb))
          have hsum : Bb / 4 + (Bb * 2 / 4 - Bb / 4) + ((Bb * 3 / 4 - Bb * 2 / 4) + (Bb - Bb * 3 / 4)) = Bb := by omega
          have hle1 : Bb / 4 * cappedNatPure (Bb / 4) Jj Tt + (Bb * 2 / 4 - Bb / 4) * cappedNatPure (Bb * 2 / 4) Jj Tt +
              ((Bb * 3 / 4 - Bb * 2 / 4) * cappedNatPure (Bb * 3 / 4) Jj Tt + (Bb - Bb * 3 / 4) * cappedNatPure Bb Jj Tt) ≤
              (Bb / 4 + (Bb * 2 / 4 - Bb / 4) + ((Bb * 3 / 4 - Bb * 2 / 4) + (Bb - Bb * 3 / 4))) * cappedNatPure Bb Jj Tt := by
            simp only [Nat.add_mul]; omega
          rwa [hsum] at hle1
      · have hBb0 : Bb = 0 := beq_true_eq h0
        rw [hBb0]; simp
    · exact exact4dO1_8000_le_noOdd Bb Jj Tt
  · have hBge : 28800 ≤ Bb := Nat.le_of_ble_eq_true hB
    apply Nat.add_le_add (exact4dO1_8000_le_noOdd 28799 Jj Tt)
    set rem := Bb - 28799
    set p1 := 28799 + rem / 4; set p2 := 28799 + rem * 2 / 4; set p3 := 28799 + rem * 3 / 4
    have hm1 := cappedNatPure_mono_d (u := Jj) (cap := Tt) (capLinShift24000_anti (shift := shift) (by omega : 28800 ≤ p1 + 1))
    have hm2 := cappedNatPure_mono_d (u := Jj) (cap := Tt) (capLinShift24000_anti (shift := shift) (by omega : 28800 ≤ p2 + 1))
    have hm3 := cappedNatPure_mono_d (u := Jj) (cap := Tt) (capLinShift24000_anti (shift := shift) (by omega : 28800 ≤ p3 + 1))
    have h2 := Nat.mul_le_mul_left (p2 - p1) hm1
    have h3 := Nat.mul_le_mul_left (p3 - p2) hm2
    have h4 := Nat.mul_le_mul_left (Bb - p3) hm3
    have hsum : (p1 - 28799) + (p2 - p1) + ((p3 - p2) + (Bb - p3)) = rem := by omega
    have hle : ((p1 - 28799) * cappedNatPure (capLinShift24000 28800 shift) Jj Tt +
                (p2 - p1) * cappedNatPure (capLinShift24000 (p1 + 1) shift) Jj Tt) +
               ((p3 - p2) * cappedNatPure (capLinShift24000 (p2 + 1) shift) Jj Tt +
                (Bb - p3) * cappedNatPure (capLinShift24000 (p3 + 1) shift) Jj Tt) ≤
               ((p1 - 28799) + (p2 - p1) + ((p3 - p2) + (Bb - p3))) * cappedNatPure (capLinShift24000 28800 shift) Jj Tt := by
      simp only [Nat.add_mul]; omega
    rwa [hsum] at hle

theorem ambCount24000_ub4_shift_le_ambUb1Fast (rb rj rt shift : ℕ) :
    ambCount24000_ub4_shift rb rj rt shift ≤ ambUb1Fast rb rj rt shift :=
  (ambCount24000_ub4_shift_le_ambUb4Fast rb rj rt shift).trans (ambUb4Fast_le_ambUb1Fast rb rj rt shift)

def ambLbFast (B J T : ℕ) : ℕ :=
  let Bb := nmin B 32160; let Jj := nmin J 13920; let Tt := nmin T 4320
  match Nat.ble Jj Bb with
  | false => exact4dUltraFast Bb Bb Tt
  | true =>
    let q2 := nmin Bb (nmax 28799 (Nat.div (Nat.sub 1041100 (Nat.mul 25 Jj)) 26))
    let base := exact4dUltraFast q2 Jj Tt
    match Nat.ble Bb q2 with
    | true => base
    | false =>
      let qm := Nat.div (Nat.add q2 Bb) 2
      Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (cap24kFast qm) Jj) Tt)))
              (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (cap24kFast Bb) Jj) Tt))

private theorem ambLbFast_eq (B J T : ℕ) : ambLbFast B J T = ambLbFast24k B J T := by
  unfold ambLbFast ambLbFast24k
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nmax_eq, exact4dUltraFast_eq, polyJUltraFast_eq, cap24kFast_eq]
  cases h1 : Nat.ble (min J 13920) (min B 32160)
  · have hlt : min B 32160 < min J 13920 := ble_false_lt h1
    simp [hlt]
  · have hle : min J 13920 ≤ min B 32160 := Nat.le_of_ble_eq_true h1
    rw [ite_eq_right (by omega)]
    cases h2 : Nat.ble (min B 32160) (min (min B 32160) (max 28799 ((1041100 - 25 * min J 13920) / 26)))
    · have hlt2 : ¬ (min B 32160 ≤ min (min B 32160) (max 28799 ((1041100 - 25 * min J 13920) / 26))) := ble_false_not_le h2
      rw [ite_eq_right hlt2]
    · have hle2 : min B 32160 ≤ min (min B 32160) (max 28799 ((1041100 - 25 * min J 13920) / 26)) :=
        Nat.le_of_ble_eq_true h2
      rw [ite_eq_left hle2]

def ambLbShiftFast (B J T shift : ℕ) : ℕ :=
  let Bb := nmin (nmin B 32160) (Nat.sub 32160 shift); let Jj := nmin J 13920; let Tt := nmin T 4320
  match Nat.ble Jj Bb with
  | false => match Nat.ble 28800 (Nat.add Bb shift) with
    | false => exact4dUltraFast Bb Bb Tt
    | true =>
      let q2 := nmin Bb (Nat.sub 28799 shift); let base := exact4dUltraFast q2 q2 Tt
      match Nat.ble Bb q2 with
      | true => base
      | false =>
        let qm := Nat.div (Nat.add q2 Bb) 2
        Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add qm shift)) Jj) q2) Tt)))
                (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add Bb shift)) Jj) qm) Tt))
  | true =>
    let q2 := nmin Bb (Nat.sub (nmax 28799 (Nat.div (Nat.sub 1041100 (Nat.mul 25 Jj)) 26)) shift)
    let base := bif Nat.ble Jj q2 then exact4dUltraFast q2 Jj Tt else exact4dUltraFast q2 q2 Tt
    match Nat.ble Bb q2 with
    | true => base
    | false =>
      let qm := Nat.div (Nat.add q2 Bb) 2
      Nat.add (Nat.add base (Nat.mul (Nat.sub qm q2) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add qm shift)) Jj) q2) Tt)))
              (Nat.mul (Nat.sub Bb qm) (polyJUltraFast (nmin (nmin (cap24kFast (Nat.add Bb shift)) Jj) qm) Tt))

private theorem ambLbShiftFast_eq (B J T shift : ℕ) :
    ambLbShiftFast B J T shift = ambLbFast24k_shift B J T shift := by
  unfold ambLbShiftFast ambLbFast24k_shift
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nmax_eq, exact4dUltraFast_eq, polyJUltraFast_eq, cap24kFast_eq]
  set Bb := min (min B 32160) (32160 - shift); set Jj := min J 13920; set Tt := min T 4320
  cases h1 : Nat.ble Jj Bb
  · have hlt : Bb < Jj := ble_false_lt h1
    rw [ite_eq_left hlt]
    cases h2 : Nat.ble 28800 (Bb + shift)
    · have hlt2 : Bb + shift < 28800 := ble_false_lt h2
      simp [hlt2]
    · have hle2 : 28800 ≤ Bb + shift := Nat.le_of_ble_eq_true h2
      rw [ite_eq_right (by omega)]
      cases h3 : Nat.ble Bb (min Bb (28799 - shift))
      · have hlt3 : ¬ (Bb ≤ min Bb (28799 - shift)) := ble_false_not_le h3
        simp [hlt3]
      · have hle3 : Bb ≤ min Bb (28799 - shift) := Nat.le_of_ble_eq_true h3
        simp [hle3]
  · have hle : Jj ≤ Bb := Nat.le_of_ble_eq_true h1
    rw [ite_eq_right (by omega)]
    set q2 := min Bb (max 28799 ((1041100 - 25 * Jj) / 26) - shift)
    have hbase : (bif Nat.ble Jj q2 then exact4dUltra_lb q2 Jj Tt else exact4dUltra_lb q2 q2 Tt) =
        (if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt) := by
      cases hb : Nat.ble Jj q2
      · have : q2 < Jj := ble_false_lt hb
        simp [this]
      · have : Jj ≤ q2 := Nat.le_of_ble_eq_true hb
        simp [show ¬ (q2 < Jj) by omega]
    cases h3 : Nat.ble Bb q2
    · have hlt3 : ¬ (Bb ≤ q2) := ble_false_not_le h3
      simp only [hlt3, ↓reduceIte]; rw [hbase]
    · have hle3 : Bb ≤ q2 := Nat.le_of_ble_eq_true h3
      simp only [hle3, ↓reduceIte]; exact hbase

def cutSlopesFast (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
  let B1 := Nat.sub B2b hb_hi; let J1 := Nat.sub B2j hj_hi; let T1 := Nat.sub B2t ht_hi
  let mb := bif Nat.ble b_cut B1 then polyJUltraFast (nmin (nmin (Nat.add B1 1) (cap24kFast B2b)) J1) T1 else 0
  let mj := match Nat.ble J0 13920 with
    | false => 0
    | true =>
      let qf := nmin 32160 (Nat.div (Nat.sub 1041100 (Nat.mul 25 J0)) 26)
      let q_lo := bif Nat.ble j_cut J1 then J0 else nmax J0 (Nat.add b_cut 1)
      match Nat.ble (Nat.add hb_lo q_lo) qf with
      | false => 0
      | true => match Nat.ble q_lo B1 with
        | false => 0
        | true => Nat.mul (Nat.add (Nat.sub (nmin B1 (Nat.sub qf hb_lo)) q_lo) 1) (puNatUltraFast (Nat.add J1 1) T1)
  let mt := match Nat.ble (Nat.mul 3 T0) J1 with
    | false => 0
    | true => match Nat.ble J1 13920 with
      | false => 0
      | true =>
        let qf := nmin 32160 (Nat.div (Nat.sub 1041100 (Nat.mul 25 J1)) 26)
        let q_lo := bif Nat.ble t_cut T1 then J1 else nmax J1 (Nat.add b_cut 1)
        match Nat.ble (Nat.add hb_lo q_lo) qf with
        | false => 0
        | true => match Nat.ble q_lo B1 with
          | false => 0
          | true =>
            let r := Nat.sub J1 (Nat.mul 3 T0); let h2 := Nat.div r 2
            Nat.mul (Nat.mul (Nat.add (Nat.sub (nmin B1 (Nat.sub qf hb_lo)) q_lo) 1) (Nat.add h2 1)) (Nat.sub (Nat.add r 1) h2)
  (mb, mj, mt)

private theorem cutSlopesFast_eq (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut : ℕ) :
    cutSlopesFast B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut =
    cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut := by
  unfold cutSlopesFast cutSlopes24k_v2
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nmax_eq, polyJUltraFast_eq, puNatUltraFast_eq, cap24kFast_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    cases h : Nat.ble b_cut (B2b - hb_hi)
    · simp [ble_false_not_le h]
    · simp [Nat.le_of_ble_eq_true h]
  · dsimp only
    cases h1 : Nat.ble (B2j - hj_lo) 13920
    · simp [ble_false_not_le h1]
    · have h1' : B2j - hj_lo ≤ 13920 := Nat.le_of_ble_eq_true h1
      rw [ite_eq_left h1']
      have hqlo : (bif Nat.ble j_cut (B2j - hj_hi) then B2j - hj_lo else max (B2j - hj_lo) (b_cut + 1)) =
          (if j_cut ≤ B2j - hj_hi then B2j - hj_lo else max (B2j - hj_lo) (b_cut + 1)) := by
        cases hb : Nat.ble j_cut (B2j - hj_hi)
        · simp [ble_false_not_le hb]
        · simp [Nat.le_of_ble_eq_true hb]
      rw [hqlo]
      set qf := min 32160 ((1041100 - 25 * (B2j - hj_lo)) / 26)
      set q_lo := if j_cut ≤ B2j - hj_hi then B2j - hj_lo else max (B2j - hj_lo) (b_cut + 1)
      cases h2 : Nat.ble (hb_lo + q_lo) qf
      · simp [ble_false_not_le h2]
      · have h2' : hb_lo + q_lo ≤ qf := Nat.le_of_ble_eq_true h2
        cases h3 : Nat.ble q_lo (B2b - hb_hi)
        · simp [ble_false_not_le h3]
        · simp [h2', Nat.le_of_ble_eq_true h3]
  · dsimp only
    cases h1 : Nat.ble (3 * (B2t - ht_lo)) (B2j - hj_hi)
    · simp [ble_false_not_le h1]
    · have h1' : 3 * (B2t - ht_lo) ≤ B2j - hj_hi := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.ble (B2j - hj_hi) 13920
      · simp [ble_false_not_le h2]
      · have h2' : B2j - hj_hi ≤ 13920 := Nat.le_of_ble_eq_true h2
        rw [ite_eq_left (by simp [h1', h2'])]
        have hqlo : (bif Nat.ble t_cut (B2t - ht_hi) then B2j - hj_hi else max (B2j - hj_hi) (b_cut + 1)) =
            (if t_cut ≤ B2t - ht_hi then B2j - hj_hi else max (B2j - hj_hi) (b_cut + 1)) := by
          cases hb : Nat.ble t_cut (B2t - ht_hi)
          · simp [ble_false_not_le hb]
          · simp [Nat.le_of_ble_eq_true hb]
        rw [hqlo]
        set qf := min 32160 ((1041100 - 25 * (B2j - hj_hi)) / 26)
        set q_lo := if t_cut ≤ B2t - ht_hi then B2j - hj_hi else max (B2j - hj_hi) (b_cut + 1)
        cases h3 : Nat.ble (hb_lo + q_lo) qf
        · simp [ble_false_not_le h3]
        · have h3' : hb_lo + q_lo ≤ qf := Nat.le_of_ble_eq_true h3
          cases h4 : Nat.ble q_lo (B2b - hb_hi)
          · simp [ble_false_not_le h4]
          · simp [h3', Nat.le_of_ble_eq_true h4]

@[inline] def tailCapUFast (MA_u B J T j : ℕ) : ℕ :=
  bif Nat.ble j (Nat.mul 2 J) then nmin (capW8000F (Nat.div (Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))) j)) MA_u else 0

private theorem tailCapUFast_eq (MA_u B J T j : ℕ) : tailCapUFast MA_u B J T j = tailCapU MA_u B J T j := by
  unfold tailCapUFast tailCapU
  simp only [nadd_eq, nmul_eq, ndiv_eq, nmin_eq, capW8000F_eq]
  cases h : Nat.ble j (2 * J)
  · have : 2 * J < j := ble_false_lt h
    simp [this]
  · have : j ≤ 2 * J := Nat.le_of_ble_eq_true h
    simp [show ¬ (2 * J < j) by omega]

def tailCapSumBlkFast (MA_u W_lo B J T n : ℕ) : ℕ :=
  match Nat.beq n 0 with
  | true => 0
  | false =>
    let W_h := Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)
    let jf := nmin n (bif Nat.beq W_lo 0 then 0 else Nat.div (Nat.mul 2 W_h) W_lo)
    let acc0 := Nat.mul jf MA_u
    let span := Nat.sub n jf
    match Nat.beq span 0 with
    | true => acc0
    | false =>
      let b1 := Nat.add jf (Nat.div span 8)
      let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 8)
      let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 8)
      let b4 := Nat.add jf (Nat.div (Nat.mul 4 span) 8)
      let b5 := Nat.add jf (Nat.div (Nat.mul 5 span) 8)
      let b6 := Nat.add jf (Nat.div (Nat.mul 6 span) 8)
      let b7 := Nat.add jf (Nat.div (Nat.mul 7 span) 8)
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add acc0
        (Nat.mul (Nat.sub b1 jf) (tailCapUFast MA_u B J T (Nat.add jf 1))))
        (Nat.mul (Nat.sub b2 b1) (tailCapUFast MA_u B J T (Nat.add b1 1))))
        (Nat.mul (Nat.sub b3 b2) (tailCapUFast MA_u B J T (Nat.add b2 1))))
        (Nat.mul (Nat.sub b4 b3) (tailCapUFast MA_u B J T (Nat.add b3 1))))
        (Nat.mul (Nat.sub b5 b4) (tailCapUFast MA_u B J T (Nat.add b4 1))))
        (Nat.mul (Nat.sub b6 b5) (tailCapUFast MA_u B J T (Nat.add b5 1))))
        (Nat.mul (Nat.sub b7 b6) (tailCapUFast MA_u B J T (Nat.add b6 1))))
        (Nat.mul (Nat.sub n b7) (tailCapUFast MA_u B J T (Nat.add b7 1)))

private theorem tailCapSumBlkFast_eq (MA_u W_lo B J T n : ℕ) :
    tailCapSumBlkFast MA_u W_lo B J T n = tailCapSumBlk MA_u W_lo B J T n := by
  have htcu : tailCapUFast MA_u B J T = tailCapU MA_u B J T := by
    funext j; exact tailCapUFast_eq MA_u B J T j
  unfold tailCapSumBlkFast tailCapSumBlk
  rw [htcu]
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq]
  cases hn : Nat.beq n 0
  · have hn' : (n == 0) = false := hn
    rw [ite_eq_right (by simp [hn'])]
    have hcond : (bif Nat.beq W_lo 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo) =
        (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo) := by
      cases h : Nat.beq W_lo 0 <;> simp [show (W_lo == 0) = Nat.beq W_lo 0 from rfl, h]
    rw [hcond]
    set jf := min n (if W_lo == 0 then 0 else 2 * (B + 5 * J + 9 * T) / W_lo)
    cases hs : Nat.beq (n - jf) 0
    · have hs' : ((n - jf) == 0) = false := hs
      rw [ite_eq_right (by simp [hs'])]
    · have hs' : ((n - jf) == 0) = true := hs
      rw [ite_eq_left hs']
  · have hn' : (n == 0) = true := hn
    rw [ite_eq_left hn']

def greedyBlockStepFast (r a b cap4 rem lin : ℕ) : ℕ × ℕ :=
  match Nat.beq rem 0 with
  | true => (rem, lin)
  | false => match Nat.ble b a with
    | true => (rem, lin)
    | false => match Nat.beq cap4 0 with
      | true => (rem, lin)
      | false =>
        let len := Nat.sub b a; let use := nmin rem (Nat.mul len cap4)
        let q := Nat.div use cap4; let remStep := Nat.mod use cap4
        let fullSum := Nat.mul (Nat.mul cap4 q) (Nat.sub (Nat.mul 2 (Nat.sub r a)) q)
        let partSum := bif Nat.beq remStep 0 then 0 else Nat.mul remStep (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub r a) q) 1)) 1)
        (Nat.sub rem use, Nat.add (Nat.add lin fullSum) partSum)

private theorem greedyBlockStepFast_eq (r a b cap4 rem lin : ℕ) :
    greedyBlockStepFast r a b cap4 rem lin = greedyBlockStep r a b cap4 rem lin := by
  unfold greedyBlockStepFast greedyBlockStep
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmod_eq, nmin_eq]
  cases h1 : Nat.beq rem 0
  · cases h2 : Nat.ble b a
    · cases h3 : Nat.beq cap4 0
      · have hne1 : rem ≠ 0 := beq_false_ne h1
        have hlt2 : a < b := ble_false_lt h2
        have hne3 : cap4 ≠ 0 := beq_false_ne h3
        rw [ite_eq_right (by simp [hne1, show ¬ (b ≤ a) by omega, hne3])]
        set use := min rem ((b - a) * cap4)
        have hp : (bif Nat.beq (use % cap4) 0 then 0 else (use % cap4) * (2 * (r - a - use / cap4 - 1) + 1)) =
            (if use % cap4 == 0 then 0 else (use % cap4) * (2 * (r - a - use / cap4 - 1) + 1)) := by
          cases h : Nat.beq (use % cap4) 0 <;> simp [show ((use % cap4) == 0) = Nat.beq (use % cap4) 0 from rfl, h]
        rw [hp]
      · have : cap4 = 0 := beq_true_eq h3
        simp [this]
    · have : b ≤ a := Nat.le_of_ble_eq_true h2
      simp [this]
  · have : rem = 0 := beq_true_eq h1
    simp [this]

@[inline] def greedySqAndSlopeCore
    (gbs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (tcu : ℕ → ℕ)
    (MA_u r s_hi L j_flat : ℕ) : ℕ × ℕ :=
  let (rem1, lin1) := gbs r 0 j_flat (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0
  let tot := Nat.mul (Nat.mul (Nat.mul 4 r) r) MA_u
  let (j_end, final_rem, final_lin) :=
    match Nat.beq rem1 0 with
    | true => (nmin (Nat.div (Nat.add s_hi 3) 4) j_flat, 0, lin1)
    | false => match Nat.ble L j_flat with
      | true => (L, rem1, lin1)
      | false =>
        let span := Nat.sub L j_flat
        let b1 := Nat.add j_flat (Nat.div span 4); let b2 := Nat.add j_flat (Nat.div (Nat.mul 2 span) 4); let b3 := Nat.add j_flat (Nat.div (Nat.mul 3 span) 4)
        let (rem2, lin2) := gbs r j_flat b1 (Nat.mul 4 (tcu (Nat.add j_flat 1))) rem1 lin1
        bif Nat.beq rem2 0 then (b1, 0, lin2) else
          let (rem3, lin3) := gbs r b1 b2 (Nat.mul 4 (tcu (Nat.add b1 1))) rem2 lin2
          bif Nat.beq rem3 0 then (b2, 0, lin3) else
            let (rem4, lin4) := gbs r b2 b3 (Nat.mul 4 (tcu (Nat.add b2 1))) rem3 lin3
            bif Nat.beq rem4 0 then (b3, 0, lin4) else
              let (rem5, lin5) := gbs r b3 L (Nat.mul 4 (tcu (Nat.add b3 1))) rem4 lin4
              (L, rem5, lin5)
  let sl := match Nat.ble 1 final_rem with
    | true => 0
    | false => match Nat.ble final_lin tot with
      | false => 0
      | true =>
        let je := nmax 1 j_end; let r2p1 := Nat.add (Nat.mul 2 r) 1
        bif Nat.ble (Nat.mul 2 je) r2p1 then Nat.mul (Nat.sub r2p1 (Nat.mul 2 je)) MA_u else 0
  (Nat.sub tot final_lin, sl)

def greedySqAndSlopeFast (MA_u W_lo B J T r s_hi : ℕ) : ℕ × ℕ :=
  let J2 := Nat.mul 2 J
  let L := bif Nat.ble J2 r then J2 else r
  let Wh2 := Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))
  let jf0 := bif Nat.beq W_lo 0 then 0 else Nat.div Wh2 W_lo
  let jf := bif Nat.ble L jf0 then L else jf0
  let tot := Nat.mul (Nat.mul (Nat.mul 4 r) r) MA_u
  bif Nat.ble s_hi (Nat.mul 4 jf) then
    let q := Nat.div s_hi 4; let rs := Nat.mod s_hi 4
    let lin1 := Nat.mul MA_u (Nat.add (Nat.mul (Nat.mul 4 q) (Nat.sub (Nat.mul 2 r) q))
      (bif Nat.beq rs 0 then 0 else Nat.mul rs (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub r q) 1)) 1)))
    let je0 := Nat.div (Nat.add s_hi 3) 4
    let je := bif Nat.ble 1 je0 then je0 else 1
    let r2p1 := Nat.add (Nat.mul 2 r) 1
    let sl := bif Nat.ble lin1 tot then (bif Nat.ble (Nat.mul 2 je) r2p1 then Nat.mul (Nat.sub r2p1 (Nat.mul 2 je)) MA_u else 0) else 0
    (Nat.sub tot lin1, sl)
  else
    let (rem1, lin1) := greedyBlockStepFast r 0 jf (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0
    let (j_end, final_rem, final_lin) :=
      match Nat.beq rem1 0 with
      | true => (nmin (Nat.div (Nat.add s_hi 3) 4) jf, 0, lin1)
      | false => match Nat.ble L jf with
        | true => (L, rem1, lin1)
        | false =>
          let span := Nat.sub L jf
          let b1 := Nat.add jf (Nat.div span 4); let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 4); let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 4)
          let c1 := Nat.mul 4 (bif Nat.ble (Nat.add jf 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add jf 1))) MA_u else 0)
          let (rem2, lin2) := greedyBlockStepFast r jf b1 c1 rem1 lin1
          bif Nat.beq rem2 0 then (b1, 0, lin2) else
            let c2 := Nat.mul 4 (bif Nat.ble (Nat.add b1 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b1 1))) MA_u else 0)
            let (rem3, lin3) := greedyBlockStepFast r b1 b2 c2 rem2 lin2
            bif Nat.beq rem3 0 then (b2, 0, lin3) else
              let c3 := Nat.mul 4 (bif Nat.ble (Nat.add b2 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b2 1))) MA_u else 0)
              let (rem4, lin4) := greedyBlockStepFast r b2 b3 c3 rem3 lin3
              bif Nat.beq rem4 0 then (b3, 0, lin4) else
                let c4 := Nat.mul 4 (bif Nat.ble (Nat.add b3 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b3 1))) MA_u else 0)
                let (rem5, lin5) := greedyBlockStepFast r b3 L c4 rem4 lin4
                (L, rem5, lin5)
    let sl := match Nat.ble 1 final_rem with
      | true => 0
      | false => match Nat.ble final_lin tot with
        | false => 0
        | true =>
          let je := nmax 1 j_end; let r2p1 := Nat.add (Nat.mul 2 r) 1
          bif Nat.ble (Nat.mul 2 je) r2p1 then Nat.mul (Nat.sub r2p1 (Nat.mul 2 je)) MA_u else 0
    (Nat.sub tot final_lin, sl)

def greedySqFastOnly (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let J2 := Nat.mul 2 J
  let L := bif Nat.ble J2 r then J2 else r
  let Wh2 := Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))
  let jf0 := bif Nat.beq W_lo 0 then 0 else Nat.div Wh2 W_lo
  let jf := bif Nat.ble L jf0 then L else jf0
  let tot := Nat.mul (Nat.mul (Nat.mul 4 r) r) MA_u
  bif Nat.ble s_hi (Nat.mul 4 jf) then
    let q := Nat.div s_hi 4; let rs := Nat.mod s_hi 4
    let lin1 := Nat.mul MA_u (Nat.add (Nat.mul (Nat.mul 4 q) (Nat.sub (Nat.mul 2 r) q))
      (bif Nat.beq rs 0 then 0 else Nat.mul rs (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub r q) 1)) 1)))
    Nat.sub tot lin1
  else
    let (rem1, lin1) := greedyBlockStepFast r 0 jf (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0
    bif Nat.beq rem1 0 || Nat.ble L jf then Nat.sub tot lin1
    else
      let span := Nat.sub L jf
      let b1 := Nat.add jf (Nat.div span 4); let b2 := Nat.add jf (Nat.div (Nat.mul 2 span) 4); let b3 := Nat.add jf (Nat.div (Nat.mul 3 span) 4)
      let c1 := Nat.mul 4 (bif Nat.ble (Nat.add jf 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add jf 1))) MA_u else 0)
      let (rem2, lin2) := greedyBlockStepFast r jf b1 c1 rem1 lin1
      bif Nat.beq rem2 0 then Nat.sub tot lin2 else
        let c2 := Nat.mul 4 (bif Nat.ble (Nat.add b1 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b1 1))) MA_u else 0)
        let (rem3, lin3) := greedyBlockStepFast r b1 b2 c2 rem2 lin2
        bif Nat.beq rem3 0 then Nat.sub tot lin3 else
          let c3 := Nat.mul 4 (bif Nat.ble (Nat.add b2 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b2 1))) MA_u else 0)
          let (rem4, lin4) := greedyBlockStepFast r b2 b3 c3 rem3 lin3
          bif Nat.beq rem4 0 then Nat.sub tot lin4 else
            let c4 := Nat.mul 4 (bif Nat.ble (Nat.add b3 1) J2 then nmin (capW8000F (Nat.div Wh2 (Nat.add b3 1))) MA_u else 0)
            let (_, lin5) := greedyBlockStepFast r b3 L c4 rem4 lin4
            Nat.sub tot lin5

private theorem greedyBlockStep_zero_rem (r a b cap4 lin : ℕ) :
    greedyBlockStep r a b cap4 0 lin = (0, lin) := by
  unfold greedyBlockStep; simp

private theorem greedySqAndSlope_gen
    (gbs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (tcu : ℕ → ℕ)
    (hgbs0 : ∀ r a b cap4 lin, gbs r a b cap4 0 lin = (0, lin))
    (MA_u r s_hi L jf : ℕ) :
    (greedySqAndSlopeCore gbs tcu MA_u r s_hi L jf).1 =
      (let (rem1, lin1) := gbs r 0 jf (4 * MA_u) (s_hi * MA_u) 0
       if rem1 == 0 || L ≤ jf then 4 * r * r * MA_u - lin1
       else
         let span := L - jf
         let b1 := jf + span / 4
         let b2 := jf + (2 * span) / 4
         let b3 := jf + (3 * span) / 4
         let (rem2, lin2) := gbs r jf b1 (4 * tcu (jf + 1)) rem1 lin1
         let (rem3, lin3) := gbs r b1 b2 (4 * tcu (b1 + 1)) rem2 lin2
         let (rem4, lin4) := gbs r b2 b3 (4 * tcu (b2 + 1)) rem3 lin3
         let (_, lin5) := gbs r b3 L (4 * tcu (b3 + 1)) rem4 lin4
         4 * r * r * MA_u - lin5) ∧
    (greedySqAndSlopeCore gbs tcu MA_u r s_hi L jf).2 =
      (let (rem1, lin1) := gbs r 0 jf (4 * MA_u) (s_hi * MA_u) 0
       let tot := 4 * r * r * MA_u
       let (j_end, final_rem, final_lin) :=
         if rem1 == 0 then (min ((s_hi + 3) / 4) jf, 0, lin1)
         else if L ≤ jf then (L, rem1, lin1)
         else
           let span := L - jf
           let b1 := jf + span / 4
           let b2 := jf + (2 * span) / 4
           let b3 := jf + (3 * span) / 4
           let (rem2, lin2) := gbs r jf b1 (4 * tcu (jf + 1)) rem1 lin1
           if rem2 == 0 then (b1, 0, lin2)
           else
             let (rem3, lin3) := gbs r b1 b2 (4 * tcu (b1 + 1)) rem2 lin2
             if rem3 == 0 then (b2, 0, lin3)
             else
               let (rem4, lin4) := gbs r b2 b3 (4 * tcu (b2 + 1)) rem3 lin3
               if rem4 == 0 then (b3, 0, lin4)
               else
                 let (rem5, lin5) := gbs r b3 L (4 * tcu (b3 + 1)) rem4 lin4
                 (L, rem5, lin5)
       if 0 < final_rem || tot < final_lin then 0
       else
         let je := max 1 j_end
         if 2 * je ≤ 2 * r + 1 then (2 * r + 1 - 2 * je) * MA_u else 0) := by
  unfold greedySqAndSlopeCore
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nmax_eq]
  have hfin (je fr fl : ℕ) :
      (match Nat.ble 1 fr with
        | true => 0
        | false => match Nat.ble fl (4 * r * r * MA_u) with
          | false => 0
          | true => bif Nat.ble (2 * max 1 je) (2 * r + 1) then (2 * r + 1 - 2 * max 1 je) * MA_u else 0) =
      (if 0 < fr || 4 * r * r * MA_u < fl then 0
       else if 2 * max 1 je ≤ 2 * r + 1 then (2 * r + 1 - 2 * max 1 je) * MA_u else 0) := by
    cases hfr : Nat.ble 1 fr
    · have hfr0 : fr = 0 := by have := ble_false_lt hfr; omega
      cases hfl : Nat.ble fl (4 * r * r * MA_u)
      · have hgt : 4 * r * r * MA_u < fl := ble_false_lt hfl
        simp [hfr0, hgt]
      · have hle : fl ≤ 4 * r * r * MA_u := Nat.le_of_ble_eq_true hfl
        simp only [hfr0, show ¬ (0 < 0) by omega, show ¬ (4 * r * r * MA_u < fl) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        cases hsl : Nat.ble (2 * max 1 je) (2 * r + 1)
        · simp [ble_false_not_le hsl]
        · simp [Nat.le_of_ble_eq_true hsl]
    · have hpos : 0 < fr := Nat.le_of_ble_eq_true hfr
      simp [hpos]
  generalize gbs r 0 jf (4 * MA_u) (s_hi * MA_u) 0 = p1
  rcases p1 with ⟨rem1, lin1⟩
  dsimp only
  cases hp1 : Nat.beq rem1 0
  · have hp1' : (rem1 == 0) = false := hp1
    cases hL : Nat.ble L jf
    · have hL' : ¬ (L ≤ jf) := ble_false_not_le hL
      simp only [hp1', hL', Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
      set span := L - jf
      set b1 := jf + span / 4; set b2 := jf + 2 * span / 4; set b3 := jf + 3 * span / 4
      generalize gbs r jf b1 (4 * tcu (jf + 1)) rem1 lin1 = p2
      rcases p2 with ⟨rem2, lin2⟩
      dsimp only
      cases hp2 : Nat.beq rem2 0
      · have hp2' : (rem2 == 0) = false := hp2
        simp only [Bool.cond_false, hp2', Bool.false_eq_true, ↓reduceIte]
        generalize gbs r b1 b2 (4 * tcu (b1 + 1)) rem2 lin2 = p3
        rcases p3 with ⟨rem3, lin3⟩
        dsimp only
        cases hp3 : Nat.beq rem3 0
        · have hp3' : (rem3 == 0) = false := hp3
          simp only [Bool.cond_false, hp3', Bool.false_eq_true, ↓reduceIte]
          generalize gbs r b2 b3 (4 * tcu (b2 + 1)) rem3 lin3 = p4
          rcases p4 with ⟨rem4, lin4⟩
          dsimp only
          cases hp4 : Nat.beq rem4 0
          · have hp4' : (rem4 == 0) = false := hp4
            simp only [Bool.cond_false, hp4', Bool.false_eq_true, ↓reduceIte]
            generalize gbs r b3 L (4 * tcu (b3 + 1)) rem4 lin4 = p5
            rcases p5 with ⟨rem5, lin5⟩
            exact ⟨by simp, hfin L rem5 lin5⟩
          · have hp4' : (rem4 == 0) = true := hp4
            have hp4z : rem4 = 0 := beq_true_eq hp4
            subst hp4z
            simp only [Bool.cond_true, hp4', ↓reduceIte, hgbs0]
            exact ⟨by simp, hfin b3 0 lin4⟩
        · have hp3' : (rem3 == 0) = true := hp3
          have hp3z : rem3 = 0 := beq_true_eq hp3
          subst hp3z
          simp only [Bool.cond_true, hp3', ↓reduceIte, hgbs0]
          exact ⟨by simp, hfin b2 0 lin3⟩
      · have hp2' : (rem2 == 0) = true := hp2
        have hp2z : rem2 = 0 := beq_true_eq hp2
        subst hp2z
        simp only [Bool.cond_true, hp2', ↓reduceIte, hgbs0]
        exact ⟨by simp, hfin b1 0 lin2⟩
    · have hL' : L ≤ jf := Nat.le_of_ble_eq_true hL
      simp only [hp1', hL', Bool.false_or, decide_true, ↓reduceIte, Bool.false_eq_true]
      exact ⟨by simp, hfin L rem1 lin1⟩
  · have hp1' : (rem1 == 0) = true := hp1
    simp only [hp1', Bool.true_or, ↓reduceIte]
    exact ⟨by simp, hfin (min ((s_hi + 3) / 4) jf) 0 lin1⟩

private theorem greedyBlockStep_flat_eq (MA_u r jf s_hi : ℕ) (hle : s_hi ≤ 4 * jf) :
    greedyBlockStep r 0 jf (4 * MA_u) (s_hi * MA_u) 0 =
      (0, MA_u * (4 * (s_hi / 4) * (2 * r - s_hi / 4) +
        (if (s_hi % 4 == 0) = true then 0 else (s_hi % 4) * (2 * (r - s_hi / 4 - 1) + 1)))) := by
  unfold greedyBlockStep
  by_cases hM : MA_u = 0
  · subst hM; simp
  · by_cases hs : s_hi = 0
    · subst hs; simp
    · have hrem : s_hi * MA_u ≠ 0 := Nat.mul_ne_zero hs hM
      have hcap : 4 * MA_u ≠ 0 := Nat.mul_ne_zero (by decide) hM
      have hjf : 0 < jf := by omega
      rw [ite_eq_right (by simp [hrem, show ¬ (jf ≤ 0) by omega, hcap])]
      dsimp only
      have huse : min (s_hi * MA_u) ((jf - 0) * (4 * MA_u)) = s_hi * MA_u := by
        rw [Nat.sub_zero, min_eq_left]
        calc s_hi * MA_u ≤ (4 * jf) * MA_u := Nat.mul_le_mul_right MA_u hle
          _ = jf * (4 * MA_u) := by ring
      rw [huse, Nat.sub_self, Nat.sub_zero, Nat.zero_add]
      have hq : s_hi * MA_u / (4 * MA_u) = s_hi / 4 := by
        rw [show s_hi * MA_u = MA_u * s_hi by ring, show 4 * MA_u = MA_u * 4 by ring]
        exact Nat.mul_div_mul_left s_hi 4 (Nat.pos_of_ne_zero hM)
      have hmod : s_hi * MA_u % (4 * MA_u) = (s_hi % 4) * MA_u := by
        rw [show s_hi * MA_u = MA_u * s_hi by ring, show 4 * MA_u = MA_u * 4 by ring, Nat.mul_mod_mul_left, Nat.mul_comm]
      rw [hq, hmod]
      congr 1
      by_cases hr0 : s_hi % 4 = 0
      · simp [hr0]; ring
      · have hne : (s_hi % 4) * MA_u ≠ 0 := Nat.mul_ne_zero hr0 hM
        simp [hr0, hne]; ring

private theorem greedySqAndSlopeFast_eq_core (MA_u W_lo B J T r s_hi : ℕ) :
    greedySqAndSlopeFast MA_u W_lo B J T r s_hi =
      let L := min (2 * J) r
      let jf := min L (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo)
      greedySqAndSlopeCore greedyBlockStep (tailCapU MA_u B J T) MA_u r s_hi L jf := by
  have hgbs : greedyBlockStepFast = greedyBlockStep := by
    funext r a b c d e; exact greedyBlockStepFast_eq r a b c d e
  have htcu (j : ℕ) :
      (bif j.ble (2 * J) then min (capW8000F ((2 * (B + 5 * J + 9 * T)) / j)) MA_u else 0) =
      tailCapU MA_u B J T j := by
    simpa only [tailCapUFast, nadd_eq, nmul_eq, ndiv_eq, nmin_eq] using tailCapUFast_eq MA_u B J T j
  have hWcond : (bif Nat.beq W_lo 0 then 0 else Nat.div (Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))) W_lo) =
      (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo) := by
    cases h : Nat.beq W_lo 0 <;> simp [show (W_lo == 0) = Nat.beq W_lo 0 from rfl, h, ndiv_eq]
  have hmin (a b : ℕ) : (bif Nat.ble a b then a else b) = min a b := nmin_eq a b
  have hmax1 (a : ℕ) : (bif Nat.ble 1 a then a else 1) = max 1 a := nmax_eq 1 a
  unfold greedySqAndSlopeFast; dsimp only
  rw [hmin, hWcond, hmin]
  set L := min (2 * J) r
  set jf := min L (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo)
  cases hsle : Nat.ble s_hi (Nat.mul 4 jf)
  · simp only [Bool.cond_false]
    unfold greedySqAndSlopeCore
    simp only [hgbs, nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nmax_eq, htcu]
    rfl
  · simp only [Bool.cond_true]
    have hle : s_hi ≤ 4 * jf := Nat.le_of_ble_eq_true hsle
    unfold greedySqAndSlopeCore
    simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmod_eq, nmin_eq, nmax_eq, hmax1]
    rw [greedyBlockStep_flat_eq MA_u r jf s_hi hle]
    have hje : min ((s_hi + 3) / 4) jf = (s_hi + 3) / 4 := min_eq_left (by omega)
    have hrs : (bif Nat.beq (s_hi % 4) 0 then 0 else s_hi % 4 * (2 * (r - s_hi / 4 - 1) + 1)) =
        (if (s_hi % 4 == 0) = true then 0 else s_hi % 4 * (2 * (r - s_hi / 4 - 1) + 1)) := by
      cases h : Nat.beq (s_hi % 4) 0 <;> simp [show (s_hi % 4 == 0) = Nat.beq (s_hi % 4) 0 from rfl, h]
    rw [hrs, hje]
    simp only [show Nat.beq 0 0 = true by decide, show Nat.ble 1 0 = false by decide]
    set lin1 := MA_u * (4 * (s_hi / 4) * (2 * r - s_hi / 4) +
      if (s_hi % 4 == 0) = true then 0 else s_hi % 4 * (2 * (r - s_hi / 4 - 1) + 1))
    cases hlt : Nat.ble lin1 (4 * r * r * MA_u) <;> simp

private theorem greedySqAndSlopeFast_eq (MA_u W_lo B J T r s_hi : ℕ) :
    (greedySqAndSlopeFast MA_u W_lo B J T r s_hi).1 = greedySq4M_blk MA_u W_lo B J T r s_hi ∧
    (greedySqAndSlopeFast MA_u W_lo B J T r s_hi).2 = greedySSlope24k MA_u W_lo B J T r s_hi := by
  rw [greedySqAndSlopeFast_eq_core]
  unfold greedySq4M_blk greedySSlope24k
  exact greedySqAndSlope_gen greedyBlockStep (tailCapU MA_u B J T) greedyBlockStep_zero_rem
    MA_u r s_hi (min (2 * J) r) (min (min (2 * J) r) (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo))

private theorem greedySqFastOnly_eq (MA_u W_lo B J T r s_hi : ℕ) :
    greedySqFastOnly MA_u W_lo B J T r s_hi = greedySq4M_blk MA_u W_lo B J T r s_hi := by
  have hgbs : greedyBlockStepFast = greedyBlockStep := by
    funext r a b c d e; exact greedyBlockStepFast_eq r a b c d e
  have htcu (j : ℕ) :
      (bif Nat.ble j (Nat.mul 2 J) then nmin (capW8000F (Nat.div (Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))) j)) MA_u else 0) =
      tailCapU MA_u B J T j := by
    simpa [tailCapUFast] using tailCapUFast_eq MA_u B J T j
  have hWcond : (bif Nat.beq W_lo 0 then 0 else Nat.div (Nat.mul 2 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T))) W_lo) =
      (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo) := by
    cases h : Nat.beq W_lo 0 <;> simp [show (W_lo == 0) = Nat.beq W_lo 0 from rfl, h, ndiv_eq]
  have hmin (a b : ℕ) : (bif Nat.ble a b then a else b) = min a b := nmin_eq a b
  rw [← (greedySqAndSlopeFast_eq MA_u W_lo B J T r s_hi).1]
  unfold greedySqFastOnly greedySqAndSlopeFast; dsimp only
  rw [hmin, hWcond, hmin]
  set L := min (2 * J) r
  set jf := min L (if W_lo == 0 then 0 else (2 * (B + 5 * J + 9 * T)) / W_lo)
  cases hsle : Nat.ble s_hi (Nat.mul 4 jf)
  · simp only [Bool.cond_false]
    generalize greedyBlockStepFast r 0 jf (Nat.mul 4 MA_u) (Nat.mul s_hi MA_u) 0 = p1
    rcases p1 with ⟨rem1, lin1⟩; dsimp only
    cases h1 : Nat.beq rem1 0
    · cases hL : Nat.ble L jf
      · simp only [Bool.false_or, Bool.cond_false]
        generalize greedyBlockStepFast r jf _ _ rem1 lin1 = p2; rcases p2 with ⟨rem2, lin2⟩; dsimp only
        cases h2 : Nat.beq rem2 0
        · simp only [Bool.cond_false]
          generalize greedyBlockStepFast r _ _ _ rem2 lin2 = p3; rcases p3 with ⟨rem3, lin3⟩; dsimp only
          cases h3 : Nat.beq rem3 0
          · simp only [Bool.cond_false]
            generalize greedyBlockStepFast r _ _ _ rem3 lin3 = p4; rcases p4 with ⟨rem4, lin4⟩; dsimp only
            cases h4 : Nat.beq rem4 0 <;> simp
          · simp
        · simp
      · simp
    · simp
  · simp only [Bool.cond_true]

@[inline] def baLinWeightsFast (G : BAGram) (qb qj qt : ℕ) : ℕ × ℕ × ℕ :=
  let qbb := nmax qb qj; let qtt := nmin qt (Nat.div qj 3)
  let uq := Nat.sub qbb qj; let vq := Nat.sub qj (Nat.mul 3 qtt)
  let l0 := Nat.add (Nat.add (Nat.mul G.g00 uq) (Nat.mul G.g01 vq)) (Nat.mul G.g02 qtt)
  let l1 := Nat.add (Nat.add (Nat.mul G.g01 uq) (Nat.mul G.g11 vq)) (Nat.mul G.g12 qtt)
  let l2 := Nat.add (Nat.add (Nat.mul G.g02 uq) (Nat.mul G.g12 vq)) (Nat.mul G.g22 qtt)
  (l0, Nat.sub l1 l0, Nat.sub l2 (Nat.mul 3 l1))

private theorem baLinWeightsFast_eq (G : BAGram) (qb qj qt : ℕ) :
    baLinWeightsFast G qb qj qt = baLinWeights G qb qj qt := by
  unfold baLinWeightsFast baLinWeights; simp only [nmax_eq, nmin_eq]; rfl

@[inline] def evalBALinFast (p : ℕ × ℕ × ℕ) (B J T : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul p.1 (nmax B J)) (Nat.mul p.2.1 J)) (Nat.mul p.2.2 T)

private theorem evalBALinFast_eq (p : ℕ × ℕ × ℕ) (B J T : ℕ) :
    evalBALinFast p B J T = evalBALin p B J T := by
  unfold evalBALinFast evalBALin; simp only [nmax_eq]; rfl

@[inline] def chkEndOne (ak v0 v1 s0 s1 : ℕ) : Bool :=
  bif nlt (Nat.mul 40000 (Nat.mul ak v0)) s0 then nlt (Nat.mul 40000 (Nat.mul ak v1)) s1 else false

def slopesEndFastP (a : Alpha14) (B J T r0 b1 j1 t1 r1 : ℕ) : Bool :=
  let s0 := Nat.mul 1000000000 r0; let s1 := Nat.mul 1000000000 r1
  bif chkEndOne a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) (Nat.add (Nat.add b1 (Nat.mul 5 j1)) (Nat.mul 9 t1)) s0 s1 then true else
  bif chkEndOne a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) (Nat.add (Nat.add b1 (Nat.mul 10 j1)) (Nat.mul 18 t1)) s0 s1 then true else
  bif chkEndOne a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) (Nat.add (Nat.add b1 (Nat.mul 20 j1)) (Nat.mul 35 t1)) s0 s1 then true else
  bif chkEndOne a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) (Nat.add (Nat.add (Nat.mul 2 b1) (Nat.mul 5 j1)) (Nat.mul 10 t1)) s0 s1 then true else
  bif chkEndOne a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) (Nat.add (Nat.add b1 (Nat.mul 3 j1)) (Nat.mul 18 t1)) s0 s1 then true else
  bif chkEndOne a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) (Nat.add (Nat.add b1 (Nat.mul 8 j1)) (Nat.mul 5 t1)) s0 s1 then true else
  bif chkEndOne a.a6 (Nat.add B (Nat.mul 5 J)) (Nat.add b1 (Nat.mul 5 j1)) s0 s1 then true else
  bif chkEndOne a.a7 (Nat.add B (Nat.mul 10 J)) (Nat.add b1 (Nat.mul 10 j1)) s0 s1 then true else
  bif chkEndOne a.a8 (Nat.add B (Nat.mul 16 J)) (Nat.add b1 (Nat.mul 16 j1)) s0 s1 then true else
  bif chkEndOne a.a9 (Nat.add B (Nat.mul 25 J)) (Nat.add b1 (Nat.mul 25 j1)) s0 s1 then true else
  bif chkEndOne a.a10 (Nat.add B (Nat.mul 40 J)) (Nat.add b1 (Nat.mul 40 j1)) s0 s1 then true else
  bif chkEndOne a.a11 (Nat.add B (Nat.mul 70 J)) (Nat.add b1 (Nat.mul 70 j1)) s0 s1 then true else
  bif chkEndOne a.a12 (Nat.add B (Nat.mul 2 J)) (Nat.add b1 (Nat.mul 2 j1)) s0 s1 then true else
  chkEndOne a.a13 B b1 s0 s1

@[inline] def chkSlopeOne (ak v rhs : ℕ) : Bool :=
  Nat.ble rhs (Nat.mul 40000 (Nat.mul ak v))

def slopesChkFastP (a : Alpha14) (B J T rhs : ℕ) : Bool :=
  bif !(chkSlopeOne a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) rhs) then false else
  bif !(chkSlopeOne a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) rhs) then false else
  bif !(chkSlopeOne a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) rhs) then false else
  bif !(chkSlopeOne a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) rhs) then false else
  bif !(chkSlopeOne a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) rhs) then false else
  bif !(chkSlopeOne a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) rhs) then false else
  bif !(chkSlopeOne a.a6 (Nat.add B (Nat.mul 5 J)) rhs) then false else
  bif !(chkSlopeOne a.a7 (Nat.add B (Nat.mul 10 J)) rhs) then false else
  bif !(chkSlopeOne a.a8 (Nat.add B (Nat.mul 16 J)) rhs) then false else
  bif !(chkSlopeOne a.a9 (Nat.add B (Nat.mul 25 J)) rhs) then false else
  bif !(chkSlopeOne a.a10 (Nat.add B (Nat.mul 40 J)) rhs) then false else
  bif !(chkSlopeOne a.a11 (Nat.add B (Nat.mul 70 J)) rhs) then false else
  bif !(chkSlopeOne a.a12 (Nat.add B (Nat.mul 2 J)) rhs) then false else
  chkSlopeOne a.a13 B rhs

private theorem slopesEndpointReject_of_one {alpha_N : Array ℕ} {B J T r0 b1 j1 t1 r1 : ℕ}
    {k : ℕ} (hk : k < 14)
    (h0 : alpha_N[k]! * slopeVal k B J T * (4 * EX_DEN) < r0 * SCALE_A)
    (h1 : alpha_N[k]! * slopeVal k b1 j1 t1 * (4 * EX_DEN) < r1 * SCALE_A) :
    slopesEndpointReject alpha_N B J T r0 b1 j1 t1 r1 14 = true := by
  have hgo : ∀ m, k < m → slopesEndpointReject alpha_N B J T r0 b1 j1 t1 r1 m = true := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hkm
      unfold slopesEndpointReject; dsimp only
      by_cases heq : k = m
      · subst heq
        have h0' : 4 * EX_DEN * alpha_N[k]! * slopeVal k B J T < r0 * SCALE_A := by
          have : 4 * EX_DEN * alpha_N[k]! * slopeVal k B J T = alpha_N[k]! * slopeVal k B J T * (4 * EX_DEN) := by ring
          omega
        have h1' : 4 * EX_DEN * alpha_N[k]! * slopeVal k b1 j1 t1 < r1 * SCALE_A := by
          have : 4 * EX_DEN * alpha_N[k]! * slopeVal k b1 j1 t1 = alpha_N[k]! * slopeVal k b1 j1 t1 * (4 * EX_DEN) := by ring
          omega
        rw [ite_eq_left (by simp [h0', h1'])]
      · split_ifs
        · rfl
        · exact ih (by omega)
  exact hgo 14 hk

private theorem chkEndOne_elim {ak v0 v1 s0 s1 : ℕ}
    (h : chkEndOne ak v0 v1 s0 s1 = true) :
    40000 * (ak * v0) < s0 ∧ 40000 * (ak * v1) < s1 := by
  unfold chkEndOne at h
  cases h0 : nlt (Nat.mul 40000 (Nat.mul ak v0)) s0
  · rw [h0] at h; cases h
  · rw [h0] at h; simp only [Bool.cond_true] at h
    rw [nlt_eq, decide_eq_true_eq] at h0 h
    simp only [nmul_eq] at h0 h
    exact ⟨h0, h⟩

private theorem slopesEndFastP_imp {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {B J T r0 b1 j1 t1 r1 : ℕ}
    (h : slopesEndFastP (Alpha14.ofList alpha_N.toList) B J T r0 b1 j1 t1 r1 = true) :
    slopesEndpointReject alpha_N B J T r0 b1 j1 t1 r1 14 = true := by
  set a := Alpha14.ofList alpha_N.toList
  have hg (k : ℕ) (hk : k < 14) : a.get k = alpha_N[k]! := Alpha14.get_ofList_eq hsz hk
  have h4 : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
  have hs : SCALE_A = 1000000000 := by unfold SCALE_A; norm_num
  have hstep (k : ℕ) (hk : k < 14) (ak v0 v1 : ℕ) (hak : ak = a.get k)
      (hv0 : v0 = slopeVal k B J T) (hv1 : v1 = slopeVal k b1 j1 t1)
      (d : Bool) (h : (bif chkEndOne ak v0 v1 (Nat.mul 1000000000 r0) (Nat.mul 1000000000 r1) then true else d) = true)
      (hd : d = true → slopesEndpointReject alpha_N B J T r0 b1 j1 t1 r1 14 = true) :
      slopesEndpointReject alpha_N B J T r0 b1 j1 t1 r1 14 = true := by
    cases hc : chkEndOne ak v0 v1 (Nat.mul 1000000000 r0) (Nat.mul 1000000000 r1)
    · rw [hc] at h; exact hd h
    · obtain ⟨h0, h1⟩ := chkEndOne_elim hc
      rw [hak, hg k hk, hv0, nmul_eq] at h0; rw [hak, hg k hk, hv1, nmul_eq] at h1
      have h0' : alpha_N[k]! * slopeVal k B J T * (4 * EX_DEN) < r0 * SCALE_A := by rw [h4, hs]; linarith
      have h1' : alpha_N[k]! * slopeVal k b1 j1 t1 * (4 * EX_DEN) < r1 * SCALE_A := by rw [h4, hs]; linarith
      exact slopesEndpointReject_of_one hk h0' h1'
  unfold slopesEndFastP at h; dsimp only at h
  refine hstep 0 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 1 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 2 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 3 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 4 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 5 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 6 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 7 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 8 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 9 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 10 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 11 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  refine hstep 12 (by decide) _ _ _ rfl rfl rfl _ h fun h => ?_
  obtain ⟨h0, h1⟩ := chkEndOne_elim h
  have h13 : a.a13 = alpha_N[13]! := hg 13 (by decide)
  rw [h13, nmul_eq] at h0 h1
  have h0' : alpha_N[13]! * slopeVal 13 B J T * (4 * EX_DEN) < r0 * SCALE_A := by
    rw [h4, hs]; change alpha_N[13]! * B * 40000 < r0 * 1000000000; linarith
  have h1' : alpha_N[13]! * slopeVal 13 b1 j1 t1 * (4 * EX_DEN) < r1 * SCALE_A := by
    rw [h4, hs]; change alpha_N[13]! * b1 * 40000 < r1 * 1000000000; linarith
  exact slopesEndpointReject_of_one (k := 13) (by decide) h0' h1'

private theorem slopesCheckLoop_eq_false_of_one {alpha_N : Array ℕ} {B J T rhs : ℕ}
    {k : ℕ} (hk : k < 14) (hlt : alpha_N[k]! * slopeVal k B J T * (4 * EX_DEN) < rhs) :
    slopesCheckLoop alpha_N B J T rhs (4 * EX_DEN) 14 = false := by
  have hgo : ∀ m, k < m → slopesCheckLoop alpha_N B J T rhs (4 * EX_DEN) m = false := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hkm
      simp only [slopesCheckLoop]
      by_cases heq : k = m
      · subst heq
        have hlt' : ¬ (rhs ≤ 4 * EX_DEN * alpha_N[k]! * slopeVal k B J T) := by
          have : 4 * EX_DEN * alpha_N[k]! * slopeVal k B J T = alpha_N[k]! * slopeVal k B J T * (4 * EX_DEN) := by ring
          omega
        rw [ite_eq_right hlt']
      · split_ifs
        · exact ih (by omega)
        · rfl
  exact hgo 14 hk

private theorem slopesChkFastP_false_imp {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {B J T rhs : ℕ}
    (h : slopesChkFastP (Alpha14.ofList alpha_N.toList) B J T rhs = false) :
    slopesCheckLoop alpha_N B J T rhs (4 * EX_DEN) 14 = false := by
  set a := Alpha14.ofList alpha_N.toList
  have hg (k : ℕ) (hk : k < 14) : a.get k = alpha_N[k]! := Alpha14.get_ofList_eq hsz hk
  have h4 : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
  have hstep (k : ℕ) (hk : k < 14) (ak v : ℕ) (hak : ak = a.get k) (hv : v = slopeVal k B J T)
      (d : Bool) (h : (bif !(chkSlopeOne ak v rhs) then false else d) = false)
      (hd : d = false → slopesCheckLoop alpha_N B J T rhs (4 * EX_DEN) 14 = false) :
      slopesCheckLoop alpha_N B J T rhs (4 * EX_DEN) 14 = false := by
    cases hc : chkSlopeOne ak v rhs
    · unfold chkSlopeOne at hc
      have hlt : ak * v * (4 * EX_DEN) < rhs := by
        have hlt' := ble_false_lt hc; simp only [nmul_eq] at hlt'; rw [h4]; linarith
      rw [hak, hg k hk, hv] at hlt
      exact slopesCheckLoop_eq_false_of_one hk hlt
    · rw [hc] at h; exact hd h
  unfold slopesChkFastP at h
  refine hstep 0 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 1 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 2 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 3 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 4 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 5 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 6 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 7 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 8 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 9 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 10 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 11 (by decide) _ _ rfl rfl _ h fun h => ?_
  refine hstep 12 (by decide) _ _ rfl rfl _ h fun h => ?_
  have hlt : a.a13 * B * (4 * EX_DEN) < rhs := by
    unfold chkSlopeOne at h
    have hlt' := ble_false_lt h; simp only [nmul_eq] at hlt'; rw [h4]; linarith
  have h13 : a.a13 = alpha_N[13]! := hg 13 (by decide)
  rw [h13] at hlt
  exact slopesCheckLoop_eq_false_of_one (k := 13) (by decide) hlt

@[inline] private def chkSlope25 (ak v rhs25 : ℕ) : Bool :=
  Nat.ble rhs25 (Nat.mul ak v)

def slopesFailIdxP (a : Alpha14) (B J T rhs25 : ℕ) : ℕ :=
  bif !(chkSlope25 a.a13 B rhs25) then 13 else
  bif !(chkSlope25 a.a12 (Nat.add B (Nat.mul 2 J)) rhs25) then 12 else
  bif !(chkSlope25 a.a6 (Nat.add B (Nat.mul 5 J)) rhs25) then 6 else
  bif !(chkSlope25 a.a0 (Nat.add (Nat.add B (Nat.mul 5 J)) (Nat.mul 9 T)) rhs25) then 0 else
  bif !(chkSlope25 a.a3 (Nat.add (Nat.add (Nat.mul 2 B) (Nat.mul 5 J)) (Nat.mul 10 T)) rhs25) then 3 else
  bif !(chkSlope25 a.a5 (Nat.add (Nat.add B (Nat.mul 8 J)) (Nat.mul 5 T)) rhs25) then 5 else
  bif !(chkSlope25 a.a1 (Nat.add (Nat.add B (Nat.mul 10 J)) (Nat.mul 18 T)) rhs25) then 1 else
  bif !(chkSlope25 a.a7 (Nat.add B (Nat.mul 10 J)) rhs25) then 7 else
  bif !(chkSlope25 a.a4 (Nat.add (Nat.add B (Nat.mul 3 J)) (Nat.mul 18 T)) rhs25) then 4 else
  bif !(chkSlope25 a.a8 (Nat.add B (Nat.mul 16 J)) rhs25) then 8 else
  bif !(chkSlope25 a.a2 (Nat.add (Nat.add B (Nat.mul 20 J)) (Nat.mul 35 T)) rhs25) then 2 else
  bif !(chkSlope25 a.a9 (Nat.add B (Nat.mul 25 J)) rhs25) then 9 else
  bif !(chkSlope25 a.a10 (Nat.add B (Nat.mul 40 J)) rhs25) then 10 else
  bif !(chkSlope25 a.a11 (Nat.add B (Nat.mul 70 J)) rhs25) then 11 else 14

private theorem slopesFailIdxP_lt14 {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {B J T rhs25 k : ℕ} (hk : k < 14)
    (h : slopesFailIdxP (Alpha14.ofList alpha_N.toList) B J T rhs25 = k) :
    alpha_N[k]! * slopeVal k B J T < rhs25 := by
  set a := Alpha14.ofList alpha_N.toList
  have hg (m : ℕ) (hm : m < 14) : a.get m = alpha_N[m]! := Alpha14.get_ofList_eq hsz hm
  have hstep (m : ℕ) (hm : m < 14) (ak v : ℕ) (hak : ak = a.get m) (hv : v = slopeVal m B J T)
      (d : ℕ) (hd : d = k → alpha_N[k]! * slopeVal k B J T < rhs25)
      (h1 : (bif !(chkSlope25 ak v rhs25) then m else d) = k) :
      alpha_N[k]! * slopeVal k B J T < rhs25 := by
    cases hc : chkSlope25 ak v rhs25
    · rw [hc] at h1; simp only [Bool.not_false, Bool.cond_true] at h1; subst h1
      unfold chkSlope25 at hc
      have hlt := ble_false_lt hc; simp only [nmul_eq] at hlt
      rw [hak, hg m hm, hv] at hlt; exact hlt
    · rw [hc] at h1; exact hd h1
  unfold slopesFailIdxP at h
  refine hstep 13 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 12 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 6 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 0 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 3 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 5 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 1 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 7 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 4 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 8 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 2 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 9 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  refine hstep 10 (by decide) _ _ rfl rfl _ (fun h => ?_) h
  exact hstep 11 (by decide) _ _ rfl rfl 14 (fun h => by omega) h

private def slopeCoeffsCanFit (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 5, 9) | 1 => (1, 10, 18) | 2 => (1, 20, 35) | 3 => (2, 5, 10)
  | 4 => (1, 3, 18) | 5 => (1, 8, 5) | 6 => (1, 5, 0) | 7 => (1, 10, 0)
  | 8 => (1, 16, 0) | 9 => (1, 25, 0) | 10 => (1, 40, 0) | 11 => (1, 70, 0)
  | 12 => (1, 2, 0) | _ => (1, 0, 0)

private theorem slopeCoeffsCanFit_eq (k b j t : ℕ) :
    (slopeCoeffsCanFit k).1 * b + (slopeCoeffsCanFit k).2.1 * j + (slopeCoeffsCanFit k).2.2 * t = slopeVal k b j t := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;>
    simp only [slopeCoeffsCanFit, slopeVal, one_mul, zero_mul, add_zero]

/-- Exact piecewise-linear-jump `canFit` loop (100% structural recursion on `iter`, 40000-cancelled,
    exact `baStepB`/`baStepJ` slopes for `max(rb, rj)`!). -/
def canFitE0JumpP (b_lo j_lo t_lo W_lo MA_u MA480 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T sE r_max step4E baStepB baStepJ rhsD slRhsD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | _, 0, _ => false
  | iter + 1, fuel + 1, e0 =>
    let rb := Nat.sub B (Nat.mul e0 b_lo); let rj := Nat.sub J (Nat.mul e0 j_lo); let rt := Nat.sub T (Nat.mul e0 t_lo)
    let sub := Nat.mul e0 step4E
    bif Nat.ble sE sub then true else
    bif Nat.beq rj 0 then false else
    let rem4E := Nat.sub sE sub
    let baV := evalBALinFast wG0 rb rj rt
    let baRhs := Nat.mul rem4E MA480
    bif nlt baV baRhs then
      bif Nat.ble rj rb then
        bif Nat.ble rhsD baStepB then
          bif Nat.ble b_lo j_lo then false
          else
            let skip := Nat.div (Nat.sub rb rj) (Nat.sub b_lo j_lo)
            canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
        else
          let sk0 := Nat.div (Nat.sub (Nat.sub baRhs baV) 1) (Nat.sub rhsD baStepB)
          let skip := bif Nat.ble b_lo j_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rb rj) (Nat.sub b_lo j_lo))
          canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
      else
        bif Nat.ble rhsD baStepJ then
          bif Nat.ble j_lo b_lo then false
          else
            let skip := Nat.div (Nat.sub rj rb) (Nat.sub j_lo b_lo)
            canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
        else
          let sk0 := Nat.div (Nat.sub (Nat.sub baRhs baV) 1) (Nat.sub rhsD baStepJ)
          let skip := bif Nat.ble j_lo b_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rj rb) (Nat.sub j_lo b_lo))
          canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
    else
      let rhs25 := Nat.mul 25000 rem4E
      let fk := slopesFailIdxP a rb rj rt rhs25
      bif nlt fk 14 then
        let sc := slopeCoeffsCanFit fk; let ak := a.get fk
        let svStep := Nat.add (Nat.add (Nat.mul sc.1 b_lo) (Nat.mul sc.2.1 j_lo)) (Nat.mul sc.2.2 t_lo)
        let slD := Nat.mul ak svStep
        bif Nat.ble slRhsD slD then false
        else
          let sv := Nat.add (Nat.add (Nat.mul sc.1 rb) (Nat.mul sc.2.1 rj)) (Nat.mul sc.2.2 rt)
          let skip := Nat.div (Nat.sub (Nat.sub rhs25 (Nat.mul ak sv)) 1) (Nat.sub slRhsD slD)
          canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
      else
        bif Nat.ble (Nat.mul rem4E MA_u) (Nat.mul 40000 (tailCapSumBlkFast MA_u W_lo rb rj rt (nmin (Nat.mul 2 rj) (nmax 1 (Nat.sub r_max e0))))) then true
        else canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter fuel (Nat.add e0 1)

def canFitFast24kP (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T s_lo r_max : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then true else
  bif Nat.beq J 0 then false else
    let MA480 := Nat.mul 480000000000 MA_u
    let emax := nmin (Nat.div (Nat.add s_lo 3) 4) (nmin (Nat.div B b_lo) (nmin (Nat.div J j_lo) (Nat.div T t_lo)))
    let step4E := Nat.mul 4 (Nat.add 10000 ex_num)
    let baStepB := Nat.add (Nat.add (Nat.mul wG0.1 b_lo) (Nat.mul wG0.2.1 j_lo)) (Nat.mul wG0.2.2 t_lo)
    let baStepJ := Nat.add (Nat.add (Nat.mul wG0.1 j_lo) (Nat.mul wG0.2.1 j_lo)) (Nat.mul wG0.2.2 t_lo)
    bif canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T (Nat.mul 10000 s_lo) r_max step4E baStepB baStepJ
      (Nat.mul step4E MA480) (Nat.mul 25000 step4E) (Nat.add emax 1) (Nat.add emax 1) 0 then
      (let MA1920 := Nat.mul 19200000000000000 MA_u
       let sub1 := Nat.mul emax step4E; let rem0 := Nat.mul 10000 s_lo
       match nlt sub1 rem0 with
       | true =>
         let rem1 := Nat.sub rem0 sub1
         let b1 := Nat.sub B (Nat.mul emax b_lo); let j1 := Nat.sub J (Nat.mul emax j_lo); let t1 := Nat.sub T (Nat.mul emax t_lo)
         let baFail := match nlt (Nat.mul 40000 (evalBALinFast wG0 B J T)) (Nat.mul rem0 MA1920) with
           | true => nlt (Nat.mul 40000 (evalBALinFast wG0 b1 j1 t1)) (Nat.mul rem1 MA1920)
           | false => false
         bif baFail then false else
         bif slopesEndFastP a B J T rem0 b1 j1 t1 rem1 then false else
         match nlt (Nat.mul 4 (tailCapSumBlkFast MA_u W_lo B J T (nmin (Nat.mul 2 J) r_max))) (Nat.mul s_lo MA_u) with
         | true => false
         | false => true
       | false =>
         match nlt (Nat.mul 4 (tailCapSumBlkFast MA_u W_lo B J T (nmin (Nat.mul 2 J) r_max))) (Nat.mul s_lo MA_u) with
         | true => false
         | false => true)
    else false

private theorem canFitE0Loop24k_step_false {b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} {B J T s_lo r_max : ℕ} :
    ∀ fuel e0,
      (∀ d, d < fuel →
        let e := e0 + d
        let rb := B - e * b_lo; let rj := J - e * j_lo; let rt := T - e * t_lo
        let sub := 4 * e * (EX_DEN + ex_num)
        ¬ (s_lo * EX_DEN ≤ sub) ∧
        (rj = 0 ∨
          evalBALin wG0 rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * MA1920 ∨
          (∃ k < 14, alpha_N[k]! * slopeVal k rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * SCALE_A) ∨
          4 * EX_DEN * tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) (max 1 (r_max - e))) < (s_lo * EX_DEN - sub) * MA_u)) →
      canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel e0 = false := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro e0 hall
    obtain ⟨hns, hor⟩ := hall 0 (Nat.zero_lt_succ f)
    simp only [Nat.add_zero] at hns hor
    unfold canFitE0Loop24k; dsimp only
    rw [ite_eq_right hns]
    have hrec : canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max f (e0 + 1) = false :=
      ih (e0 + 1) fun d hd => by simpa only [show e0 + 1 + d = e0 + (d + 1) by omega] using hall (d + 1) (by omega)
    rcases hor with hrj0 | hba | ⟨k, hk, hsl⟩ | htc
    · rw [ite_eq_left (beq_iff_eq.mpr hrj0)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
    · by_cases hrj : (J - e0 * j_lo == 0) = true
      · rw [ite_eq_left hrj]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
      · rw [ite_eq_right hrj, ite_eq_left hba]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
    · by_cases hrj : (J - e0 * j_lo == 0) = true
      · rw [ite_eq_left hrj]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
      · rw [ite_eq_right hrj]
        by_cases hba : evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T - e0 * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920
        · rw [ite_eq_left hba]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
        · rw [ite_eq_right hba, slopesCheckLoop_eq_false_of_one hk hsl]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact hrec
    · by_cases hrj : (J - e0 * j_lo == 0) = true
      · rw [ite_eq_left hrj]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
      · rw [ite_eq_right hrj]
        by_cases hba : evalBALin wG0 (B - e0 * b_lo) (J - e0 * j_lo) (T - e0 * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA1920
        · rw [ite_eq_left hba]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
        · rw [ite_eq_right hba]
          have hhit : (if !(slopesCheckLoop alpha_N (B - e0 * b_lo) (J - e0 * j_lo) (T - e0 * t_lo)
              ((s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * SCALE_A) (4 * EX_DEN) 14) then false
              else !decide (4 * EX_DEN * tailCapSumBlk MA_u W_lo (B - e0 * b_lo) (J - e0 * j_lo) (T - e0 * t_lo)
                (min (2 * (J - e0 * j_lo)) (max 1 (r_max - e0))) < (s_lo * EX_DEN - 4 * e0 * (EX_DEN + ex_num)) * MA_u)) = false := by
            split_ifs <;> simp [htc]
          rw [hhit]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec

private theorem canFitE0JumpP_succ (b_lo j_lo t_lo W_lo MA_u MA480 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter fuel e0 : ℕ) :
    canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD (iter + 1) (fuel + 1) e0 =
    (let rb := Nat.sub B (Nat.mul e0 b_lo); let rj := Nat.sub J (Nat.mul e0 j_lo); let rt := Nat.sub T (Nat.mul e0 t_lo)
     let sub := Nat.mul e0 step4E
     bif Nat.ble sE sub then true else
     bif Nat.beq rj 0 then false else
     let rem4E := Nat.sub sE sub
     let baV := evalBALinFast wG0 rb rj rt
     let baRhs := Nat.mul rem4E MA480
     bif nlt baV baRhs then
       bif Nat.ble rj rb then
         bif Nat.ble rhsD baStepB then
           bif Nat.ble b_lo j_lo then false
           else
             let skip := Nat.div (Nat.sub rb rj) (Nat.sub b_lo j_lo)
             canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
         else
           let sk0 := Nat.div (Nat.sub (Nat.sub baRhs baV) 1) (Nat.sub rhsD baStepB)
           let skip := bif Nat.ble b_lo j_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rb rj) (Nat.sub b_lo j_lo))
           canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
       else
         bif Nat.ble rhsD baStepJ then
           bif Nat.ble j_lo b_lo then false
           else
             let skip := Nat.div (Nat.sub rj rb) (Nat.sub j_lo b_lo)
             canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
         else
           let sk0 := Nat.div (Nat.sub (Nat.sub baRhs baV) 1) (Nat.sub rhsD baStepJ)
           let skip := bif Nat.ble j_lo b_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rj rb) (Nat.sub j_lo b_lo))
           canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
     else
       let rhs25 := Nat.mul 25000 rem4E
       let fk := slopesFailIdxP a rb rj rt rhs25
       bif nlt fk 14 then
         let sc := slopeCoeffsCanFit fk; let ak := a.get fk
         let svStep := Nat.add (Nat.add (Nat.mul sc.1 b_lo) (Nat.mul sc.2.1 j_lo)) (Nat.mul sc.2.2 t_lo)
         let slD := Nat.mul ak svStep
         bif Nat.ble slRhsD slD then false
         else
           let sv := Nat.add (Nat.add (Nat.mul sc.1 rb) (Nat.mul sc.2.1 rj)) (Nat.mul sc.2.2 rt)
           let skip := Nat.div (Nat.sub (Nat.sub rhs25 (Nat.mul ak sv)) 1) (Nat.sub slRhsD slD)
           canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter (Nat.sub fuel skip) (Nat.add (Nat.add e0 1) skip)
       else
         bif Nat.ble (Nat.mul rem4E MA_u) (Nat.mul 40000 (tailCapSumBlkFast MA_u W_lo rb rj rt (nmin (Nat.mul 2 rj) (nmax 1 (Nat.sub r_max e0))))) then true
         else canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 a B J T sE r_max step4E baStepB baStepJ rhsD slRhsD iter fuel (Nat.add e0 1)) := rfl

private theorem canFitE0JumpP_all_false {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) {B J T s_lo r_max : ℕ}
    (hJpos : 0 < J) :
    let MA480 := 480000000000 * MA_u
    let MA1920 := 19200000000000000 * MA_u
    let step4E := 4 * (10000 + ex_num)
    let baStepB := wG0.1 * b_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    let baStepJ := wG0.1 * j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    ∀ iter fuel e0,
      (e0 + fuel - 1) * b_lo ≤ B → (e0 + fuel - 1) * j_lo ≤ J → (e0 + fuel - 1) * t_lo ≤ T →
      canFitE0JumpP b_lo j_lo t_lo W_lo MA_u MA480 ex_num wG0 (Alpha14.ofList alpha_N.toList)
        B J T (10000 * s_lo) r_max step4E baStepB baStepJ (step4E * MA480) (25000 * step4E) iter fuel e0 = false →
      ∀ d, d < fuel →
        let e := e0 + d
        let rb := B - e * b_lo; let rj := J - e * j_lo; let rt := T - e * t_lo
        let sub := 4 * e * (EX_DEN + ex_num)
        ¬ (s_lo * EX_DEN ≤ sub) ∧
        (rj = 0 ∨
          evalBALin wG0 rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * MA1920 ∨
          (∃ k < 14, alpha_N[k]! * slopeVal k rb rj rt * (4 * EX_DEN) < (s_lo * EX_DEN - sub) * SCALE_A) ∨
          4 * EX_DEN * tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) (max 1 (r_max - e))) < (s_lo * EX_DEN - sub) * MA_u) := by
  dsimp only
  set MA480 := 480000000000 * MA_u
  set MA1920 := 19200000000000000 * MA_u
  set step4E := 4 * (10000 + ex_num)
  set baStepB := wG0.1 * b_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
  set baStepJ := wG0.1 * j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
  have hMA_rel : MA1920 = 40000 * MA480 := by dsimp [MA1920, MA480]; ring
  intro iter
  induction iter with
  | zero => intro _ _ _ _ _ h; cases h
  | succ it ih =>
    intro n
    cases n with
    | zero => intro _ _ _ _ _ d hd; omega
    | succ f =>
      intro e0 hBb hBj hBt h d hd
      rw [canFitE0JumpP_succ] at h; dsimp only at h
      have h4E : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
      have hEX : EX_DEN = 10000 := rfl
      have hSC : SCALE_A = 1000000000 := rfl
      have hstep_eq : ∀ x, 4 * x * (EX_DEN + ex_num) = x * step4E := fun x => by rw [hEX]; dsimp [step4E]; ring
      have hsE_eq : s_lo * EX_DEN = 10000 * s_lo := by rw [hEX]; ring
      cases h1 : Nat.ble (10000 * s_lo) (Nat.mul e0 step4E)
      · rw [h1] at h; simp only [Bool.cond_false] at h
        have h1lt : e0 * step4E < 10000 * s_lo := ble_false_lt h1
        cases h2 : Nat.beq (Nat.sub J (Nat.mul e0 j_lo)) 0
        · rw [h2] at h; simp only [Bool.cond_false] at h
          set rb0 := B - e0 * b_lo; set rj0 := J - e0 * j_lo; set rt0 := T - e0 * t_lo
          set rem0 := 10000 * s_lo - e0 * step4E
          have hed_b : (e0 + d) * b_lo ≤ B := le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb
          have hed_j : (e0 + d) * j_lo ≤ J := le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj
          have hed_t : (e0 + d) * t_lo ≤ T := le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt
          have hrb_d : B - (e0 + d) * b_lo + d * b_lo = rb0 := by
            have : (e0 + d) * b_lo = e0 * b_lo + d * b_lo := by ring
            dsimp only [rb0]; omega
          have hrj_d : J - (e0 + d) * j_lo + d * j_lo = rj0 := by
            have : (e0 + d) * j_lo = e0 * j_lo + d * j_lo := by ring
            dsimp only [rj0]; omega
          have hrt_d : T - (e0 + d) * t_lo + d * t_lo = rt0 := by
            have : (e0 + d) * t_lo = e0 * t_lo + d * t_lo := by ring
            dsimp only [rt0]; omega
          cases hba : nlt (evalBALinFast wG0 (Nat.sub B (Nat.mul e0 b_lo)) (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub T (Nat.mul e0 t_lo))) (Nat.mul (Nat.sub (10000 * s_lo) (Nat.mul e0 step4E)) MA480)
          · rw [hba] at h; simp only [Bool.cond_false] at h
            generalize hfk_def : slopesFailIdxP (Alpha14.ofList alpha_N.toList) (Nat.sub B (Nat.mul e0 b_lo)) (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub T (Nat.mul e0 t_lo)) (Nat.mul 25000 (Nat.sub (10000 * s_lo) (Nat.mul e0 step4E))) = fk at h
            cases hfk : nlt fk 14
            · rw [hfk] at h; simp only [Bool.cond_false] at h
              cases htc : Nat.ble (Nat.mul (Nat.sub (10000 * s_lo) (Nat.mul e0 step4E)) MA_u)
                  (Nat.mul 40000 (tailCapSumBlkFast MA_u W_lo (Nat.sub B (Nat.mul e0 b_lo)) (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub T (Nat.mul e0 t_lo))
                    (nmin (Nat.mul 2 (Nat.sub J (Nat.mul e0 j_lo))) (nmax 1 (Nat.sub r_max e0)))))
              · rw [htc] at h; simp only [Bool.cond_false] at h
                by_cases hd0 : d = 0
                · subst hd0; simp only [Nat.add_zero]
                  refine ⟨by rw [hstep_eq, hsE_eq]; omega, Or.inr (Or.inr (Or.inr ?_))⟩
                  have hlt := ble_false_lt htc
                  simp only [nmul_eq, nsub_eq, nmin_eq, nmax_eq, tailCapSumBlkFast_eq] at hlt
                  rw [h4E, hstep_eq, hsE_eq]; exact hlt
                · have hrec := ih f (e0 + 1)
                    (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                    (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                    (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - 1) (by omega)
                  simpa only [show e0 + 1 + (d - 1) = e0 + d by omega] using hrec
              · rw [htc] at h; simp only [Bool.cond_true] at h; cases h
            · rw [hfk] at h; simp only [Bool.cond_true] at h
              have hfk14 : fk < 14 := by rw [nlt_eq] at hfk; exact of_decide_eq_true hfk
              have hsl0 : alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 < 25000 * rem0 :=
                slopesFailIdxP_lt14 hsz hfk14 hfk_def
              have hgk : (Alpha14.ofList alpha_N.toList).get fk = alpha_N[fk]! := Alpha14.get_ofList_eq hsz hfk14
              have hsv_step : (slopeCoeffsCanFit fk).1 * b_lo + (slopeCoeffsCanFit fk).2.1 * j_lo + (slopeCoeffsCanFit fk).2.2 * t_lo = slopeVal fk b_lo j_lo t_lo :=
                slopeCoeffsCanFit_eq fk b_lo j_lo t_lo
              have hsv_cur : (slopeCoeffsCanFit fk).1 * rb0 + (slopeCoeffsCanFit fk).2.1 * rj0 + (slopeCoeffsCanFit fk).2.2 * rt0 = slopeVal fk rb0 rj0 rt0 :=
                slopeCoeffsCanFit_eq fk rb0 rj0 rt0
              have hsv_lin : slopeVal fk (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) + d * slopeVal fk b_lo j_lo t_lo = slopeVal fk rb0 rj0 rt0 := by
                rw [← slopeVal_mul, ← slopeVal_add, hrb_d, hrj_d, hrt_d]
              have hgoal_of (hgap : d * (25000 * step4E) + alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 <
                  25000 * rem0 + d * (alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo)) :
                  ¬ (s_lo * EX_DEN ≤ 4 * (e0 + d) * (EX_DEN + ex_num)) ∧
                  (J - (e0 + d) * j_lo = 0 ∨
                    evalBALin wG0 (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * MA1920 ∨
                    (∃ k < 14, alpha_N[k]! * slopeVal k (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * SCALE_A) ∨
                    4 * EX_DEN * tailCapSumBlk MA_u W_lo (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) (min (2 * (J - (e0 + d) * j_lo)) (max 1 (r_max - (e0 + d)))) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * MA_u) := by
                have hprod : alpha_N[fk]! * slopeVal fk (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) +
                    d * (alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo) = alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 := by
                  calc alpha_N[fk]! * slopeVal fk (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) +
                        d * (alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo)
                      = alpha_N[fk]! * (slopeVal fk (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) + d * slopeVal fk b_lo j_lo t_lo) := by ring
                    _ = alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 := by rw [hsv_lin]
                have hns : d * step4E < rem0 := by
                  have h1m : d * step4E * 25000 < rem0 * 25000 := by
                    have : d * (25000 * step4E) < 25000 * rem0 := by omega
                    linarith
                  exact Nat.lt_of_mul_lt_mul_right h1m
                have hrem_d : s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num) = rem0 - d * step4E := by
                  rw [hsE_eq, hstep_eq]; dsimp only [rem0]
                  have : (e0 + d) * step4E = e0 * step4E + d * step4E := by ring
                  omega
                have hns_e : ¬ (s_lo * EX_DEN ≤ 4 * (e0 + d) * (EX_DEN + ex_num)) := by
                  rw [hsE_eq, hstep_eq]
                  have hdist : (e0 + d) * step4E = e0 * step4E + d * step4E := by ring
                  rw [hdist]; omega
                refine ⟨hns_e, Or.inr (Or.inr (Or.inl ⟨fk, hfk14, ?_⟩))⟩
                rw [h4E, hSC, hrem_d]
                have hrem_mul : (rem0 - d * step4E) * 25000 + d * (25000 * step4E) = 25000 * rem0 := by
                  have h1m : d * step4E ≤ rem0 := le_of_lt hns
                  calc (rem0 - d * step4E) * 25000 + d * (25000 * step4E)
                      = (rem0 - d * step4E + d * step4E) * 25000 := by ring
                    _ = 25000 * rem0 := by rw [Nat.sub_add_cancel h1m]; ring
                have hlt25 : alpha_N[fk]! * slopeVal fk (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) < (rem0 - d * step4E) * 25000 := by omega
                linarith
              set slD := Nat.mul ((Alpha14.ofList alpha_N.toList).get fk) (Nat.add (Nat.add (Nat.mul (slopeCoeffsCanFit fk).1 b_lo) (Nat.mul (slopeCoeffsCanFit fk).2.1 j_lo)) (Nat.mul (slopeCoeffsCanFit fk).2.2 t_lo))
              have hslD_eq : slD = alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo := by
                change ((Alpha14.ofList alpha_N.toList).get fk) * ((slopeCoeffsCanFit fk).1 * b_lo + (slopeCoeffsCanFit fk).2.1 * j_lo + (slopeCoeffsCanFit fk).2.2 * t_lo) = _
                rw [hgk, hsv_step]
              cases hdir : Nat.ble (25000 * step4E) slD
              · rw [hdir] at h; simp only [Bool.cond_false] at h
                have hltD : alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo < 25000 * step4E := by
                  have := ble_false_lt hdir; rw [hslD_eq] at this; exact this
                set slV := Nat.mul ((Alpha14.ofList alpha_N.toList).get fk) (Nat.add (Nat.add (Nat.mul (slopeCoeffsCanFit fk).1 (Nat.sub B (Nat.mul e0 b_lo))) (Nat.mul (slopeCoeffsCanFit fk).2.1 (Nat.sub J (Nat.mul e0 j_lo)))) (Nat.mul (slopeCoeffsCanFit fk).2.2 (Nat.sub T (Nat.mul e0 t_lo))))
                have hslV_eq : slV = alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 := by
                  change ((Alpha14.ofList alpha_N.toList).get fk) * ((slopeCoeffsCanFit fk).1 * rb0 + (slopeCoeffsCanFit fk).2.1 * rj0 + (slopeCoeffsCanFit fk).2.2 * rt0) = _
                  rw [hgk, hsv_cur]
                set skip := Nat.div (Nat.sub (Nat.sub (Nat.mul 25000 rem0) slV) 1) (Nat.sub (25000 * step4E) slD)
                by_cases hds : d ≤ skip
                · refine hgoal_of ?_
                  have hdiv : skip * (25000 * step4E - alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo) ≤
                      25000 * rem0 - alpha_N[fk]! * slopeVal fk rb0 rj0 rt0 - 1 := by
                    dsimp only [skip]; rw [hslV_eq, hslD_eq]; exact Nat.div_mul_le_self _ _
                  have hd_le := le_trans (Nat.mul_le_mul_right _ hds) hdiv
                  have hmul_sub : d * (25000 * step4E - alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo) +
                      d * (alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo) = d * (25000 * step4E) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
                  omega
                · have hrec := ih (f - skip) (e0 + 1 + skip)
                    (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                    (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                    (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - (1 + skip)) (by omega)
                  simpa only [show e0 + 1 + skip + (d - (1 + skip)) = e0 + d by omega] using hrec
              · have hgeD : 25000 * step4E ≤ alpha_N[fk]! * slopeVal fk b_lo j_lo t_lo := by
                  have := Nat.le_of_ble_eq_true hdir; rw [hslD_eq] at this; exact this
                have hdm := Nat.mul_le_mul_left d hgeD
                exact hgoal_of (by omega)
          · rw [hba] at h; simp only [Bool.cond_true] at h
            have hba0 : evalBALin wG0 rb0 rj0 rt0 < rem0 * MA480 := by
              rw [nlt_eq] at hba; simp only [nmul_eq, nsub_eq, evalBALinFast_eq, decide_eq_true_eq] at hba; exact hba
            have hgoal_ba {baS : ℕ}
                (hba_lin : evalBALin wG0 (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) + d * baS ≤ evalBALin wG0 rb0 rj0 rt0)
                (hgap : d * (step4E * MA480) + evalBALin wG0 rb0 rj0 rt0 < rem0 * MA480 + d * baS) :
                ¬ (s_lo * EX_DEN ≤ 4 * (e0 + d) * (EX_DEN + ex_num)) ∧
                (J - (e0 + d) * j_lo = 0 ∨
                  evalBALin wG0 (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * MA1920 ∨
                  (∃ k < 14, alpha_N[k]! * slopeVal k (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) * (4 * EX_DEN) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * SCALE_A) ∨
                  4 * EX_DEN * tailCapSumBlk MA_u W_lo (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) (min (2 * (J - (e0 + d) * j_lo)) (max 1 (r_max - (e0 + d)))) < (s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num)) * MA_u) := by
              have hns : d * step4E < rem0 := by
                have h1' : d * (step4E * MA480) < rem0 * MA480 := by omega
                have hMA_pos : 0 < MA480 := by
                  by_contra h0; push Not at h0; have : MA480 = 0 := by omega
                  rw [this, Nat.mul_zero] at h1'; omega
                have h2' : d * step4E * MA480 < rem0 * MA480 := by rw [Nat.mul_assoc]; exact h1'
                exact Nat.lt_of_mul_lt_mul_right h2'
              have hrem_d : s_lo * EX_DEN - 4 * (e0 + d) * (EX_DEN + ex_num) = rem0 - d * step4E := by
                rw [hsE_eq, hstep_eq]; dsimp only [rem0]
                have : (e0 + d) * step4E = e0 * step4E + d * step4E := by ring
                omega
              have hns_e : ¬ (s_lo * EX_DEN ≤ 4 * (e0 + d) * (EX_DEN + ex_num)) := by
                rw [hsE_eq, hstep_eq]
                have hdist : (e0 + d) * step4E = e0 * step4E + d * step4E := by ring
                rw [hdist]; omega
              refine ⟨hns_e, Or.inr (Or.inl ?_)⟩
              rw [h4E, hrem_d, hMA_rel]
              have hrem_mul : (rem0 - d * step4E) * MA480 + d * (step4E * MA480) = rem0 * MA480 := by
                have h1m : d * step4E ≤ rem0 := le_of_lt hns
                calc (rem0 - d * step4E) * MA480 + d * (step4E * MA480)
                    = (rem0 - d * step4E + d * step4E) * MA480 := by ring
                  _ = rem0 * MA480 := by rw [Nat.sub_add_cancel h1m]
              have hlt480 : evalBALin wG0 (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) < (rem0 - d * step4E) * MA480 := by omega
              linarith
            have hba_lin_of_max {s_coord : ℕ}
                (hmax : max (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) + d * s_coord ≤ max rb0 rj0) :
                evalBALin wG0 (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) (T - (e0 + d) * t_lo) +
                  d * (wG0.1 * s_coord + wG0.2.1 * j_lo + wG0.2.2 * t_lo) ≤ evalBALin wG0 rb0 rj0 rt0 := by
              unfold evalBALin
              have h1w := Nat.mul_le_mul_left wG0.1 hmax
              have h2w : wG0.2.1 * (J - (e0 + d) * j_lo) + d * (wG0.2.1 * j_lo) = wG0.2.1 * rj0 := by
                calc wG0.2.1 * (J - (e0 + d) * j_lo) + d * (wG0.2.1 * j_lo)
                    = wG0.2.1 * (J - (e0 + d) * j_lo + d * j_lo) := by ring
                  _ = wG0.2.1 * rj0 := by rw [hrj_d]
              have h3w : wG0.2.2 * (T - (e0 + d) * t_lo) + d * (wG0.2.2 * t_lo) = wG0.2.2 * rt0 := by
                calc wG0.2.2 * (T - (e0 + d) * t_lo) + d * (wG0.2.2 * t_lo)
                    = wG0.2.2 * (T - (e0 + d) * t_lo + d * t_lo) := by ring
                  _ = wG0.2.2 * rt0 := by rw [hrt_d]
              linarith
            cases hrjrb : Nat.ble (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub B (Nat.mul e0 b_lo))
            · -- rb0 < rj0: slope is baStepJ while rb_d <= rj_d
              rw [hrjrb] at h; simp only [Bool.cond_false] at h
              have hrb_lt : rb0 < rj0 := ble_false_lt hrjrb
              have hmax_J (hcap : j_lo ≤ b_lo ∨ d ≤ (rj0 - rb0) / (j_lo - b_lo)) :
                  max (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) + d * j_lo ≤ max rb0 rj0 := by
                have hle_j : B - (e0 + d) * b_lo ≤ J - (e0 + d) * j_lo := by
                  rcases hcap with hjb | hdcap
                  · have : d * j_lo ≤ d * b_lo := Nat.mul_le_mul_left d hjb; omega
                  · by_cases hjb : j_lo ≤ b_lo
                    · have : d * j_lo ≤ d * b_lo := Nat.mul_le_mul_left d hjb; omega
                    · have hdiv := Nat.div_mul_le_self (rj0 - rb0) (j_lo - b_lo)
                      have hmul := le_trans (Nat.mul_le_mul_right (j_lo - b_lo) hdcap) hdiv
                      have hsub_m : d * (j_lo - b_lo) + d * b_lo = d * j_lo := by
                        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                      omega
                omega
              cases hdir : Nat.ble (step4E * MA480) baStepJ
              · rw [hdir] at h; simp only [Bool.cond_false] at h
                have hltD : baStepJ < step4E * MA480 := ble_false_lt hdir
                set sk0 := Nat.div (Nat.sub (Nat.sub (Nat.mul rem0 MA480) (evalBALinFast wG0 (Nat.sub B (Nat.mul e0 b_lo)) (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub T (Nat.mul e0 t_lo)))) 1) (Nat.sub (step4E * MA480) baStepJ)
                set skip := bif Nat.ble j_lo b_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rj0 rb0) (Nat.sub j_lo b_lo))
                by_cases hds : d ≤ skip
                · have hds0 : d ≤ sk0 ∧ (j_lo ≤ b_lo ∨ d ≤ (rj0 - rb0) / (j_lo - b_lo)) := by
                    dsimp only [skip] at hds
                    cases hjb : Nat.ble j_lo b_lo
                    · rw [hjb] at hds; simp only [Bool.cond_false, nmin_eq, ndiv_eq, nsub_eq] at hds
                      exact ⟨le_trans hds (min_le_left _ _), Or.inr (le_trans hds (min_le_right _ _))⟩
                    · rw [hjb] at hds; simp only [Bool.cond_true] at hds
                      exact ⟨hds, Or.inl (Nat.le_of_ble_eq_true hjb)⟩
                  refine hgoal_ba (baS := baStepJ) (hba_lin_of_max (hmax_J hds0.2)) ?_
                  have hdiv : sk0 * (step4E * MA480 - baStepJ) ≤ rem0 * MA480 - evalBALin wG0 rb0 rj0 rt0 - 1 := by
                    dsimp only [sk0]; simp only [evalBALinFast_eq, nmul_eq, nsub_eq]; exact Nat.div_mul_le_self _ _
                  have hd_le := le_trans (Nat.mul_le_mul_right _ hds0.1) hdiv
                  have hmul_sub : d * (step4E * MA480 - baStepJ) + d * baStepJ = d * (step4E * MA480) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
                  omega
                · have hrec := ih (f - skip) (e0 + 1 + skip)
                    (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                    (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                    (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - (1 + skip)) (by omega)
                  simpa only [show e0 + 1 + skip + (d - (1 + skip)) = e0 + d by omega] using hrec
              · rw [hdir] at h; simp only [Bool.cond_true] at h
                have hgeD : step4E * MA480 ≤ baStepJ := Nat.le_of_ble_eq_true hdir
                cases hjb : Nat.ble j_lo b_lo
                · rw [hjb] at h; simp only [Bool.cond_false] at h
                  set skip := Nat.div (Nat.sub rj0 rb0) (Nat.sub j_lo b_lo)
                  by_cases hds : d ≤ skip
                  · have hdm := Nat.mul_le_mul_left d hgeD
                    exact hgoal_ba (baS := baStepJ) (hba_lin_of_max (hmax_J (Or.inr hds))) (by omega)
                  · have hrec := ih (f - skip) (e0 + 1 + skip)
                      (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                      (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                      (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - (1 + skip)) (by omega)
                    simpa only [show e0 + 1 + skip + (d - (1 + skip)) = e0 + d by omega] using hrec
                · have hdm := Nat.mul_le_mul_left d hgeD
                  exact hgoal_ba (baS := baStepJ) (hba_lin_of_max (hmax_J (Or.inl (Nat.le_of_ble_eq_true hjb)))) (by omega)
            · -- rj0 <= rb0: slope is baStepB while rj_d <= rb_d
              rw [hrjrb] at h; simp only [Bool.cond_true] at h
              have hrj_le : rj0 ≤ rb0 := Nat.le_of_ble_eq_true hrjrb
              have hmax_B (hcap : b_lo ≤ j_lo ∨ d ≤ (rb0 - rj0) / (b_lo - j_lo)) :
                  max (B - (e0 + d) * b_lo) (J - (e0 + d) * j_lo) + d * b_lo ≤ max rb0 rj0 := by
                have hle_b : J - (e0 + d) * j_lo ≤ B - (e0 + d) * b_lo := by
                  rcases hcap with hbj | hdcap
                  · have : d * b_lo ≤ d * j_lo := Nat.mul_le_mul_left d hbj; omega
                  · by_cases hbj : b_lo ≤ j_lo
                    · have : d * b_lo ≤ d * j_lo := Nat.mul_le_mul_left d hbj; omega
                    · have hdiv := Nat.div_mul_le_self (rb0 - rj0) (b_lo - j_lo)
                      have hmul := le_trans (Nat.mul_le_mul_right (b_lo - j_lo) hdcap) hdiv
                      have hsub_m : d * (b_lo - j_lo) + d * j_lo = d * b_lo := by
                        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                      omega
                omega
              cases hdir : Nat.ble (step4E * MA480) baStepB
              · rw [hdir] at h; simp only [Bool.cond_false] at h
                have hltD : baStepB < step4E * MA480 := ble_false_lt hdir
                set sk0 := Nat.div (Nat.sub (Nat.sub (Nat.mul rem0 MA480) (evalBALinFast wG0 (Nat.sub B (Nat.mul e0 b_lo)) (Nat.sub J (Nat.mul e0 j_lo)) (Nat.sub T (Nat.mul e0 t_lo)))) 1) (Nat.sub (step4E * MA480) baStepB)
                set skip := bif Nat.ble b_lo j_lo then sk0 else nmin sk0 (Nat.div (Nat.sub rb0 rj0) (Nat.sub b_lo j_lo))
                by_cases hds : d ≤ skip
                · have hds0 : d ≤ sk0 ∧ (b_lo ≤ j_lo ∨ d ≤ (rb0 - rj0) / (b_lo - j_lo)) := by
                    dsimp only [skip] at hds
                    cases hbj : Nat.ble b_lo j_lo
                    · rw [hbj] at hds; simp only [Bool.cond_false, nmin_eq, ndiv_eq, nsub_eq] at hds
                      exact ⟨le_trans hds (min_le_left _ _), Or.inr (le_trans hds (min_le_right _ _))⟩
                    · rw [hbj] at hds; simp only [Bool.cond_true] at hds
                      exact ⟨hds, Or.inl (Nat.le_of_ble_eq_true hbj)⟩
                  refine hgoal_ba (baS := baStepB) (hba_lin_of_max (hmax_B hds0.2)) ?_
                  have hdiv : sk0 * (step4E * MA480 - baStepB) ≤ rem0 * MA480 - evalBALin wG0 rb0 rj0 rt0 - 1 := by
                    dsimp only [sk0]; simp only [evalBALinFast_eq, nmul_eq, nsub_eq]; exact Nat.div_mul_le_self _ _
                  have hd_le := le_trans (Nat.mul_le_mul_right _ hds0.1) hdiv
                  have hmul_sub : d * (step4E * MA480 - baStepB) + d * baStepB = d * (step4E * MA480) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
                  omega
                · have hrec := ih (f - skip) (e0 + 1 + skip)
                    (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                    (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                    (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - (1 + skip)) (by omega)
                  simpa only [show e0 + 1 + skip + (d - (1 + skip)) = e0 + d by omega] using hrec
              · rw [hdir] at h; simp only [Bool.cond_true] at h
                have hgeD : step4E * MA480 ≤ baStepB := Nat.le_of_ble_eq_true hdir
                cases hbj : Nat.ble b_lo j_lo
                · rw [hbj] at h; simp only [Bool.cond_false] at h
                  set skip := Nat.div (Nat.sub rb0 rj0) (Nat.sub b_lo j_lo)
                  by_cases hds : d ≤ skip
                  · have hdm := Nat.mul_le_mul_left d hgeD
                    exact hgoal_ba (baS := baStepB) (hba_lin_of_max (hmax_B (Or.inr hds))) (by omega)
                  · have hrec := ih (f - skip) (e0 + 1 + skip)
                      (le_trans (Nat.mul_le_mul_right b_lo (by omega)) hBb)
                      (le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj)
                      (le_trans (Nat.mul_le_mul_right t_lo (by omega)) hBt) h (d - (1 + skip)) (by omega)
                    simpa only [show e0 + 1 + skip + (d - (1 + skip)) = e0 + d by omega] using hrec
                · have hdm := Nat.mul_le_mul_left d hgeD
                  exact hgoal_ba (baS := baStepB) (hba_lin_of_max (hmax_B (Or.inl (Nat.le_of_ble_eq_true hbj)))) (by omega)
        · have hrj0 : J - e0 * j_lo = 0 := beq_true_eq h2
          have hsub_d : J - (e0 + d) * j_lo = 0 := by
            have : e0 * j_lo ≤ (e0 + d) * j_lo := Nat.mul_le_mul_right j_lo (by omega)
            omega
          have hns_d : ¬ (s_lo * EX_DEN ≤ 4 * (e0 + d) * (EX_DEN + ex_num)) := by
            have hjpos : 0 < j_lo := by
              by_contra hj0; push Not at hj0; have : j_lo = 0 := by omega
              rw [this, Nat.mul_zero, Nat.sub_zero] at hrj0; omega
            have hd0 : d = 0 := by
              have h1' : (e0 + d) * j_lo ≤ J := le_trans (Nat.mul_le_mul_right j_lo (by omega)) hBj
              have h2' : (e0 + d) * j_lo = e0 * j_lo + d * j_lo := by ring
              have h3' : d * j_lo = 0 := by omega
              rcases Nat.mul_eq_zero.mp h3' with rfl | h0
              · rfl
              · omega
            subst hd0; rw [Nat.add_zero, hstep_eq, hsE_eq]; omega
          exact ⟨hns_d, Or.inl hsub_d⟩
      · rw [h1] at h; simp only [Bool.cond_true] at h; cases h

private theorem canFitE0Loop24k_false_of_jump {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) {B J T s_lo r_max emax : ℕ}
    (hJpos : 0 < J)
    (hBb : emax * b_lo ≤ B) (hBj : emax * j_lo ≤ J) (hBt : emax * t_lo ≤ T)
    (h : canFitE0JumpP b_lo j_lo t_lo W_lo MA_u (480000000000 * MA_u) ex_num wG0 (Alpha14.ofList alpha_N.toList)
      B J T (10000 * s_lo) r_max (4 * (10000 + ex_num))
      (wG0.1 * b_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo)
      (wG0.1 * j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo)
      ((4 * (10000 + ex_num)) * (480000000000 * MA_u))
      (25000 * (4 * (10000 + ex_num))) (emax + 1) (emax + 1) 0 = false) :
    canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u (19200000000000000 * MA_u) ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0 = false :=
  canFitE0Loop24k_step_false (emax + 1) 0
    (canFitE0JumpP_all_false hsz hJpos (emax + 1) (emax + 1) 0 (by simpa using hBb) (by simpa using hBj) (by simpa using hBt) h)

private theorem cond_false_cases_cf {L S : Bool} (h : (bif L then S else false) = false) :
    L = false ∨ S = false := by
  cases L <;> simp_all

private theorem canFitN24k_branch_short {b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {B J T s_lo r_max emax sub1 rem0 : ℕ}
    (h : (match decide (sub1 < rem0) with
      | true =>
        let rem1 := rem0 - sub1
        let b1 := B - emax * b_lo; let j1 := J - emax * j_lo; let t1 := T - emax * t_lo
        let baFail := match decide (40000 * evalBALin wG0 B J T < rem0 * MA1920) with
          | true => decide (40000 * evalBALin wG0 b1 j1 t1 < rem1 * MA1920)
          | false => false
        bif baFail then false else
        bif slopesEndFastP (Alpha14.ofList alpha_N.toList) B J T rem0 b1 j1 t1 rem1 then false else
        match decide (4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u) with
        | true => false
        | false => true
      | false =>
        match decide (4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u) with
        | true => false
        | false => true) = false) :
    (if sub1 < rem0 then
      let rem1 := rem0 - sub1
      let b1 := B - emax * b_lo; let j1 := J - emax * j_lo; let t1 := T - emax * t_lo
      if evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 &&
         evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 then false
      else if slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 then false
      else if 4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u then false
      else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0
    else
      if 4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u then false
      else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0) = false := by
  dsimp only at h ⊢
  cases hsub : decide (sub1 < rem0)
  · rw [hsub] at h; dsimp only at h; rw [ite_eq_right (of_decide_eq_false hsub)]
    cases hks : decide (4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u)
    · rw [hks] at h; dsimp only at h; rw [ite_eq_right (of_decide_eq_false hks)]
      cases h
    · rw [ite_eq_left (of_decide_eq_true hks)]
  · rw [hsub] at h; dsimp only at h; rw [ite_eq_left (of_decide_eq_true hsub)]
    set rem1 := rem0 - sub1
    set b1 := B - emax * b_lo; set j1 := J - emax * j_lo; set t1 := T - emax * t_lo
    cases hba0 : decide (40000 * evalBALin wG0 B J T < rem0 * MA1920)
    · rw [hba0] at h; dsimp only at h
      have hba0' : ¬ (evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920) := by
        have hf := of_decide_eq_false hba0
        rw [show 4 * EX_DEN = 40000 by unfold EX_DEN; norm_num, Nat.mul_comm]; exact hf
      have hba_f : (decide (evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920) &&
          decide (evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920)) = false := by
        simp only [hba0', decide_false, Bool.false_and]
      rw [ite_eq_right (by simp only [hba_f, Bool.false_eq_true, not_false_eq_true])]
      simp only [Bool.cond_false] at h
      cases hse : slopesEndFastP (Alpha14.ofList alpha_N.toList) B J T rem0 b1 j1 t1 rem1
      · rw [hse] at h; simp only [Bool.cond_false] at h
        by_cases hse2 : slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 = true
        · rw [ite_eq_left hse2]
        · rw [ite_eq_right hse2]
          cases hks : decide (4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u)
          · rw [hks] at h; dsimp only at h; rw [ite_eq_right (of_decide_eq_false hks)]
            cases h
          · rw [ite_eq_left (of_decide_eq_true hks)]
      · rw [ite_eq_left (slopesEndFastP_imp hsz hse)]
    · rw [hba0] at h; dsimp only at h
      cases hba1 : decide (40000 * evalBALin wG0 b1 j1 t1 < rem1 * MA1920)
      · rw [hba1] at h
        have hba1' : ¬ (evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920) := by
          have hf := of_decide_eq_false hba1
          rw [show 4 * EX_DEN = 40000 by unfold EX_DEN; norm_num, Nat.mul_comm]; exact hf
        have hba_f : (decide (evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920) &&
            decide (evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920)) = false := by
          simp only [hba1', decide_false, Bool.and_false]
        rw [ite_eq_right (by simp only [hba_f, Bool.false_eq_true, not_false_eq_true])]
        simp only [Bool.cond_false] at h
        cases hse : slopesEndFastP (Alpha14.ofList alpha_N.toList) B J T rem0 b1 j1 t1 rem1
        · rw [hse] at h; simp only [Bool.cond_false] at h
          by_cases hse2 : slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 = true
          · rw [ite_eq_left hse2]
          · rw [ite_eq_right hse2]
            cases hks : decide (4 * tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max) < s_lo * MA_u)
            · rw [hks] at h; dsimp only at h; rw [ite_eq_right (of_decide_eq_false hks)]
              cases h
            · rw [ite_eq_left (of_decide_eq_true hks)]
        · rw [ite_eq_left (slopesEndFastP_imp hsz hse)]
      · have hba0' : evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 := by
          have ht := of_decide_eq_true hba0
          rw [show 4 * EX_DEN = 40000 by unfold EX_DEN; norm_num, Nat.mul_comm]; exact ht
        have hba1' : evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 := by
          have ht := of_decide_eq_true hba1
          rw [show 4 * EX_DEN = 40000 by unfold EX_DEN; norm_num, Nat.mul_comm]; exact ht
        have hba_t : (decide (evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920) &&
            decide (evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920)) = true := by
          simp only [hba0', hba1', decide_true, Bool.and_self]
        rw [ite_eq_left hba_t]

theorem canFitN24k_false_of_fast {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) {B J T s_lo r_max : ℕ}
    (h : canFitFast24kP b_lo j_lo t_lo W_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList) B J T s_lo r_max = false) :
    canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N B J T s_lo r_max = false := by
  unfold canFitFast24kP at h; unfold canFitN24k; dsimp only at h ⊢
  simp only [nadd_eq, nmul_eq, ndiv_eq, nmin_eq] at h
  cases hs0 : Nat.beq s_lo 0
  · rw [hs0] at h; rw [ite_eq_right (by simp [show (s_lo == 0) = false from hs0])]
    cases hJ0 : Nat.beq J 0
    · rw [hJ0] at h; rw [ite_eq_right (by simp [show (J == 0) = false from hJ0])]
      simp only [Bool.cond_false] at h
      have hJpos : 0 < J := Nat.pos_of_ne_zero (beq_false_ne hJ0)
      have hMA_eq : 1920 * MA_u * CAP_UNIT = 19200000000000000 * MA_u := by unfold CAP_UNIT; ring
      set emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
      have hBb : emax * b_lo ≤ B := le_trans (Nat.mul_le_mul_right b_lo (le_trans (min_le_right _ _) (min_le_left _ _))) (Nat.div_mul_le_self B b_lo)
      have hBj : emax * j_lo ≤ J := le_trans (Nat.mul_le_mul_right j_lo (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) (Nat.div_mul_le_self J j_lo)
      have hBt : emax * t_lo ≤ T := le_trans (Nat.mul_le_mul_right t_lo (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))) (Nat.div_mul_le_self T t_lo)
      rcases cond_false_cases_cf h with hL | hS
      · have hloop := canFitE0Loop24k_false_of_jump hsz hJpos hBb hBj hBt hL
        rw [hMA_eq]
        split_ifs <;> first | rfl | exact hloop
      · simp only [nsub_eq, nlt_eq, evalBALinFast_eq, tailCapSumBlkFast_eq] at hS
        have hrem0_eq : s_lo * EX_DEN = 10000 * s_lo := by unfold EX_DEN; ring
        have hsub1_eq : 4 * emax * (10000 + ex_num) = emax * (4 * (10000 + ex_num)) := by ring
        rw [hMA_eq, hrem0_eq, hsub1_eq]
        exact @canFitN24k_branch_short b_lo j_lo t_lo W_lo MA_u (19200000000000000 * MA_u) ex_num wG0 alpha_N hsz B J T s_lo r_max
          emax (emax * (4 * (10000 + ex_num))) (10000 * s_lo) hS
    · rw [ite_eq_left (by simp [show (J == 0) = true from hJ0])]
  · rw [hs0] at h; simp only [Bool.cond_true] at h; cases h

/-- `O(1)` 1-slope `canFit` killer (`k = 0`: `wG0` Bezout slope; `k = 1..14`: slope `k-1`; `k ≥ 15`: full `canFitFast24kP`). -/
def canFitKill1 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (B J T s_lo r_max k : ℕ) : Bool :=
  bif Nat.ble 15 k then !(canFitFast24kP b_lo j_lo t_lo W_lo MA_u ex_num wG0 a B J T s_lo r_max) else
  bif Nat.beq s_lo 0 then false else
  bif Nat.beq J 0 then true else
  let emax := nmin (Nat.div (Nat.add s_lo 3) 4) (nmin (Nat.div B b_lo) (nmin (Nat.div J j_lo) (Nat.div T t_lo)))
  let sub1 := Nat.mul (Nat.mul 4 emax) (Nat.add 10000 ex_num)
  let rem0 := Nat.mul 10000 s_lo
  bif Nat.ble rem0 sub1 then false else
  let rem1 := Nat.sub rem0 sub1
  let b1 := Nat.sub B (Nat.mul emax b_lo); let j1 := Nat.sub J (Nat.mul emax j_lo); let t1 := Nat.sub T (Nat.mul emax t_lo)
  match Nat.beq k 0 with
  | true =>
    let MA1920 := Nat.mul 19200000000000000 MA_u
    let v0 := Nat.mul 40000 (evalBALinFast wG0 B J T)
    bif !(nlt v0 (Nat.mul rem0 MA1920)) then false else
    let v1 := Nat.mul 40000 (evalBALinFast wG0 b1 j1 t1)
    nlt v1 (Nat.mul rem1 MA1920)
  | false =>
    let kk := Nat.sub k 1
    let ak := a.get kk; let sc := slopeCoeffsF kk
    let a4 := Nat.mul 40000 ak
    let v0 := Nat.mul a4 (Nat.add (Nat.add (Nat.mul sc.1 B) (Nat.mul sc.2.1 J)) (Nat.mul sc.2.2 T))
    bif !(nlt v0 (Nat.mul 1000000000 rem0)) then false else
    let v1 := Nat.mul a4 (Nat.add (Nat.add (Nat.mul sc.1 b1) (Nat.mul sc.2.1 j1)) (Nat.mul sc.2.2 t1))
    nlt v1 (Nat.mul 1000000000 rem1)

theorem canFitN24k_false_of_kill1 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) {B J T s_lo r_max k : ℕ}
    (h : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList) B J T s_lo r_max k = true) :
    canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N B J T s_lo r_max = false := by
  unfold canFitKill1 at h
  cases hk15 : Nat.ble 15 k
  · rw [hk15] at h; simp only [Bool.cond_false] at h
    have hk_lt : k < 15 := ble_false_lt hk15
    unfold canFitN24k
    cases hs0 : Nat.beq s_lo 0
    · rw [hs0] at h; rw [ite_eq_right (by simp [show (s_lo == 0) = false from hs0])]
      cases hJ0 : Nat.beq J 0
      · rw [hJ0] at h; rw [ite_eq_right (by simp [show (J == 0) = false from hJ0])]
        simp only [Bool.cond_false, nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nlt_eq, evalBALinFast_eq] at h
        set emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
        set sub1 := 4 * emax * (10000 + ex_num)
        have hrem0_eq : s_lo * EX_DEN = 10000 * s_lo := by unfold EX_DEN; ring
        rw [hrem0_eq]
        set rem0 := 10000 * s_lo
        cases hsub : Nat.ble rem0 sub1
        · rw [hsub] at h; simp only [Bool.cond_false] at h
          have hsub_lt : sub1 < rem0 := ble_false_lt hsub
          rw [ite_eq_left hsub_lt]
          set rem1 := rem0 - sub1
          set b1 := B - emax * b_lo; set j1 := J - emax * j_lo; set t1 := T - emax * t_lo
          cases hk0 : Nat.beq k 0
          · rw [hk0] at h
            have hk_pos : 1 ≤ k := by have := beq_false_ne hk0; omega
            set kk := k - 1
            have hkk : kk < 14 := by omega
            have hget := Alpha14.get_ofList_eq hsz hkk
            have hsc := slopeCoeffsF_eq kk
            have hse0 := slopeCoeffs_eq kk B J T
            have hse1 := slopeCoeffs_eq kk b1 j1 t1
            dsimp only at h
            cases hv0 : decide (40000 * (Alpha14.ofList alpha_N.toList).get kk *
                ((slopeCoeffsF kk).1 * B + (slopeCoeffsF kk).2.1 * J + (slopeCoeffsF kk).2.2 * T) < 1000000000 * rem0)
            · rw [hv0] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
            · rw [hv0] at h; simp only [Bool.not_true, Bool.cond_false, decide_eq_true_eq] at h
              have hsc0 : 1000000000 * rem0 = rem0 * SCALE_A := by unfold SCALE_A; ring
              have hsc1 : 1000000000 * rem1 = rem1 * SCALE_A := by unfold SCALE_A; ring
              have hv0' : 40000 * alpha_N[kk]! * slopeVal kk B J T < rem0 * SCALE_A := by
                rw [← hget, ← hse0, ← hsc, ← hsc0]; exact of_decide_eq_true hv0
              have hv1' : 40000 * alpha_N[kk]! * slopeVal kk b1 j1 t1 < rem1 * SCALE_A := by
                rw [← hget, ← hse1, ← hsc, ← hsc1]; exact h
              have hrej := slopesEndpointReject_of_one (B := B) (J := J) (T := T) (r0 := rem0) (b1 := b1) (j1 := j1) (t1 := t1) (r1 := rem1) hkk (by
                have h4 : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
                rw [h4]; linarith [hv0']) (by
                have h4 : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
                rw [h4]; linarith [hv1'])
              dsimp only
              by_cases hba : (decide (evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * (1920 * MA_u * CAP_UNIT)) &&
                  decide (evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * (1920 * MA_u * CAP_UNIT))) = true
              · rw [ite_eq_left hba]
              · rw [ite_eq_right hba, ite_eq_left hrej]
          · rw [hk0] at h; dsimp only at h
            have hMA : 19200000000000000 * MA_u = 1920 * MA_u * CAP_UNIT := by unfold CAP_UNIT; ring
            cases hv0 : decide (40000 * evalBALin wG0 B J T < rem0 * (19200000000000000 * MA_u))
            · rw [hv0] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
            · rw [hv0] at h; simp only [Bool.not_true, Bool.cond_false, decide_eq_true_eq] at h
              have h4 : 4 * EX_DEN = 40000 := by unfold EX_DEN; norm_num
              have h0 : evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * (1920 * MA_u * CAP_UNIT) := by
                have ht := of_decide_eq_true hv0; rw [h4, ← hMA]; linarith
              have h1 : evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * (1920 * MA_u * CAP_UNIT) := by
                rw [h4, ← hMA]; linarith
              rw [ite_eq_left (by simp [h0, h1])]
        · rw [hsub] at h; simp only [Bool.cond_true] at h; cases h
      · rw [ite_eq_left (by simp [show (J == 0) = true from hJ0])]
    · rw [hs0] at h; simp only [Bool.cond_true] at h; cases h
  · rw [hk15] at h; simp only [Bool.cond_true, Bool.not_eq_true'] at h
    exact canFitN24k_false_of_fast hsz h

/-! ## Section 3: Precomputed `FarkasTab`, Fast Farkas & Direct Leaf Checkers -/

@[inline] def fTerm (num den li ai Di : ℕ) : ℕ :=
  bif Nat.beq Di 0 then 0 else Nat.mul (Nat.sub (Nat.mul num li) (Nat.mul den ai)) Di

private theorem fTerm_eq (num den li ai Di : ℕ) :
    fTerm num den li ai Di = (num * li - den * ai) * Di := by
  unfold fTerm; cases h : Nat.beq Di 0
  · rfl
  · have : Di = 0 := beq_true_eq h
    simp [this]

@[inline] def farkas4Fast (ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ) (strict : Bool) : Bool :=
  bif Nat.beq Ln 0 then (bif strict then false else Nat.beq need 0) else
  match fk with
  | 0 =>
    bif Nat.beq lb 0 then false else bif Nat.beq ab 0 then false else
    let lhs := Nat.add (Nat.mul lb need) (Nat.add (fTerm ab lb lj aj Dj) (Nat.add (fTerm ab lb lt at_ Dt) (fTerm ab lb ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul ab Ln) else Nat.ble lhs (Nat.mul ab Ln)
  | 1 =>
    bif Nat.beq lj 0 then false else bif Nat.beq aj 0 then false else
    let lhs := Nat.add (Nat.mul lj need) (Nat.add (fTerm aj lj lb ab Db) (Nat.add (fTerm aj lj lt at_ Dt) (fTerm aj lj ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul aj Ln) else Nat.ble lhs (Nat.mul aj Ln)
  | 2 =>
    bif Nat.beq lt 0 then false else bif Nat.beq at_ 0 then false else
    let lhs := Nat.add (Nat.mul lt need) (Nat.add (fTerm at_ lt lb ab Db) (Nat.add (fTerm at_ lt lj aj Dj) (fTerm at_ lt ls as_ Ds)))
    bif strict then nlt lhs (Nat.mul at_ Ln) else Nat.ble lhs (Nat.mul at_ Ln)
  | 3 =>
    bif Nat.beq ls 0 then false else bif Nat.beq as_ 0 then false else
    let lhs := Nat.add (Nat.mul ls need) (Nat.add (fTerm as_ ls lb ab Db) (Nat.add (fTerm as_ ls lj aj Dj) (fTerm as_ ls lt at_ Dt)))
    bif strict then nlt lhs (Nat.mul as_ Ln) else Nat.ble lhs (Nat.mul as_ Ln)
  | _ => false

private theorem farkas4Fast_eq (ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ) (strict : Bool) :
    farkas4Fast ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk strict =
    farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk strict := by
  unfold farkas4Fast farkas4VerifyOne
  have hcmp (x y : ℕ) : (bif strict then nlt x y else Nat.ble x y) = (if strict then decide (x < y) else decide (x ≤ y)) := by
    cases strict
    · apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
    · simp [nlt_eq]
  cases hLn : Nat.beq Ln 0
  · have hLn0 : (Ln == 0) = false := hLn
    simp only [Bool.cond_false, hLn0, Bool.false_eq_true, ↓reduceIte]
    rcases fk with _ | _ | _ | _ | fk'
    · simp only [nadd_eq, nmul_eq, fTerm_eq, hcmp]
      cases h1 : Nat.beq lb 0 <;> cases h2 : Nat.beq ab 0
      · have h1p : 0 < lb := Nat.pos_of_ne_zero (beq_false_ne h1)
        have h2p : 0 < ab := Nat.pos_of_ne_zero (beq_false_ne h2)
        simp only [Bool.cond_false, show (0 : ℕ) < 4 by decide, h1p, h2p, decide_true, Bool.and_self, ↓reduceIte]
        have hself : ab * lb - lb * ab = 0 := by rw [Nat.mul_comm lb ab, Nat.sub_self]
        cases strict <;> simp only [↓reduceIte, Bool.false_eq_true, hself, Nat.zero_mul, Nat.zero_add, Nat.add_assoc]
      · simp [beq_true_eq h2]
      · simp [beq_true_eq h1]
      · simp [beq_true_eq h1]
    · simp only [nadd_eq, nmul_eq, fTerm_eq, hcmp]
      cases h1 : Nat.beq lj 0 <;> cases h2 : Nat.beq aj 0
      · have h1p : 0 < lj := Nat.pos_of_ne_zero (beq_false_ne h1)
        have h2p : 0 < aj := Nat.pos_of_ne_zero (beq_false_ne h2)
        simp only [Bool.cond_false, show (1 : ℕ) < 4 by decide, h1p, h2p, decide_true, Bool.and_self, ↓reduceIte]
        have hself : aj * lj - lj * aj = 0 := by rw [Nat.mul_comm lj aj, Nat.sub_self]
        cases strict <;> simp only [↓reduceIte, Bool.false_eq_true, hself, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      · simp [beq_true_eq h2]
      · simp [beq_true_eq h1]
      · simp [beq_true_eq h1]
    · simp only [nadd_eq, nmul_eq, fTerm_eq, hcmp]
      cases h1 : Nat.beq lt 0 <;> cases h2 : Nat.beq at_ 0
      · have h1p : 0 < lt := Nat.pos_of_ne_zero (beq_false_ne h1)
        have h2p : 0 < at_ := Nat.pos_of_ne_zero (beq_false_ne h2)
        simp only [Bool.cond_false, show (2 : ℕ) < 4 by decide, h1p, h2p, decide_true, Bool.and_self, ↓reduceIte]
        have hself : at_ * lt - lt * at_ = 0 := by rw [Nat.mul_comm lt at_, Nat.sub_self]
        cases strict <;> simp only [↓reduceIte, Bool.false_eq_true, hself, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      · simp [beq_true_eq h2]
      · simp [beq_true_eq h1]
      · simp [beq_true_eq h1]
    · simp only [nadd_eq, nmul_eq, fTerm_eq, hcmp]
      cases h1 : Nat.beq ls 0 <;> cases h2 : Nat.beq as_ 0
      · have h1p : 0 < ls := Nat.pos_of_ne_zero (beq_false_ne h1)
        have h2p : 0 < as_ := Nat.pos_of_ne_zero (beq_false_ne h2)
        simp only [Bool.cond_false, show (3 : ℕ) < 4 by decide, h1p, h2p, decide_true, Bool.and_self, ↓reduceIte]
        have hself : as_ * ls - ls * as_ = 0 := by rw [Nat.mul_comm ls as_, Nat.sub_self]
        cases strict <;> simp only [↓reduceIte, Bool.false_eq_true, hself, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      · simp [beq_true_eq h2]
      · simp [beq_true_eq h1]
      · simp [beq_true_eq h1]
    · simp only [show ¬ (fk' + 4 < 4) by omega, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hLn0 : (Ln == 0) = true := hLn
    cases strict
    · simp only [Bool.cond_true, Bool.cond_false, hLn0, ↓reduceIte, Bool.false_eq_true]; rfl
    · simp only [Bool.cond_true, hLn0, ↓reduceIte]

private theorem farkas4VerifyOne_mono_need {ab aj at_ as_ lb lj lt ls Ln need1 need2 Db Dj Dt Ds fk : ℕ}
    {strict : Bool} (hle : need1 ≤ need2)
    (h : farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need2 Db Dj Dt Ds fk strict = true) :
    farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need1 Db Dj Dt Ds fk strict = true := by
  unfold farkas4VerifyOne at h ⊢
  by_cases hLn : (Ln == 0) = true
  · rw [ite_eq_left hLn] at h ⊢
    cases strict
    · simp at h ⊢; omega
    · simp at h
  · rw [ite_eq_right hLn] at h ⊢
    rcases fk with _ | _ | _ | _ | fk'
    · dsimp only at h ⊢; split_ifs at h ⊢ <;>
        simp only [decide_eq_true_eq] at h ⊢
      · have := Nat.mul_le_mul_left lb hle; omega
      · have := Nat.mul_le_mul_left lb hle; omega
    · dsimp only at h ⊢; split_ifs at h ⊢ <;>
        simp only [decide_eq_true_eq] at h ⊢
      · have := Nat.mul_le_mul_left lj hle; omega
      · have := Nat.mul_le_mul_left lj hle; omega
    · dsimp only at h ⊢; split_ifs at h ⊢ <;>
        simp only [decide_eq_true_eq] at h ⊢
      · have := Nat.mul_le_mul_left lt hle; omega
      · have := Nat.mul_le_mul_left lt hle; omega
    · dsimp only at h ⊢; split_ifs at h ⊢ <;>
        simp only [decide_eq_true_eq] at h ⊢
      · have := Nat.mul_le_mul_left ls hle; omega
      · have := Nat.mul_le_mul_left ls hle; omega
    · dsimp only at h; cases h

private theorem verifyFarkasWit24k_mono_need {b_lo j_lo t_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need1 need2 lb_id fk : ℕ}
    {strict : Bool} (hle : need1 ≤ need2)
    (h : verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need2 lb_id fk strict = true) :
    verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need1 lb_id fk strict = true := by
  unfold verifyFarkasWit24k at h ⊢; dsimp only at h ⊢
  by_cases h0 : (lb_id == 0) = true
  · rw [ite_eq_left h0] at h ⊢
    cases hf1 : farkas4VerifyOne ab aj at_ as_ _ _ _ _ _ need2 _ _ _ _ fk strict
    · rw [hf1] at h; simp at h
    · rw [hf1] at h; rw [farkas4VerifyOne_mono_need hle hf1]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split_ifs at h ⊢
      all_goals first | exact h | exact farkas4VerifyOne_mono_need hle h
  · rw [ite_eq_right h0] at h ⊢
    split_ifs at h ⊢
    all_goals exact farkas4VerifyOne_mono_need hle h

structure FEntry where
  Cs : ℕ
  lb : ℕ
  lj : ℕ
  lt : ℕ

structure FarkasTab where
  e0 : FEntry
  e0b : FEntry
  e1 : FEntry
  e2 : FEntry
  e3 : FEntry
  e4 : FEntry
  e5 : FEntry
  e6 : FEntry
  e7 : FEntry
  e8 : FEntry
  e9 : FEntry
  e10 : FEntry
  e11 : FEntry
  e12 : FEntry
  e13 : FEntry
  e14 : FEntry
  ef1 : FEntry
  ef2 : FEntry
  ef3 : FEntry
  ef4 : FEntry
  ef5 : FEntry
  ef6 : FEntry

def mkFEntry (b_lo j_lo t_lo ex_num ak cb cj ct : ℕ) : FEntry :=
  let E4a := Nat.mul (Nat.mul 4 (Nat.add 10000 ex_num)) ak
  let sk_g := Nat.add (Nat.add (Nat.mul cb b_lo) (Nat.mul cj j_lo)) (Nat.mul ct t_lo)
  let Cs := nmin (Nat.mul 1000000000 (Nat.add 10000 ex_num)) (Nat.mul (Nat.mul 10000 ak) sk_g)
  ⟨Cs, Nat.mul E4a cb, Nat.mul E4a cj, Nat.mul E4a ct⟩

def mkFFold (b_lo j_lo t_lo ex_num ak cb cj ct : ℕ) : FEntry :=
  let E4a := Nat.mul (Nat.mul 4 (Nat.add 10000 ex_num)) ak
  let sk_g := Nat.add (Nat.add (Nat.mul cb b_lo) (Nat.mul cj j_lo)) (Nat.mul ct t_lo)
  let Cs := nmin (Nat.mul 1000000000 (Nat.add 10000 ex_num)) (Nat.mul (Nat.mul 10000 ak) sk_g)
  let nu := Nat.div ct 3; let sj' := Nat.add cj nu; let st' := Nat.sub ct (Nat.mul 3 nu)
  ⟨Cs, Nat.mul E4a cb, Nat.mul E4a sj', Nat.mul E4a st'⟩

def mkFarkasTab (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) : FarkasTab :=
  let E4 := Nat.mul 4 (Nat.add 10000 ex_num)
  let MA1920 := Nat.mul 19200000000000000 MA_u
  let wg0_g := Nat.add (Nat.add (Nat.mul wG0.1 (nmin b_lo j_lo)) (Nat.mul wG0.2.1 j_lo)) (Nat.mul wG0.2.2 t_lo)
  let Cs0 := nmin (Nat.mul (Nat.add 10000 ex_num) MA1920) (Nat.mul 10000 wg0_g)
  let e0 : FEntry := ⟨Cs0, Nat.mul E4 wG0.1, Nat.mul E4 wG0.2.1, Nat.mul E4 wG0.2.2⟩
  let e0b : FEntry := ⟨Cs0, 0, Nat.mul E4 (Nat.add wG0.1 wG0.2.1), Nat.mul E4 wG0.2.2⟩
  ⟨e0, e0b,
   mkFEntry b_lo j_lo t_lo ex_num a.a0 1 5 9,
   mkFEntry b_lo j_lo t_lo ex_num a.a1 1 10 18,
   mkFEntry b_lo j_lo t_lo ex_num a.a2 1 20 35,
   mkFEntry b_lo j_lo t_lo ex_num a.a3 2 5 10,
   mkFEntry b_lo j_lo t_lo ex_num a.a4 1 3 18,
   mkFEntry b_lo j_lo t_lo ex_num a.a5 1 8 5,
   mkFEntry b_lo j_lo t_lo ex_num a.a6 1 5 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a7 1 10 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a8 1 16 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a9 1 25 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a10 1 40 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a11 1 70 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a12 1 2 0,
   mkFEntry b_lo j_lo t_lo ex_num a.a13 1 0 0,
   mkFFold b_lo j_lo t_lo ex_num a.a0 1 5 9,
   mkFFold b_lo j_lo t_lo ex_num a.a1 1 10 18,
   mkFFold b_lo j_lo t_lo ex_num a.a2 1 20 35,
   mkFFold b_lo j_lo t_lo ex_num a.a3 2 5 10,
   mkFFold b_lo j_lo t_lo ex_num a.a4 1 3 18,
   mkFFold b_lo j_lo t_lo ex_num a.a5 1 8 5⟩

def FarkasTab.get (ft : FarkasTab) (i : ℕ) : FEntry :=
  bif Nat.ble i 10 then
    bif Nat.ble i 5 then
      bif Nat.ble i 2 then (bif Nat.beq i 0 then ft.e0 else bif Nat.beq i 1 then ft.e1 else ft.e2)
      else (bif Nat.beq i 3 then ft.e3 else bif Nat.beq i 4 then ft.e4 else ft.e5)
    else
      bif Nat.ble i 7 then (bif Nat.beq i 6 then ft.e6 else ft.e7)
      else (bif Nat.beq i 8 then ft.e8 else bif Nat.beq i 9 then ft.e9 else ft.e10)
  else
    bif Nat.ble i 15 then
      bif Nat.ble i 12 then (bif Nat.beq i 11 then ft.e11 else ft.e12)
      else (bif Nat.beq i 13 then ft.e13 else bif Nat.beq i 14 then ft.e14 else ft.ef1)
    else
      bif Nat.ble i 18 then (bif Nat.beq i 16 then ft.ef2 else bif Nat.beq i 17 then ft.ef3 else ft.ef4)
      else (bif Nat.beq i 19 then ft.ef5 else ft.ef6)

def farkas3NonStrict (ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ) : Bool :=
  match fk with
  | 0 =>
    bif Nat.beq lb 0 then false else bif Nat.beq ab 0 then false else
    let lhs := Nat.add (Nat.mul lb need) (Nat.add (fTerm ab lb lj aj Dj) (fTerm ab lb lt at_ Dt))
    Nat.ble lhs (Nat.mul ab Ln)
  | 1 =>
    bif Nat.beq lj 0 then false else bif Nat.beq aj 0 then false else
    let lhs := Nat.add (Nat.mul lj need) (Nat.add (fTerm aj lj lb ab Db) (fTerm aj lj lt at_ Dt))
    Nat.ble lhs (Nat.mul aj Ln)
  | 2 =>
    bif Nat.beq lt 0 then false else bif Nat.beq at_ 0 then false else
    let lhs := Nat.add (Nat.mul lt need) (Nat.add (fTerm at_ lt lb ab Db) (fTerm at_ lt lj aj Dj))
    Nat.ble lhs (Nat.mul at_ Ln)
  | _ => false

private theorem farkas3NonStrict_imp_farkas4 {ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ}
    (h : farkas3NonStrict ab aj at_ lb lj lt Ln need Db Dj Dt fk = true) :
    farkas4VerifyOne ab aj at_ 0 lb lj lt 0 Ln need Db Dj Dt 0 fk false = true := by
  rw [← farkas4Fast_eq]
  unfold farkas3NonStrict at h; unfold farkas4Fast
  cases hLn : Nat.beq Ln 0
  · simp only [Bool.cond_false]
    rcases fk with _ | _ | _ | _
    · dsimp only at h ⊢
      cases h1 : Nat.beq lb 0 <;> cases h2 : Nat.beq ab 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, fTerm_eq] at h ⊢
        simpa [Nat.ble_eq] using h
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · dsimp only at h ⊢
      cases h1 : Nat.beq lj 0 <;> cases h2 : Nat.beq aj 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, fTerm_eq] at h ⊢
        simpa [Nat.ble_eq] using h
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · dsimp only at h ⊢
      cases h1 : Nat.beq lt 0 <;> cases h2 : Nat.beq at_ 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, fTerm_eq] at h ⊢
        simpa [Nat.ble_eq] using h
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · simp at h
  · have hLn0 : Ln = 0 := beq_true_eq hLn
    subst hLn0
    simp only [Bool.cond_true, Bool.cond_false]
    rcases fk with _ | _ | _ | _
    · cases h1 : Nat.beq lb 0 <;> cases h2 : Nat.beq ab 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, Nat.ble_eq, nadd_eq, nmul_eq] at h
        have hlb : 0 < lb := Nat.pos_of_ne_zero (beq_false_ne h1)
        have : need = 0 := by
          have : lb * need = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
        simp [this]
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · cases h1 : Nat.beq lj 0 <;> cases h2 : Nat.beq aj 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, Nat.ble_eq, nadd_eq, nmul_eq] at h
        have hlj : 0 < lj := Nat.pos_of_ne_zero (beq_false_ne h1)
        have : need = 0 := by
          have : lj * need = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
        simp [this]
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · cases h1 : Nat.beq lt 0 <;> cases h2 : Nat.beq at_ 0
      · rw [h1, h2] at h; simp only [Bool.cond_false, Nat.ble_eq, nadd_eq, nmul_eq] at h
        have hlt : 0 < lt := Nat.pos_of_ne_zero (beq_false_ne h1)
        have : need = 0 := by
          have : lt * need = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
        simp [this]
      · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp at h
    · simp at h

private theorem farkas3NonStrict_fk_lt {ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ}
    (h : farkas3NonStrict ab aj at_ lb lj lt Ln need Db Dj Dt fk = true) : fk < 4 := by
  unfold farkas3NonStrict at h
  rcases fk with _ | _ | _ | _ <;> first | omega | simp at h

private theorem farkas4VerifyOne_fk_lt {ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ} {strict : Bool}
    (h : farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk strict = true) :
    Ln = 0 ∨ fk < 4 := by
  unfold farkas4VerifyOne at h
  by_cases hLn : (Ln == 0) = true
  · left; exact beq_iff_eq.mp hLn
  · right; rw [ite_eq_right hLn] at h
    rcases fk with _ | _ | _ | _ | fk'
    · omega
    · omega
    · omega
    · omega
    · dsimp only at h; cases h

def verifyFarkas3D (ft : FarkasTab) (s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ need lb_id fk : ℕ) : Bool :=
  let Db := Nat.sub hb_hi hb_lo; let Dj := Nat.sub hj_hi hj_lo; let Dt := Nat.sub ht_hi ht_lo
  match Nat.beq lb_id 0 with
  | true =>
    let e := ft.e0
    let LA := Nat.sub (Nat.mul s_lo e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    bif !(farkas3NonStrict ab aj at_ e.lb e.lj e.lt LA need Db Dj Dt fk) then false else
    bif !(nlt hb_lo hj_hi) then true else
    let eb := ft.e0b
    let LB := Nat.sub (Nat.mul s_lo eb.Cs) (Nat.add (Nat.mul eb.lj hj_lo) (Nat.mul eb.lt ht_lo))
    farkas3NonStrict ab aj at_ 0 eb.lj eb.lt LB need Db Dj Dt fk
  | false =>
    bif Nat.ble 21 lb_id then false else
    let e := ft.get lb_id
    let LK := Nat.sub (Nat.mul s_lo e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    farkas3NonStrict ab aj at_ e.lb e.lj e.lt LK need Db Dj Dt fk

def verifyFarkasPre (ft : FarkasTab)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ) (strict : Bool) : Bool :=
  let Db := Nat.sub hb_hi hb_lo; let Dj := Nat.sub hj_hi hj_lo; let Dt := Nat.sub ht_hi ht_lo
  let asPos := Nat.ble 1 as_
  let Ds := bif asPos then Nat.sub s_hi s_lo else 0
  let s_ref := bif asPos then s_hi else s_lo
  match Nat.beq lb_id 0 with
  | true =>
    let e := ft.e0
    let ls := bif asPos then e.Cs else 0
    let LA := Nat.sub (Nat.mul s_ref e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    bif !(farkas4Fast ab aj at_ as_ e.lb e.lj e.lt ls LA need Db Dj Dt Ds fk strict) then false else
    bif !(nlt hb_lo hj_hi) then true else
    let eb := ft.e0b
    let LB := Nat.sub (Nat.mul s_ref eb.Cs) (Nat.add (Nat.mul eb.lj hj_lo) (Nat.mul eb.lt ht_lo))
    farkas4Fast ab aj at_ as_ 0 eb.lj eb.lt ls LB need Db Dj Dt Ds fk strict
  | false =>
    bif Nat.ble 21 lb_id then false else
    let e := ft.get lb_id
    let ls := bif asPos then e.Cs else 0
    let LK := Nat.sub (Nat.mul s_ref e.Cs) (Nat.add (Nat.add (Nat.mul e.lb hb_lo) (Nat.mul e.lj hj_lo)) (Nat.mul e.lt ht_lo))
    farkas4Fast ab aj at_ as_ e.lb e.lj e.lt ls LK need Db Dj Dt Ds fk strict

private theorem verifyFarkasPre_entry_eq {b_lo j_lo t_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) {lb_id : ℕ} (hlb1 : 1 ≤ lb_id) (hlb20 : lb_id ≤ 20) :
    let ft := mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList)
    let e := ft.get lb_id
    let fold := 15 ≤ lb_id
    let k := if fold then lb_id - 15 else lb_id - 1
    let ak := alpha_N[k]!
    let sc := slopeCoeffs k
    let E4a := 4 * (EX_DEN + ex_num) * ak
    let Cs := min ((EX_DEN + ex_num) * SCALE_A) (EX_DEN * ak * slopeVal k b_lo j_lo t_lo)
    k < 14 ∧ (fold → sc.2.2 ≠ 0) ∧
    e.Cs = Cs ∧
    (if fold then
      let nu := sc.2.2 / 3
      e.lb = E4a * sc.1 ∧ e.lj = E4a * (sc.2.1 + nu) ∧ e.lt = E4a * (sc.2.2 - 3 * nu)
     else
      e.lb = E4a * sc.1 ∧ e.lj = E4a * sc.2.1 ∧ e.lt = E4a * sc.2.2) := by
  have hg (k : ℕ) (hk : k < 14) : (Alpha14.ofList alpha_N.toList).get k = alpha_N[k]! :=
    Alpha14.get_ofList_eq hsz hk
  have hlt21 : lb_id < 21 := by omega
  rcases lb_id with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals try omega
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 0 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 1 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 2 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 3 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 4 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 5 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 6 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 7 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 8 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 9 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 10 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 11 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 12 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun h => by omega, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFEntry, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 13 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 0 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 1 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 2 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 3 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 4 (by decide), Alpha14.get, mul_comm]
  · refine ⟨by decide, fun _ => by decide, ?_, ?_⟩ <;> simp [FarkasTab.get, mkFarkasTab, mkFFold, ndiv_eq, nmin_eq, EX_DEN, SCALE_A, slopeVal, slopeCoeffs, ← hg 5 (by decide), Alpha14.get, mul_comm]

theorem verifyFarkasPre_sound_wit {b_lo j_lo t_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ} {strict : Bool}
    (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    (h : verifyFarkasPre (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk strict = true) :
    lb_id < 21 ∧
    verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk strict = true := by
  unfold verifyFarkasPre at h; unfold verifyFarkasWit24k; dsimp only at h ⊢
  simp only [nadd_eq, nsub_eq, nmul_eq, farkas4Fast_eq, nlt_eq] at h
  have hasPos : Nat.ble 1 as_ = decide (0 < as_) := by
    cases hb : Nat.ble 1 as_
    · have : as_ = 0 := by have := ble_false_lt hb; omega
      simp [this]
    · have : 0 < as_ := Nat.le_of_ble_eq_true hb; simp [this]
  have hDs : (bif Nat.ble 1 as_ then s_hi - s_lo else 0) = (if 0 < as_ then s_hi - s_lo else 0) := by
    by_cases ha : 0 < as_ <;> simp [hasPos, ha]
  have hsref : (bif Nat.ble 1 as_ then s_hi else s_lo) = (if 0 < as_ then s_hi else s_lo) := by
    by_cases ha : 0 < as_ <;> simp [hasPos, ha]
  have hls (C : ℕ) : (bif Nat.ble 1 as_ then C else 0) = (if 0 < as_ then 1 else 0) * C := by
    by_cases ha : 0 < as_ <;> simp [hasPos, ha]
  cases h0 : Nat.beq lb_id 0
  · rw [h0] at h
    have hlb_ne : lb_id ≠ 0 := beq_false_ne h0
    cases h21 : Nat.ble 21 lb_id
    · rw [h21] at h; simp only [Bool.cond_false] at h
      have hlb_lt : lb_id < 21 := ble_false_lt h21
      refine ⟨hlb_lt, ?_⟩
      rw [ite_eq_right (by simpa using hlb_ne)]
      have he := verifyFarkasPre_entry_eq (b_lo := b_lo) (j_lo := j_lo) (t_lo := t_lo) (MA_u := MA_u)
        (ex_num := ex_num) (wG0 := wG0) hsz (by omega : 1 ≤ lb_id) (by omega : lb_id ≤ 20)
      dsimp only at he
      obtain ⟨hk14, hfold_nz, hCs, hcoeff⟩ := he
      set k := if 15 ≤ lb_id then lb_id - 15 else lb_id - 1
      have hak0 : (alpha_N[k]! == 0) = false := beq_false_of_ne (by have := hak_pos k hk14; omega)
      rw [ite_eq_right (by omega : ¬ (14 ≤ k)), ite_eq_right (by simp [hak0])]
      rw [hDs, hsref, hls] at h
      by_cases hf : 15 ≤ lb_id
      · rw [ite_eq_left hf] at hcoeff ⊢
        have hnz : ((slopeCoeffs k).2.2 == 0) = false := beq_false_of_ne (hfold_nz hf)
        rw [ite_eq_right (by simp [hnz])]
        obtain ⟨hlb, hlj, hlt⟩ := hcoeff
        have hbase : ((4 * (EX_DEN + ex_num) * alpha_N[k]!) * (slopeCoeffs k).1 * hb_lo +
            (4 * (EX_DEN + ex_num) * alpha_N[k]!) * ((slopeCoeffs k).2.1 + (slopeCoeffs k).2.2 / 3) * hj_lo +
            (4 * (EX_DEN + ex_num) * alpha_N[k]!) * ((slopeCoeffs k).2.2 - 3 * ((slopeCoeffs k).2.2 / 3)) * ht_lo) =
          (4 * (EX_DEN + ex_num) * alpha_N[k]!) *
            ((slopeCoeffs k).1 * hb_lo + ((slopeCoeffs k).2.1 + (slopeCoeffs k).2.2 / 3) * hj_lo +
             ((slopeCoeffs k).2.2 - 3 * ((slopeCoeffs k).2.2 / 3)) * ht_lo) := by ring
        rw [hCs, hlb, hlj, hlt, hbase] at h; exact h
      · rw [ite_eq_right hf] at hcoeff ⊢
        obtain ⟨hlb, hlj, hlt⟩ := hcoeff
        have hbase : ((4 * (EX_DEN + ex_num) * alpha_N[k]!) * (slopeCoeffs k).1 * hb_lo +
            (4 * (EX_DEN + ex_num) * alpha_N[k]!) * (slopeCoeffs k).2.1 * hj_lo +
            (4 * (EX_DEN + ex_num) * alpha_N[k]!) * (slopeCoeffs k).2.2 * ht_lo) =
          (4 * (EX_DEN + ex_num) * alpha_N[k]!) *
            ((slopeCoeffs k).1 * hb_lo + (slopeCoeffs k).2.1 * hj_lo + (slopeCoeffs k).2.2 * ht_lo) := by ring
        rw [hCs, hlb, hlj, hlt, hbase] at h; exact h
    · rw [h21] at h; simp at h
  · rw [h0] at h
    have hlb0 : lb_id = 0 := beq_true_eq h0
    subst hlb0; refine ⟨by decide, ?_⟩
    rw [ite_eq_left (by decide : (0 == 0) = true)]
    rw [hDs, hsref, hls] at h
    dsimp only [mkFarkasTab] at h
    simp only [nadd_eq, nmul_eq, nmin_eq] at h
    have hMA_eq : 1920 * MA_u * CAP_UNIT = 19200000000000000 * MA_u := by unfold CAP_UNIT; ring
    rw [hMA_eq]
    have hbaseA : (4 * (10000 + ex_num) * wG0.1 * hb_lo + 4 * (10000 + ex_num) * wG0.2.1 * hj_lo +
        4 * (10000 + ex_num) * wG0.2.2 * ht_lo) =
      4 * (EX_DEN + ex_num) * (wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo) := by unfold EX_DEN; ring
    have hbaseB : (4 * (10000 + ex_num) * (wG0.1 + wG0.2.1) * hj_lo + 4 * (10000 + ex_num) * wG0.2.2 * ht_lo) =
      4 * (EX_DEN + ex_num) * ((wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo) := by unfold EX_DEN; ring
    rw [hbaseA] at h
    cases hfA : farkas4VerifyOne ab aj at_ as_ (4 * (EX_DEN + ex_num) * wG0.1) (4 * (EX_DEN + ex_num) * wG0.2.1)
        (4 * (EX_DEN + ex_num) * wG0.2.2) ((if 0 < as_ then 1 else 0) * min ((EX_DEN + ex_num) * (19200000000000000 * MA_u))
          (EX_DEN * (wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo)))
        ((if 0 < as_ then s_hi else s_lo) * min ((EX_DEN + ex_num) * (19200000000000000 * MA_u))
          (EX_DEN * (wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo)) -
         4 * (EX_DEN + ex_num) * (wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo))
        need (hb_hi - hb_lo) (hj_hi - hj_lo) (ht_hi - ht_lo) (if 0 < as_ then s_hi - s_lo else 0) fk strict
    · rw [show EX_DEN = 10000 from rfl] at hfA; rw [hfA] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
    · rw [show EX_DEN = 10000 from rfl] at hfA; rw [hfA] at h
      simp only [Bool.not_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hbj : hb_lo < hj_hi
      · rw [ite_eq_left hbj]; simp only [hbj, decide_true, Bool.not_true, Bool.cond_false] at h
        rw [hbaseB] at h; exact h
      · rw [ite_eq_right hbj]

theorem verifyFarkas3D_sound_wit {b_lo j_lo t_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ need lb_id fk : ℕ}
    (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    (h : verifyFarkas3D (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ need lb_id fk = true) :
    lb_id < 21 ∧ fk < 4 ∧
    verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ 0 need lb_id fk false = true := by
  have hpre : verifyFarkasPre (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ 0 need lb_id fk false = true ∧ fk < 4 := by
    unfold verifyFarkas3D at h; unfold verifyFarkasPre; dsimp only at h ⊢
    simp only [show Nat.ble 1 0 = false by decide, Bool.cond_false, farkas4Fast_eq, nlt_eq] at h ⊢
    cases h0 : Nat.beq lb_id 0
    · rw [h0] at h; cases h21 : Nat.ble 21 lb_id
      · rw [h21] at h; simp only [Bool.cond_false] at h ⊢
        exact ⟨farkas3NonStrict_imp_farkas4 h, farkas3NonStrict_fk_lt h⟩
      · rw [h21] at h; simp at h
    · rw [h0] at h
      cases hfA : farkas3NonStrict ab aj at_ _ _ _ _ need _ _ _ fk
      · rw [hfA] at h; simp at h
      · rw [hfA] at h; simp only [Bool.not_true, Bool.cond_false] at h
        have hfA4 := farkas3NonStrict_imp_farkas4 hfA
        rw [hfA4]; simp only [Bool.not_true, Bool.cond_false]
        refine ⟨?_, farkas3NonStrict_fk_lt hfA⟩
        cases hbj : decide (hb_lo < hj_hi)
        · simp
        · rw [hbj] at h; simp only [Bool.not_true, Bool.cond_false] at h ⊢
          exact farkas3NonStrict_imp_farkas4 h
  obtain ⟨hlb, hwit⟩ := verifyFarkasPre_sound_wit hsz hak_pos hpre.1
  exact ⟨hlb, hpre.2, hwit⟩

def computeWf1Fast (W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m : ℕ) : ℕ :=
  let Wh_hi := Nat.add (Nat.add hb_hi (Nat.mul 5 hj_hi)) (Nat.mul 9 ht_hi)
  match Nat.beq m 255 with
  | true => Nat.sub W_r_need Wh_hi
  | false => bif !(nlt m r) then 0 else
    let mp1 := Nat.add m 1
    let wt1 := Nat.div (Nat.add (Nat.add (Nat.mul s_hi MA_u) (Nat.mul 4 m)) 3) (Nat.mul 4 mp1)
    let wt2 := bif nlt (Nat.mul 2 hj_hi) mp1 then 0 else capW8000F (Nat.div (Nat.mul 2 Wh_hi) mp1)
    let wt := nmin wt1 wt2
    bif !(nlt wt MA_u) then 0 else
      let cw := capInv8000 (Nat.sub MA_u wt); let rtm := Nat.sub r m
      bif Nat.beq rtm 1 then cw else Nat.div (Nat.add (Nat.mul rtm cw) 1) 2

private theorem computeWf1Fast_eq (W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m : ℕ) :
    computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m =
    computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m := by
  unfold computeWf1Fast computeWf1ForM
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nlt_eq, capW8000F_eq]
  cases hm : Nat.beq m 255
  · rw [ite_eq_right (by simp [show (m == 255) = false from hm])]
    cases hmr : decide (m < r)
    · simp [show ¬ (m < r) from of_decide_eq_false hmr]
    · simp only [Bool.not_true, Bool.cond_false]
      rw [ite_eq_left (of_decide_eq_true hmr)]
      have hwt2 : (bif decide (2 * hj_hi < m + 1) then 0 else capW8000 (2 * (hb_hi + 5 * hj_hi + 9 * ht_hi) / (m + 1))) =
          (if 2 * hj_hi < m + 1 then 0 else capW8000 (2 * (hb_hi + 5 * hj_hi + 9 * ht_hi) / (m + 1))) := by
        by_cases h2j : 2 * hj_hi < m + 1 <;> simp [h2j]
      rw [hwt2]
      set wt := min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1)))
        (if 2 * hj_hi < m + 1 then 0 else capW8000 (2 * (hb_hi + 5 * hj_hi + 9 * ht_hi) / (m + 1)))
      cases hwt : decide (wt < MA_u)
      · simp [show ¬ (wt < MA_u) from of_decide_eq_false hwt]
      · simp only [Bool.not_true, Bool.cond_false, ite_eq_left (of_decide_eq_true hwt)]
        cases hrtm : Nat.beq (r - m) 1 <;> simp [show ((r - m) == 1) = Nat.beq (r - m) 1 from rfl, hrtm]
  · rw [ite_eq_left (by simp [show (m == 255) = true from hm])]

@[inline] def getRcFast (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) : ℕ :=
  match Nat.beq s_lo 0 with
  | true => bif Nat.beq hj_lo 0 then card2 else ambUb4Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo
  | false => ambUb4Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo

private theorem rc_le_getRcFast (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) :
    (if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo) ≤
      getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo := by
  unfold getRcFast
  cases hs : Nat.beq s_lo 0
  · simp only [show (s_lo == 0) = false from hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ambCount24000_ub4_shift_le_ambUb4Fast _ _ _ _
  · cases hj : Nat.beq hj_lo 0
    · simp only [show (s_lo == 0) = true from hs, show (hj_lo == 0) = false from hj,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact ambCount24000_ub4_shift_le_ambUb4Fast _ _ _ _
    · simp only [show (s_lo == 0) = true from hs, show (hj_lo == 0) = true from hj,
        Bool.and_self, ↓reduceIte, Bool.cond_true]
      exact le_rfl

@[inline] def getRcFast1 (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) : ℕ :=
  match Nat.beq s_lo 0 with
  | true => bif Nat.beq hj_lo 0 then card2 else ambUb1Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo
  | false => ambUb1Fast (Nat.sub B2b hb_lo) (Nat.sub B2j hj_lo) (Nat.sub B2t ht_lo) hb_lo

private theorem rc_le_getRcFast1 (card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo : ℕ) :
    (if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo) ≤
      getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo := by
  unfold getRcFast1
  cases hs : Nat.beq s_lo 0
  · simp only [show (s_lo == 0) = false from hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ambCount24000_ub4_shift_le_ambUb1Fast _ _ _ _
  · cases hj : Nat.beq hj_lo 0
    · simp only [show (s_lo == 0) = true from hs, show (hj_lo == 0) = false from hj,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact ambCount24000_ub4_shift_le_ambUb1Fast _ _ _ _
    · simp only [show (s_lo == 0) = true from hs, show (hj_lo == 0) = true from hj,
        Bool.and_self, ↓reduceIte, Bool.cond_true]
      exact le_rfl

/-- Direct `tag 39` leaf checker (tries `getRcFast1` 1-block `ambUb` first, falls back to 4-block on 2.2% miss!). -/
def checkTag39Direct (W_lo MA_u : ℕ) (G : BAGram) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then false else
  bif Nat.ble s_hi s_lo then false else
  bif nlt B2b hb_hi then false else
  bif nlt B2j hj_hi then false else
  bif nlt B2t ht_hi then false else
  bif nlt hb_hi hb_lo then false else
  bif nlt hj_hi hj_lo then false else
  bif nlt ht_hi ht_lo then false else
    let B0 := Nat.sub B2b hb_lo; let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
    let B1 := Nat.sub B2b hb_hi; let J1 := Nat.sub B2j hj_hi
    bif nlt B0 b_cut then false else
    bif nlt J0 j_cut then false else
    bif nlt T0 t_cut then false else
    bif nlt j_cut (Nat.mul 3 t_cut) then false else
    bif nlt B1 J0 then false else
    bif nlt J1 (Nat.mul 3 T0) then false else
      let (sq_hi, sq_sl) := greedySqAndSlopeFast MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let lim_hi := Nat.mul 4800000000000000 sq_hi
      let c_s_bez := Nat.mul 4800000000000000 sq_sl
      let p := baLinWeightsFast G b_cut j_cut t_cut
      let ba0 := evalBALinFast p B0 J0 T0
      let ok2 := bif nlt ba0 lim_hi then true else
        bif Nat.beq lb2 31 then false else
        verifyFarkasPre ft s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          p.1 p.2.1 p.2.2 c_s_bez (Nat.sub ba0 lim_hi) lb2 fk2 true
      bif !(ok2) then false else
      let lb_x := ambLbShiftFast b_cut j_cut t_cut hb_lo
      let dm1 := Nat.sub dim2 1
      let c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
      bif Nat.ble c1 (Nat.add lb_x dm1) then true else
      bif Nat.beq lb1 31 then
        Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) (Nat.add lb_x dm1)
      else
        let sl := cutSlopesFast B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
        bif verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c1 lb_x) dm1) lb1 fk1 then true
        else
          let c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
          bif Nat.ble c4 (Nat.add lb_x dm1) then true else
          verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c4 lb_x) dm1) lb1 fk1

/-- Direct `tag 35` leaf checker (tries `getRcFast1` first, falls back to `getRcFast` on miss!). -/
def checkTag35Direct (MA_u : ℕ) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m_wf1 : ℕ) : Bool :=
  bif Nat.beq s_lo 0 then false else
  bif Nat.ble s_hi s_lo then false else
  bif nlt B2b hb_hi then false else
  bif nlt B2j hj_hi then false else
  bif nlt B2t ht_hi then false else
  bif nlt hb_hi hb_lo then false else
  bif nlt hj_hi hj_lo then false else
  bif nlt ht_hi ht_lo then false else
  bif Nat.ble 256 m_wf1 then false else
    let B0 := Nat.sub B2b hb_lo; let J0 := Nat.sub B2j hj_lo; let T0 := Nat.sub B2t ht_lo
    bif nlt B0 b_cut then false else
    bif nlt J0 j_cut then false else
    bif nlt T0 t_cut then false else
    bif nlt j_cut (Nat.mul 3 t_cut) then false else
    let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
    bif !(nlt (Nat.add (Nat.add b_cut (Nat.mul 5 j_cut)) (Nat.mul 9 t_cut)) wf1) then false else
    let lb_x := ambLbShiftFast b_cut j_cut t_cut hb_lo; let dm1 := Nat.sub dim2 1
    let c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif Nat.ble c1 (Nat.add lb_x dm1) then true else
    bif Nat.beq lb1 31 then
      Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) (Nat.add lb_x dm1)
    else
      let sl := cutSlopesFast B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
      bif verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
        sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c1 lb_x) dm1) lb1 fk1 then true
      else
        let c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
        bif Nat.ble c4 (Nat.add lb_x dm1) then true else
        verifyFarkas3D ft s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          sl.1 sl.2.1 sl.2.2 (Nat.sub (Nat.sub c4 lb_x) dm1) lb1 fk1

def checkTag30Direct (W_lo MA_u : ℕ) (G : BAGram) (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  let sq4M := match Nat.beq s_lo 0 with
    | true => match Nat.beq hj_lo 0 with
      | true => let d := Nat.sub (Nat.mul 4 r) s_hi; Nat.div (Nat.mul (Nat.mul d d) MA_u) 4
      | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
    | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  nlt (evalBALinFast (baLinWeightsFast G rb rj rt) bs js ts) (Nat.mul 4800000000000000 sq4M)

def checkTag34Direct (W_lo MA_u : ℕ) (G : BAGram) (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi idx : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let sq4M := match Nat.beq s_lo 0 with
    | true => match Nat.beq hj_lo 0 with
      | true => let d := Nat.sub (Nat.mul 4 r) s_hi; Nat.div (Nat.mul (Nat.mul d d) MA_u) 4
      | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
    | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  let limBez := Nat.mul 4800000000000000 sq4M
  let wB2 := baLinWeightsFast G rb rj rt
  let ti := Nat.div idx 13; let ji := Nat.mod idx 13
  let ts := Nat.div (Nat.mul rt ti) 10; let jmin := Nat.mul 3 ts
  let js := Nat.add jmin (Nat.div (Nat.mul (Nat.sub rj jmin) ji) 12)
  let jtCost := Nat.add (Nat.mul wB2.2.1 js) (Nat.mul wB2.2.2 ts)
  let bs := bif !(nlt jtCost limBez) then 0 else
    bif Nat.ble 1 wB2.1 then nmin rb (Nat.div (Nat.sub (Nat.sub limBez jtCost) 1) wB2.1) else rb
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  nlt (evalBALinFast wB2 bs js ts) limBez

def checkTag32Direct (MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m : ℕ) : Bool :=
  bif Nat.ble 256 m then false else
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  nlt (Nat.add (Nat.add bs (Nat.mul 5 js)) (Nat.mul 9 ts)) (computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m)

def checkTag31Direct (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo bs js ts : ℕ) : Bool :=
  let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
  bif !(Nat.ble bs rb) then false else bif !(Nat.ble js rj) then false else bif !(Nat.ble ts rt) then false else
  let rc1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  bif nlt rc1 dim2 then true else
  let lb := ambLbFast bs js ts
  let okCnt := bif Nat.ble (Nat.add (Nat.sub rc1 dim2) 1) lb then true else
    let rc4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    bif nlt rc4 dim2 then true else Nat.ble (Nat.add (Nat.sub rc4 dim2) 1) lb
  bif !(okCnt) then false else
  let rem_s := bif Nat.ble (Nat.mul 4 r) s_hi then 0 else Nat.sub (Nat.mul 4 r) s_hi
  bif Nat.beq rem_s 0 then false else
  !(canFitFast24kP b_lo j_lo t_lo W_lo MA_u ex_num wG0 a bs js ts rem_s r)

/-! ### Bit-packing helpers to reduce direct leaf checkers to `checkHStream24kV2` -/

private theorem pack_bits_extract (w : ℕ) (a b : ℕ) (hb : b < 2 ^ a) :
    ((w * 2 ^ a + b) &&& (2 ^ a - 1)) = b ∧ ((w * 2 ^ a + b) >>> a) = w := by
  have h1 : (w * 2 ^ a + b) &&& (2 ^ a - 1) = (w * 2 ^ a + b) % 2 ^ a :=
    Nat.and_two_pow_sub_one_eq_mod _ a
  have h2 : (w * 2 ^ a + b) >>> a = (w * 2 ^ a + b) / 2 ^ a :=
    Nat.shiftRight_eq_div_pow _ a
  rw [h1, h2]
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem pack_step {b a w : ℕ} (hb : b < 2 ^ a) :
    ((b + 2 ^ a * w) &&& (2 ^ a - 1)) = b ∧ ((b + 2 ^ a * w) >>> a) = w := by
  have h := pack_bits_extract w a b hb
  rwa [Nat.add_comm, Nat.mul_comm] at h

private theorem shr_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

private def packW39 (t_cut j_cut b_cut lb1 fk1 lb2 fk2 : ℕ) : ℕ :=
  39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))

private theorem packW39_fields {t_cut j_cut b_cut lb1 fk1 lb2 fk2 : ℕ}
    (ht : t_cut < 8192) (hj : j_cut < 16384) (hb : b_cut < 32768)
    (hl1 : lb1 < 32) (hf1 : fk1 < 4) (hl2 : lb2 < 32) (hf2 : fk2 < 4) :
    let w := packW39 t_cut j_cut b_cut lb1 fk1 lb2 fk2
    (w &&& 63) = 39 ∧ ((w >>> 6) &&& 8191) = t_cut ∧ ((w >>> 19) &&& 16383) = j_cut ∧
    ((w >>> 33) &&& 32767) = b_cut ∧ ((w >>> 48) &&& 31) = lb1 ∧ ((w >>> 53) &&& 3) = fk1 ∧
    ((w >>> 55) &&& 31) = lb2 ∧ ((w >>> 60) &&& 3) = fk2 := by
  dsimp only [packW39]
  obtain ⟨h0, s0⟩ := pack_step (a := 6) (by decide : 39 < 2 ^ 6)
  obtain ⟨h1, s1⟩ := pack_step (a := 13) (by simpa using ht : t_cut < 2 ^ 13)
  obtain ⟨h2, s2⟩ := pack_step (a := 14) (by simpa using hj : j_cut < 2 ^ 14)
  obtain ⟨h3, s3⟩ := pack_step (a := 15) (by simpa using hb : b_cut < 2 ^ 15)
  obtain ⟨h4, s4⟩ := pack_step (a := 5) (by simpa using hl1 : lb1 < 2 ^ 5)
  obtain ⟨h5, s5⟩ := pack_step (a := 2) (by simpa using hf1 : fk1 < 2 ^ 2)
  obtain ⟨h6, s6⟩ := pack_step (a := 5) (by simpa using hl2 : lb2 < 2 ^ 5)
  have r19 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 19 =
      j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2)))) := by
    rw [show (19 : ℕ) = 6 + 13 by rfl, ← shr_add, s0, s1]
  have r33 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 33 =
      b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))) := by
    rw [show (33 : ℕ) = 19 + 14 by rfl, ← shr_add, r19, s2]
  have r48 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 48 =
      lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2)) := by
    rw [show (48 : ℕ) = 33 + 15 by rfl, ← shr_add, r33, s3]
  have r53 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 53 =
      fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2) := by
    rw [show (53 : ℕ) = 48 + 5 by rfl, ← shr_add, r48, s4]
  have r55 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 55 =
      lb2 + 2 ^ 5 * fk2 := by
    rw [show (55 : ℕ) = 53 + 2 by rfl, ← shr_add, r53, s5]
  have r60 : (39 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * (lb2 + 2 ^ 5 * fk2))))))) >>> 60 =
      fk2 := by
    rw [show (60 : ℕ) = 55 + 5 by rfl, ← shr_add, r55, s6]
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s0]; exact h1
  · rw [r19]; exact h2
  · rw [r33]; exact h3
  · rw [r48]; exact h4
  · rw [r53]; exact h5
  · rw [r55]; exact h6
  · rw [r60, Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.mod_eq_of_lt hf2]

private def packW35 (t_cut j_cut b_cut lb1 fk1 m : ℕ) : ℕ :=
  35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))

private theorem packW35_fields {t_cut j_cut b_cut lb1 fk1 m : ℕ}
    (ht : t_cut < 8192) (hj : j_cut < 16384) (hb : b_cut < 32768)
    (hl1 : lb1 < 32) (hf1 : fk1 < 4) (hm : m < 256) :
    let w := packW35 t_cut j_cut b_cut lb1 fk1 m
    (w &&& 63) = 35 ∧ ((w >>> 6) &&& 8191) = t_cut ∧ ((w >>> 19) &&& 16383) = j_cut ∧
    ((w >>> 33) &&& 32767) = b_cut ∧ ((w >>> 48) &&& 31) = lb1 ∧ ((w >>> 53) &&& 3) = fk1 ∧
    ((w >>> 55) &&& 255) = m := by
  dsimp only [packW35]
  obtain ⟨h0, s0⟩ := pack_step (a := 6) (by decide : 35 < 2 ^ 6)
  obtain ⟨h1, s1⟩ := pack_step (a := 13) (by simpa using ht : t_cut < 2 ^ 13)
  obtain ⟨h2, s2⟩ := pack_step (a := 14) (by simpa using hj : j_cut < 2 ^ 14)
  obtain ⟨h3, s3⟩ := pack_step (a := 15) (by simpa using hb : b_cut < 2 ^ 15)
  obtain ⟨h4, s4⟩ := pack_step (a := 5) (by simpa using hl1 : lb1 < 2 ^ 5)
  obtain ⟨h5, s5⟩ := pack_step (a := 2) (by simpa using hf1 : fk1 < 2 ^ 2)
  have r19 : (35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))) >>> 19 =
      j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m))) := by
    rw [show (19 : ℕ) = 6 + 13 by rfl, ← shr_add, s0, s1]
  have r33 : (35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))) >>> 33 =
      b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)) := by
    rw [show (33 : ℕ) = 19 + 14 by rfl, ← shr_add, r19, s2]
  have r48 : (35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))) >>> 48 =
      lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m) := by
    rw [show (48 : ℕ) = 33 + 15 by rfl, ← shr_add, r33, s3]
  have r53 : (35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))) >>> 53 =
      fk1 + 2 ^ 2 * m := by
    rw [show (53 : ℕ) = 48 + 5 by rfl, ← shr_add, r48, s4]
  have r55 : (35 + 2 ^ 6 * (t_cut + 2 ^ 13 * (j_cut + 2 ^ 14 * (b_cut + 2 ^ 15 * (lb1 + 2 ^ 5 * (fk1 + 2 ^ 2 * m)))))) >>> 55 =
      m := by
    rw [show (55 : ℕ) = 53 + 2 by rfl, ← shr_add, r53, s5]
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s0]; exact h1
  · rw [r19]; exact h2
  · rw [r33]; exact h3
  · rw [r48]; exact h4
  · rw [r53]; exact h5
  · rw [r55, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_eq_of_lt hm]

private def packW30 (tg ts js bs m : ℕ) : ℕ :=
  tg + 2 ^ 6 * (ts + 2 ^ 13 * (js + 2 ^ 14 * (bs + 2 ^ 15 * m)))

private theorem packW30_fields {tg ts js bs m : ℕ}
    (htg : tg < 64) (ht : ts < 8192) (hj : js < 16384) (hb : bs < 32768) (hm : m < 256) :
    let w := packW30 tg ts js bs m
    (w &&& 63) = tg ∧ ((w >>> 6) &&& 8191) = ts ∧ ((w >>> 19) &&& 16383) = js ∧
    ((w >>> 33) &&& 32767) = bs ∧ ((w >>> 48) &&& 255) = m := by
  dsimp only [packW30]
  obtain ⟨h0, s0⟩ := pack_step (a := 6) (by simpa using htg : tg < 2 ^ 6)
  obtain ⟨h1, s1⟩ := pack_step (a := 13) (by simpa using ht : ts < 2 ^ 13)
  obtain ⟨h2, s2⟩ := pack_step (a := 14) (by simpa using hj : js < 2 ^ 14)
  obtain ⟨h3, s3⟩ := pack_step (a := 15) (by simpa using hb : bs < 2 ^ 15)
  have r19 : (tg + 2 ^ 6 * (ts + 2 ^ 13 * (js + 2 ^ 14 * (bs + 2 ^ 15 * m)))) >>> 19 =
      js + 2 ^ 14 * (bs + 2 ^ 15 * m) := by
    rw [show (19 : ℕ) = 6 + 13 by rfl, ← shr_add, s0, s1]
  have r33 : (tg + 2 ^ 6 * (ts + 2 ^ 13 * (js + 2 ^ 14 * (bs + 2 ^ 15 * m)))) >>> 33 =
      bs + 2 ^ 15 * m := by
    rw [show (33 : ℕ) = 19 + 14 by rfl, ← shr_add, r19, s2]
  have r48 : (tg + 2 ^ 6 * (ts + 2 ^ 13 * (js + 2 ^ 14 * (bs + 2 ^ 15 * m)))) >>> 48 =
      m := by
    rw [show (48 : ℕ) = 33 + 15 by rfl, ← shr_add, r33, s3]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [s0]; exact h1
  · rw [r19]; exact h2
  · rw [r33]; exact h3
  · rw [r48, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_eq_of_lt hm]

private theorem checkTag39Direct_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {G : BAGram} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : checkTag39Direct W_lo MA_u G (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 = true) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold checkTag39Direct at h; dsimp only at h
  simp only [nadd_eq, nsub_eq, nmul_eq, nlt_eq, baLinWeightsFast_eq, evalBALinFast_eq, ambLbShiftFast_eq, cutSlopesFast_eq] at h
  have hsq := greedySqAndSlopeFast_eq MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  rw [hsq.1, hsq.2] at h
  -- Unpack preconditions
  have hs0 : s_lo ≠ 0 := by
    cases hc : Nat.beq s_lo 0
    · exact beq_false_ne hc
    · rw [hc] at h; simp only [Bool.cond_true] at h; cases h
  have hs_lt : s_lo < s_hi := by
    cases hc : Nat.ble s_hi s_lo
    · exact ble_false_lt hc
    · rw [show Nat.beq s_lo 0 = false from beq_false_of_ne hs0, hc] at h; simp only [Bool.cond_false, Bool.cond_true] at h; cases h
  have hble_s : Nat.ble s_hi s_lo = false := by
    cases hc : Nat.ble s_hi s_lo; rfl; exfalso; have := Nat.le_of_ble_eq_true hc; omega
  rw [show Nat.beq s_lo 0 = false from beq_false_of_ne hs0, hble_s] at h
  simp only [Bool.cond_false] at h
  have hB2b_ge : hb_hi ≤ B2b := by by_contra hc; simp only [show B2b < hb_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2b < hb_hi) by omega, decide_false, Bool.cond_false] at h
  have hB2j_ge : hj_hi ≤ B2j := by by_contra hc; simp only [show B2j < hj_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2j < hj_hi) by omega, decide_false, Bool.cond_false] at h
  have hB2t_ge : ht_hi ≤ B2t := by by_contra hc; simp only [show B2t < ht_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2t < ht_hi) by omega, decide_false, Bool.cond_false] at h
  have hhb_le : hb_lo ≤ hb_hi := by by_contra hc; simp only [show hb_hi < hb_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (hb_hi < hb_lo) by omega, decide_false, Bool.cond_false] at h
  have hhj_le : hj_lo ≤ hj_hi := by by_contra hc; simp only [show hj_hi < hj_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (hj_hi < hj_lo) by omega, decide_false, Bool.cond_false] at h
  have hht_le : ht_lo ≤ ht_hi := by by_contra hc; simp only [show ht_hi < ht_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (ht_hi < ht_lo) by omega, decide_false, Bool.cond_false] at h
  have hb_cut_le : b_cut ≤ B2b - hb_lo := by by_contra hc; simp only [show B2b - hb_lo < b_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2b - hb_lo < b_cut) by omega, decide_false, Bool.cond_false] at h
  have hj_cut_le : j_cut ≤ B2j - hj_lo := by by_contra hc; simp only [show B2j - hj_lo < j_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2j - hj_lo < j_cut) by omega, decide_false, Bool.cond_false] at h
  have ht_cut_le : t_cut ≤ B2t - ht_lo := by by_contra hc; simp only [show B2t - ht_lo < t_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2t - ht_lo < t_cut) by omega, decide_false, Bool.cond_false] at h
  have hj3t : 3 * t_cut ≤ j_cut := by by_contra hc; simp only [show j_cut < 3 * t_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (j_cut < 3 * t_cut) by omega, decide_false, Bool.cond_false] at h
  have hB1J0 : B2j - hj_lo ≤ B2b - hb_hi := by by_contra hc; simp only [show B2b - hb_hi < B2j - hj_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2b - hb_hi < B2j - hj_lo) by omega, decide_false, Bool.cond_false] at h
  have hJ13T0 : 3 * (B2t - ht_lo) ≤ B2j - hj_hi := by by_contra hc; simp only [show B2j - hj_hi < 3 * (B2t - ht_lo) by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2j - hj_hi < 3 * (B2t - ht_lo)) by omega, decide_false, Bool.cond_false] at h
  set sq_hi := greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  set sq_sl := greedySSlope24k MA_u W_lo hb_hi hj_hi ht_hi r s_hi
  have hlim_eq : sq_hi * (480 * CAP_UNIT) = 4800000000000000 * sq_hi := by unfold CAP_UNIT; ring
  have hcsb_eq : sq_sl * (480 * CAP_UNIT) = 4800000000000000 * sq_sl := by unfold CAP_UNIT; ring
  set lim_hi := 4800000000000000 * sq_hi
  set c_s_bez := 4800000000000000 * sq_sl
  set p := baLinWeights G b_cut j_cut t_cut
  set ba0 := evalBALin p (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo)
  have hok2_b : (bif decide (ba0 < lim_hi) then true else bif Nat.beq lb2 31 then false else
      verifyFarkasPre (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2 fk2 true) = true := by
    cases ho : (bif decide (ba0 < lim_hi) then true else bif Nat.beq lb2 31 then false else
      verifyFarkasPre (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2 fk2 true)
    · rw [ho] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
    · rfl
  rw [hok2_b] at h; simp only [Bool.not_true, Bool.cond_false] at h
  -- Choose packed `(lb2', fk2')` and `(lb1', fk1')` fitting bit widths `< 32` and `< 4`
  have ⟨lb2', fk2', hlb2'_lt, hfk2'_lt, hok2_v2⟩ :
      ∃ lb2' fk2', lb2' < 32 ∧ fk2' < 4 ∧
        (if ba0 < lim_hi then true else if lb2' == 31 then false else
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2' fk2' true) = true := by
    by_cases hba : ba0 < lim_hi
    · exact ⟨31, 0, by decide, by decide, by simp [hba]⟩
    · simp only [hba, decide_false, Bool.cond_false] at hok2_b
      cases h31 : Nat.beq lb2 31
      · rw [h31] at hok2_b; simp only [Bool.cond_false] at hok2_b
        obtain ⟨hlb2_lt, hwit2⟩ := verifyFarkasPre_sound_wit hsz hak_pos hok2_b
        have hfk2_lt : fk2 < 4 := by
          have hstrict_fk : ∀ {ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds},
              farkas4VerifyOne ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk2 true = true → fk2 < 4 := by
            intro ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds hf
            rcases farkas4VerifyOne_fk_lt hf with hLn0 | hlt
            · unfold farkas4VerifyOne at hf; simp [hLn0] at hf
            · exact hlt
          unfold verifyFarkasWit24k at hwit2; dsimp only at hwit2
          by_cases hl0 : (lb2 == 0) = true
          · rw [ite_eq_left hl0] at hwit2
            cases hf1 : farkas4VerifyOne p.1 p.2.1 p.2.2 c_s_bez _ _ _ _ _ (ba0 - lim_hi) _ _ _ _ fk2 true
            · rw [hf1] at hwit2; simp at hwit2
            · exact hstrict_fk hf1
          · rw [ite_eq_right hl0] at hwit2
            by_cases hk14 : 14 ≤ (if 15 ≤ lb2 then lb2 - 15 else lb2 - 1)
            · rw [ite_eq_left hk14] at hwit2; cases hwit2
            · rw [ite_eq_right hk14] at hwit2
              by_cases ha0 : (alpha_N[if 15 ≤ lb2 then lb2 - 15 else lb2 - 1]! == 0) = true
              · rw [ite_eq_left ha0] at hwit2; cases hwit2
              · rw [ite_eq_right ha0] at hwit2
                by_cases hfl : 15 ≤ lb2
                · rw [ite_eq_left hfl] at hwit2
                  by_cases hst0 : ((slopeCoeffs (if 15 ≤ lb2 then lb2 - 15 else lb2 - 1)).2.2 == 0) = true
                  · rw [ite_eq_left hst0] at hwit2; cases hwit2
                  · rw [ite_eq_right hst0] at hwit2; exact hstrict_fk hwit2
                · rw [ite_eq_right hfl] at hwit2; exact hstrict_fk hwit2
        refine ⟨lb2, fk2, by omega, hfk2_lt, ?_⟩
        rw [ite_eq_right hba, ite_eq_right (by simp [show lb2 ≠ 31 by omega])]; exact hwit2
      · rw [h31] at hok2_b; simp only [Bool.cond_true] at hok2_b; cases hok2_b
  set c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set rc_v2 := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo
  have hrc_le1 : rc_v2 ≤ c1 := rc_le_getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  have hrc_le4 : rc_v2 ≤ c4 := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
  have ⟨lb1', fk1', hlb1'_lt, hfk1'_lt, hok1_v2⟩ :
      ∃ lb1' fk1', lb1' < 32 ∧ fk1' < 4 ∧
        (if rc_v2 ≤ lb_x + (dim2 - 1) then true else if lb1' == 31 then false else
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
            0 (rc_v2 - lb_x - (dim2 - 1)) lb1' fk1' false) = true := by
    by_cases hrc : rc_v2 ≤ lb_x + (dim2 - 1)
    · exact ⟨31, 0, by decide, by decide, by simp [hrc]⟩
    · have hble_c1 : Nat.ble c1 (lb_x + (dim2 - 1)) = false := by
        cases hb : Nat.ble c1 (lb_x + (dim2 - 1)); rfl; exfalso; exact hrc (hrc_le1.trans (Nat.le_of_ble_eq_true hb))
      have hble_c4 : Nat.ble c4 (lb_x + (dim2 - 1)) = false := by
        cases hb : Nat.ble c4 (lb_x + (dim2 - 1)); rfl; exfalso; exact hrc (hrc_le4.trans (Nat.le_of_ble_eq_true hb))
      rw [hble_c1] at h; simp only [Bool.cond_false] at h
      cases h31 : Nat.beq lb1 31
      · rw [h31] at h; simp only [Bool.cond_false] at h
        have hfk_of : ∀ {c : ℕ}, rc_v2 ≤ c →
            verifyFarkas3D (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
              s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
              (c - lb_x - (dim2 - 1)) lb1 fk1 = true →
            ∃ lb1' fk1', lb1' < 32 ∧ fk1' < 4 ∧
              (if rc_v2 ≤ lb_x + (dim2 - 1) then true else if lb1' == 31 then false else
                verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
                  s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
                  0 (rc_v2 - lb_x - (dim2 - 1)) lb1' fk1' false) = true := fun {c} hcle hvf => by
          obtain ⟨hlb1_lt, hfk1_lt, hwit1⟩ := verifyFarkas3D_sound_wit (s_hi := s_hi) hsz hak_pos hvf
          have hwit1' := verifyFarkasWit24k_mono_need (need1 := rc_v2 - lb_x - (dim2 - 1)) (by omega) hwit1
          refine ⟨lb1, fk1, by omega, hfk1_lt, ?_⟩
          rw [ite_eq_right hrc, ite_eq_right (by simp [show lb1 ≠ 31 by omega])]; exact hwit1'
        cases hvf1 : verifyFarkas3D (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
            s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
            (c1 - lb_x - (dim2 - 1)) lb1 fk1
        · rw [hvf1] at h; simp only [Bool.cond_false] at h
          rw [hble_c4] at h; simp only [Bool.cond_false] at h
          exact hfk_of hrc_le4 h
        · exact hfk_of hrc_le1 hvf1
      · rw [h31] at h; simp only [Bool.cond_true] at h
        rw [hble_c4] at h; cases h
  have ht_lt : t_cut < 8192 := by dsimp [T_MAX24000] at hB2t; omega
  have hj_lt : j_cut < 16384 := by dsimp [J_MAX24000] at hB2j; omega
  have hb_lt : b_cut < 32768 := by dsimp [B_MAX24000] at hB2b; omega
  refine ⟨packW39 t_cut j_cut b_cut lb1' fk1' lb2' fk2', ?_⟩
  obtain ⟨htg, hft, hfj, hfb, hfl1, hff1, hfl2, hff2⟩ :=
    packW39_fields ht_lt hj_lt hb_lt hlb1'_lt hfk1'_lt hlb2'_lt hfk2'_lt
  unfold checkHStream24kV2; dsimp only
  rw [htg]
  simp only [show (39 == 0) = false by decide, show (39 == 40) = false by decide,
    show (39 == 1) = false by decide, show (39 == 41) = false by decide,
    show (39 == 2) = false by decide, show (39 == 42) = false by decide,
    show (39 == 3) = false by decide, show (39 == 43) = false by decide,
    show (39 == 11) = false by decide, show (39 == 31) = false by decide,
    show (39 == 39) = true by decide, show (39 == 36) = false by decide,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  have hok39 : checkTag39_24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 B2b B2j B2t
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
      (if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo)
      (packW39 t_cut j_cut b_cut lb1' fk1' lb2' fk2') = true := by
    unfold checkTag39_24k; dsimp only
    rw [hft, hfj, hfb, hfl1, hff1, hfl2, hff2]
    rw [ite_eq_right (by simp only [show (s_lo == 0) = false from beq_false_of_ne hs0, show ¬ (s_hi ≤ s_lo) by omega, show ¬ (B2b < hb_hi) by omega,
      show ¬ (B2j < hj_hi) by omega, show ¬ (B2t < ht_hi) by omega, show ¬ (hb_hi < hb_lo) by omega,
      show ¬ (hj_hi < hj_lo) by omega, show ¬ (ht_hi < ht_lo) by omega, decide_false, Bool.false_or, Bool.false_eq_true, not_false_eq_true])]
    rw [ite_eq_right (by simp only [show ¬ (B2b - hb_lo < b_cut) by omega, show ¬ (B2j - hj_lo < j_cut) by omega,
      show ¬ (B2t - ht_lo < t_cut) by omega, show ¬ (j_cut < 3 * t_cut) by omega,
      show ¬ (B2b - hb_hi < B2j - hj_lo) by omega, show ¬ (B2j - hj_hi < 3 * (B2t - ht_lo)) by omega,
      decide_false, Bool.false_or, Bool.false_eq_true, not_false_eq_true])]
    rw [hlim_eq, hcsb_eq]; rw [hok2_v2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hok1_v2
  rw [hok39]; rfl

private theorem checkTag35Direct_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {G : BAGram} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m_wf1 : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : checkTag35Direct MA_u (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m_wf1 = true) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold checkTag35Direct at h; dsimp only at h
  simp only [nadd_eq, nsub_eq, nmul_eq, nlt_eq, computeWf1Fast_eq, ambLbShiftFast_eq, cutSlopesFast_eq] at h
  have hs0 : s_lo ≠ 0 := by
    cases hc : Nat.beq s_lo 0
    · exact beq_false_ne hc
    · rw [hc] at h; simp only [Bool.cond_true] at h; cases h
  have hs_lt : s_lo < s_hi := by
    cases hc : Nat.ble s_hi s_lo
    · exact ble_false_lt hc
    · rw [show Nat.beq s_lo 0 = false from beq_false_of_ne hs0, hc] at h; simp only [Bool.cond_false, Bool.cond_true] at h; cases h
  have hble_s : Nat.ble s_hi s_lo = false := by
    cases hc : Nat.ble s_hi s_lo; rfl; exfalso; have := Nat.le_of_ble_eq_true hc; omega
  rw [show Nat.beq s_lo 0 = false from beq_false_of_ne hs0, hble_s] at h; simp only [Bool.cond_false] at h
  have hB2b_ge : hb_hi ≤ B2b := by by_contra hc; simp only [show B2b < hb_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2b < hb_hi) by omega, decide_false, Bool.cond_false] at h
  have hB2j_ge : hj_hi ≤ B2j := by by_contra hc; simp only [show B2j < hj_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2j < hj_hi) by omega, decide_false, Bool.cond_false] at h
  have hB2t_ge : ht_hi ≤ B2t := by by_contra hc; simp only [show B2t < ht_hi by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2t < ht_hi) by omega, decide_false, Bool.cond_false] at h
  have hhb_le : hb_lo ≤ hb_hi := by by_contra hc; simp only [show hb_hi < hb_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (hb_hi < hb_lo) by omega, decide_false, Bool.cond_false] at h
  have hhj_le : hj_lo ≤ hj_hi := by by_contra hc; simp only [show hj_hi < hj_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (hj_hi < hj_lo) by omega, decide_false, Bool.cond_false] at h
  have hht_le : ht_lo ≤ ht_hi := by by_contra hc; simp only [show ht_hi < ht_lo by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (ht_hi < ht_lo) by omega, decide_false, Bool.cond_false] at h
  have hm_lt : m_wf1 < 256 := by
    cases hc : Nat.ble 256 m_wf1
    · exact ble_false_lt hc
    · rw [hc] at h; simp only [Bool.cond_true] at h; cases h
  have hble_m : Nat.ble 256 m_wf1 = false := by
    cases hc : Nat.ble 256 m_wf1; rfl; exfalso; have := Nat.le_of_ble_eq_true hc; omega
  rw [hble_m] at h; simp only [Bool.cond_false] at h
  have hb_cut_le : b_cut ≤ B2b - hb_lo := by by_contra hc; simp only [show B2b - hb_lo < b_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2b - hb_lo < b_cut) by omega, decide_false, Bool.cond_false] at h
  have hj_cut_le : j_cut ≤ B2j - hj_lo := by by_contra hc; simp only [show B2j - hj_lo < j_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2j - hj_lo < j_cut) by omega, decide_false, Bool.cond_false] at h
  have ht_cut_le : t_cut ≤ B2t - ht_lo := by by_contra hc; simp only [show B2t - ht_lo < t_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (B2t - ht_lo < t_cut) by omega, decide_false, Bool.cond_false] at h
  have hj3t : 3 * t_cut ≤ j_cut := by by_contra hc; simp only [show j_cut < 3 * t_cut by omega, decide_true, Bool.cond_true] at h; cases h
  simp only [show ¬ (j_cut < 3 * t_cut) by omega, decide_false, Bool.cond_false] at h
  have hwf : b_cut + 5 * j_cut + 9 * t_cut < computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1 := by
    by_contra hc; simp [hc] at h
  simp only [hwf, decide_true, Bool.not_true, Bool.cond_false] at h
  set c1 := getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set c4 := getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set rc_v2 := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo
  have hrc_le1 : rc_v2 ≤ c1 := rc_le_getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  have hrc_le4 : rc_v2 ≤ c4 := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
  have ⟨lb1', fk1', hlb1'_lt, hfk1'_lt, hok1_v2⟩ :
      ∃ lb1' fk1', lb1' < 32 ∧ fk1' < 4 ∧
        (if rc_v2 ≤ lb_x + (dim2 - 1) then true else if lb1' == 31 then false else
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
            0 (rc_v2 - lb_x - (dim2 - 1)) lb1' fk1' false) = true := by
    by_cases hrc : rc_v2 ≤ lb_x + (dim2 - 1)
    · exact ⟨31, 0, by decide, by decide, by simp [hrc]⟩
    · have hble_c1 : Nat.ble c1 (lb_x + (dim2 - 1)) = false := by
        cases hb : Nat.ble c1 (lb_x + (dim2 - 1)); rfl; exfalso; exact hrc (hrc_le1.trans (Nat.le_of_ble_eq_true hb))
      have hble_c4 : Nat.ble c4 (lb_x + (dim2 - 1)) = false := by
        cases hb : Nat.ble c4 (lb_x + (dim2 - 1)); rfl; exfalso; exact hrc (hrc_le4.trans (Nat.le_of_ble_eq_true hb))
      rw [hble_c1] at h; simp only [Bool.cond_false] at h
      cases h31 : Nat.beq lb1 31
      · rw [h31] at h; simp only [Bool.cond_false] at h
        have hfk_of : ∀ {c : ℕ}, rc_v2 ≤ c →
            verifyFarkas3D (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
              s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
              (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
              (c - lb_x - (dim2 - 1)) lb1 fk1 = true →
            ∃ lb1' fk1', lb1' < 32 ∧ fk1' < 4 ∧
              (if rc_v2 ≤ lb_x + (dim2 - 1) then true else if lb1' == 31 then false else
                verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
                  s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
                  (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
                  0 (rc_v2 - lb_x - (dim2 - 1)) lb1' fk1' false) = true := fun {c} hcle hvf => by
          obtain ⟨hlb1_lt, hfk1_lt, hwit1⟩ := verifyFarkas3D_sound_wit (s_hi := s_hi) hsz hak_pos hvf
          have hwit1' := verifyFarkasWit24k_mono_need (need1 := rc_v2 - lb_x - (dim2 - 1)) (by omega) hwit1
          refine ⟨lb1, fk1, by omega, hfk1_lt, ?_⟩
          rw [ite_eq_right hrc, ite_eq_right (by simp [show lb1 ≠ 31 by omega])]; exact hwit1'
        cases hvf1 : verifyFarkas3D (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
            s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.1
            (cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut).2.2
            (c1 - lb_x - (dim2 - 1)) lb1 fk1
        · rw [hvf1] at h; simp only [Bool.cond_false] at h
          rw [hble_c4] at h; simp only [Bool.cond_false] at h
          exact hfk_of hrc_le4 h
        · exact hfk_of hrc_le1 hvf1
      · rw [h31] at h; simp only [Bool.cond_true] at h
        rw [hble_c4] at h; cases h
  have ht_lt : t_cut < 8192 := by dsimp [T_MAX24000] at hB2t; omega
  have hj_lt : j_cut < 16384 := by dsimp [J_MAX24000] at hB2j; omega
  have hb_lt : b_cut < 32768 := by dsimp [B_MAX24000] at hB2b; omega
  refine ⟨packW35 t_cut j_cut b_cut lb1' fk1' m_wf1, ?_⟩
  obtain ⟨htg, hft, hfj, hfb, hfl1, hff1, hfm⟩ :=
    packW35_fields ht_lt hj_lt hb_lt hlb1'_lt hfk1'_lt hm_lt
  unfold checkHStream24kV2; dsimp only
  rw [htg]
  simp only [show (35 == 0) = false by decide, show (35 == 40) = false by decide,
    show (35 == 1) = false by decide, show (35 == 41) = false by decide,
    show (35 == 2) = false by decide, show (35 == 42) = false by decide,
    show (35 == 3) = false by decide, show (35 == 43) = false by decide,
    show (35 == 11) = false by decide, show (35 == 31) = false by decide,
    show (35 == 39) = false by decide, show (35 == 36) = false by decide,
    show (35 == 35) = true by decide, show (35 == 37) = false by decide,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  have hok35 : checkTag35_24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
      (if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo)
      (packW35 t_cut j_cut b_cut lb1' fk1' m_wf1) = true := by
    unfold checkTag35_24k; dsimp only
    rw [hft, hfj, hfb, hfl1, hff1, hfm]
    rw [ite_eq_right (by simp only [show (s_lo == 0) = false from beq_false_of_ne hs0, show ¬ (s_hi ≤ s_lo) by omega, show ¬ (B2b < hb_hi) by omega,
      show ¬ (B2j < hj_hi) by omega, show ¬ (B2t < ht_hi) by omega, show ¬ (hb_hi < hb_lo) by omega,
      show ¬ (hj_hi < hj_lo) by omega, show ¬ (ht_hi < ht_lo) by omega, decide_false, Bool.false_or, Bool.false_eq_true, not_false_eq_true])]
    rw [ite_eq_right (by simp only [show ¬ (B2b - hb_lo < b_cut) by omega, show ¬ (B2j - hj_lo < j_cut) by omega,
      show ¬ (B2t - ht_lo < t_cut) by omega, show ¬ (j_cut < 3 * t_cut) by omega, decide_false, Bool.false_or, Bool.false_eq_true, not_false_eq_true])]
    rw [ite_eq_right (by omega)]
    exact hok1_v2
  rw [hok35]; rfl

private theorem okCnt_sound {rc_v2 rc1 rc4 dim2 lb : ℕ} (h1 : rc_v2 ≤ rc1) (h4 : rc_v2 ≤ rc4)
    (hge : ¬ rc_v2 < dim2)
    (h : (bif Nat.ble (rc1 - dim2 + 1) lb then true else bif decide (rc4 < dim2) then true else Nat.ble (rc4 - dim2 + 1) lb) = true) :
    rc_v2 - dim2 + 1 ≤ lb := by
  cases hb1 : Nat.ble (rc1 - dim2 + 1) lb
  · rw [hb1] at h; simp only [Bool.cond_false] at h
    have hc4 : ¬ (rc4 < dim2) := by omega
    simp only [hc4, decide_false, Bool.cond_false] at h
    have := Nat.le_of_ble_eq_true h; omega
  · have := Nat.le_of_ble_eq_true hb1; omega

private theorem checkTag30Direct_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {G : BAGram} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ}
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts = true) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold checkTag30Direct at h; dsimp only at h
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nlt_eq, ambLbFast_eq, baLinWeightsFast_eq, evalBALinFast_eq, greedySqFastOnly_eq] at h
  have hbs : bs ≤ B2b - hb_lo := by
    cases hc : Nat.ble bs (B2b - hb_lo)
    · rw [hc] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hjs : js ≤ B2j - hj_lo := by
    cases hc : Nat.ble js (B2j - hj_lo)
    · rw [show Nat.ble bs (B2b - hb_lo) = true from Nat.ble_eq.mpr hbs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hts : ts ≤ B2t - ht_lo := by
    cases hc : Nat.ble ts (B2t - ht_lo)
    · rw [show Nat.ble bs (B2b - hb_lo) = true from Nat.ble_eq.mpr hbs, show Nat.ble js (B2j - hj_lo) = true from Nat.ble_eq.mpr hjs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  rw [Nat.ble_eq.mpr hbs, Nat.ble_eq.mpr hjs, Nat.ble_eq.mpr hts] at h; simp only [Bool.not_true, Bool.cond_false] at h
  have ht_lt : ts < 8192 := by dsimp [T_MAX24000] at hB2t; omega
  have hj_lt : js < 16384 := by dsimp [J_MAX24000] at hB2j; omega
  have hb_lt : bs < 32768 := by dsimp [B_MAX24000] at hB2b; omega
  refine ⟨packW30 30 ts js bs 0, ?_⟩
  obtain ⟨htg, hft, hfj, hfb, _⟩ := packW30_fields (by decide : 30 < 64) ht_lt hj_lt hb_lt (by decide : 0 < 256)
  unfold checkHStream24kV2; dsimp only; rw [htg]
  simp only [show (30 == 0) = false by decide, show (30 == 40) = false by decide,
    show (30 == 1) = false by decide, show (30 == 41) = false by decide,
    show (30 == 2) = false by decide, show (30 == 42) = false by decide,
    show (30 == 3) = false by decide, show (30 == 43) = false by decide,
    show (30 == 11) = false by decide, show (30 == 31) = false by decide,
    show (30 == 39) = false by decide, show (30 == 36) = false by decide,
    show (30 == 35) = false by decide, show (30 == 37) = false by decide,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold checkHStream24k; dsimp only; rw [htg, hft, hfj, hfb]
  simp only [show (30 == 0) = false by decide, show (30 == 40) = false by decide,
    show (30 == 1) = false by decide, show (30 == 41) = false by decide,
    show (30 == 2) = false by decide, show (30 == 42) = false by decide,
    show (30 == 3) = false by decide, show (30 == 43) = false by decide,
    show (30 == 10) = false by decide, show (30 == 11) = false by decide,
    show (30 == 12) = false by decide, show (30 == 37) = false by decide,
    show (30 == 13) = false by decide, show (30 == 33) = false by decide,
    show (30 == 34) = false by decide, show (30 == 30) = true by decide,
    show (14 ≤ 30 && 30 < 28) = false by decide,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [show ¬ (B2b - hb_lo < bs) by omega, show ¬ (B2j - hj_lo < js) by omega, show ¬ (B2t - ht_lo < ts) by omega])]
  have hrc_le1 := rc_le_getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  have hrc_le4 := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set rc_v2 := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo
  by_cases hrc : rc_v2 < dim2
  · rw [ite_eq_left hrc]
  · rw [ite_eq_right hrc]
    have hc1 : ¬ (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) := by omega
    simp only [hc1, decide_false, Bool.cond_false] at h
    cases hok : (bif Nat.ble (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts) then true else
        bif decide (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) then true else
        Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts))
    · rw [hok] at h; simp at h
    · rw [hok] at h; simp only [Bool.not_true, Bool.cond_false, decide_eq_true_eq] at h
      have hlb := okCnt_sound hrc_le1 hrc_le4 hrc hok
      rw [ite_eq_right (by omega)]
      have hsq_eq : (match Nat.beq s_lo 0 with
        | true => match Nat.beq hj_lo 0 with
          | true => (4 * r - s_hi) * (4 * r - s_hi) * MA_u / 4
          | false => greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
        | false => greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi) =
        (if s_lo == 0 && hj_lo == 0 then (4 * r - s_hi) * (4 * r - s_hi) * MA_u / 4
         else greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi) := by
        cases hs0 : Nat.beq s_lo 0 <;> cases hj0 : Nat.beq hj_lo 0 <;>
          simp [show (s_lo == 0) = Nat.beq s_lo 0 from rfl, show (hj_lo == 0) = Nat.beq hj_lo 0 from rfl, hs0, hj0]
      rw [hsq_eq] at h
      have h480 (x : ℕ) : 4800000000000000 * x = x * 480 * CAP_UNIT := by unfold CAP_UNIT; ring
      rw [h480] at h
      rw [ite_eq_left h]
      rfl

private theorem checkTag34Direct_to_30 {W_lo MA_u : ℕ} {G : BAGram}
    {r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi idx : ℕ}
    (h : checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi idx = true) :
    ∃ bs js ts, checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts = true := by
  unfold checkTag34Direct at h; dsimp only at h
  cases hrc : nlt (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) dim2
  · rw [hrc] at h; simp only [Bool.cond_false] at h
    set rb := Nat.sub B2b hb_lo
    set rj := Nat.sub B2j hj_lo
    set rt := Nat.sub B2t ht_lo
    set sq4M := match Nat.beq s_lo 0 with
      | true => match Nat.beq hj_lo 0 with
        | true => let d := Nat.sub (Nat.mul 4 r) s_hi; Nat.div (Nat.mul (Nat.mul d d) MA_u) 4
        | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      | false => greedySqFastOnly MA_u W_lo hb_hi hj_hi ht_hi r s_hi
    set limBez := Nat.mul 4800000000000000 sq4M
    set wB2 := baLinWeightsFast G rb rj rt
    set ti := Nat.div idx 13
    set ji := Nat.mod idx 13
    set ts := Nat.div (Nat.mul rt ti) 10
    set jmin := Nat.mul 3 ts
    set js := Nat.add jmin (Nat.div (Nat.mul (Nat.sub rj jmin) ji) 12)
    set jtCost := Nat.add (Nat.mul wB2.2.1 js) (Nat.mul wB2.2.2 ts)
    set bs := bif !(nlt jtCost limBez) then 0
              else bif Nat.ble 1 wB2.1 then nmin rb (Nat.div (Nat.sub (Nat.sub limBez jtCost) 1) wB2.1) else rb
    refine ⟨bs, js, ts, ?_⟩
    unfold checkTag30Direct; dsimp only
    cases hbs : Nat.ble bs rb
    · rw [hbs] at h; simp at h
    · rw [hbs] at h; simp only [Bool.not_true, Bool.cond_false] at h ⊢
      cases hjs : Nat.ble js rj
      · rw [hjs] at h; simp at h
      · rw [hjs] at h; simp only [Bool.not_true, Bool.cond_false] at h ⊢
        cases hts : Nat.ble ts rt
        · rw [hts] at h; simp at h
        · rw [hts] at h; simp only [Bool.not_true, Bool.cond_false] at h ⊢
          rw [hrc]; exact h
  · refine ⟨0, 0, 0, ?_⟩
    unfold checkTag30Direct; dsimp only
    simp [Nat.ble_eq, hrc]

private theorem checkTag32Direct_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {G : BAGram} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ}
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m = true) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold checkTag32Direct at h; dsimp only at h
  simp only [nadd_eq, nsub_eq, nmul_eq, nlt_eq, ambLbFast_eq, computeWf1Fast_eq] at h
  have hm : m < 256 := by
    cases hc : Nat.ble 256 m
    · exact ble_false_lt hc
    · rw [hc] at h; simp only [Bool.cond_true] at h; cases h
  have hblem : Nat.ble 256 m = false := by cases hc : Nat.ble 256 m; rfl; exfalso; have := Nat.le_of_ble_eq_true hc; omega
  rw [hblem] at h; simp only [Bool.cond_false] at h
  have hbs : bs ≤ B2b - hb_lo := by
    cases hc : Nat.ble bs (B2b - hb_lo)
    · rw [hc] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hjs : js ≤ B2j - hj_lo := by
    cases hc : Nat.ble js (B2j - hj_lo)
    · rw [Nat.ble_eq.mpr hbs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hts : ts ≤ B2t - ht_lo := by
    cases hc : Nat.ble ts (B2t - ht_lo)
    · rw [Nat.ble_eq.mpr hbs, Nat.ble_eq.mpr hjs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  rw [Nat.ble_eq.mpr hbs, Nat.ble_eq.mpr hjs, Nat.ble_eq.mpr hts] at h; simp only [Bool.not_true, Bool.cond_false] at h
  have ht_lt : ts < 8192 := by dsimp [T_MAX24000] at hB2t; omega
  have hj_lt : js < 16384 := by dsimp [J_MAX24000] at hB2j; omega
  have hb_lt : bs < 32768 := by dsimp [B_MAX24000] at hB2b; omega
  refine ⟨packW30 32 ts js bs m, ?_⟩
  obtain ⟨htg, hft, hfj, hfb, hfm⟩ := packW30_fields (by decide : 32 < 64) ht_lt hj_lt hb_lt hm
  unfold checkHStream24kV2; dsimp only; rw [htg]
  simp only [show (32 == 0) = false by decide, show (32 == 40) = false by decide,
    show (32 == 1) = false by decide, show (32 == 41) = false by decide,
    show (32 == 2) = false by decide, show (32 == 42) = false by decide,
    show (32 == 3) = false by decide, show (32 == 43) = false by decide,
    show (32 == 11) = false by decide, show (32 == 31) = false by decide,
    show (32 == 39) = false by decide, show (32 == 36) = false by decide,
    show (32 == 35) = false by decide, show (32 == 37) = false by decide,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold checkHStream24k; dsimp only; rw [htg, hft, hfj, hfb, hfm]
  simp only [show (32 == 0) = false by decide, show (32 == 40) = false by decide,
    show (32 == 1) = false by decide, show (32 == 41) = false by decide,
    show (32 == 2) = false by decide, show (32 == 42) = false by decide,
    show (32 == 3) = false by decide, show (32 == 43) = false by decide,
    show (32 == 10) = false by decide, show (32 == 11) = false by decide,
    show (32 == 12) = false by decide, show (32 == 37) = false by decide,
    show (32 == 13) = false by decide, show (32 == 33) = false by decide,
    show (32 == 34) = false by decide, show (32 == 30) = false by decide,
    show (32 == 31) = false by decide, show (32 == 32) = true by decide,
    show (14 ≤ 32 && 32 < 28) = false by decide,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [show ¬ (B2b - hb_lo < bs) by omega, show ¬ (B2j - hj_lo < js) by omega, show ¬ (B2t - ht_lo < ts) by omega])]
  have hrc_le1 := rc_le_getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  have hrc_le4 := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
  set rc_v2 := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo
  by_cases hrc : rc_v2 < dim2
  · rw [ite_eq_left hrc]
  · rw [ite_eq_right hrc]
    have hc1 : ¬ (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) := by omega
    simp only [hc1, decide_false, Bool.cond_false] at h
    cases hok : (bif Nat.ble (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts) then true else
        bif decide (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) then true else
        Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts))
    · rw [hok] at h; simp at h
    · rw [hok] at h; simp only [Bool.not_true, Bool.cond_false, decide_eq_true_eq] at h
      have hlb := okCnt_sound hrc_le1 hrc_le4 hrc hok
      rw [ite_eq_right (by omega)]
      have hwf_eq : (if m == 255 then W_r_need - (hb_hi + 5 * hj_hi + 9 * ht_hi)
        else if m < r then
          let wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
          let wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * (hb_hi + 5 * hj_hi + 9 * ht_hi)) / (m + 1))
          let wt := min wt1 wt2
          if wt < MA_u then
            let cw_tm := capInv8000 (MA_u - wt)
            let r_tm := r - m
            if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2
          else 0
        else 0) = computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m := rfl
      rw [hwf_eq, ite_eq_left h]

private theorem checkTag31Direct_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {G : BAGram} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14)
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : checkTag31Direct b_lo j_lo t_lo W_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList)
      r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo bs js ts = true) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold checkTag31Direct at h; dsimp only at h
  simp only [nadd_eq, nsub_eq, nmul_eq, nlt_eq, ambLbFast_eq] at h
  have hbs : bs ≤ B2b - hb_lo := by
    cases hc : Nat.ble bs (B2b - hb_lo)
    · rw [hc] at h; simp only [Bool.not_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hjs : js ≤ B2j - hj_lo := by
    cases hc : Nat.ble js (B2j - hj_lo)
    · rw [Nat.ble_eq.mpr hbs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  have hts : ts ≤ B2t - ht_lo := by
    cases hc : Nat.ble ts (B2t - ht_lo)
    · rw [Nat.ble_eq.mpr hbs, Nat.ble_eq.mpr hjs, hc] at h; simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true] at h; cases h
    · exact Nat.le_of_ble_eq_true hc
  rw [Nat.ble_eq.mpr hbs, Nat.ble_eq.mpr hjs, Nat.ble_eq.mpr hts] at h; simp only [Bool.not_true, Bool.cond_false] at h
  have ht_lt : ts < 8192 := by dsimp [T_MAX24000] at hB2t; omega
  have hj_lt : js < 16384 := by dsimp [J_MAX24000] at hB2j; omega
  have hb_lt : bs < 32768 := by dsimp [B_MAX24000] at hB2b; omega
  refine ⟨packW30 31 ts js bs 0, ?_⟩
  obtain ⟨htg, hft, hfj, hfb, _⟩ := packW30_fields (by decide : 31 < 64) ht_lt hj_lt hb_lt (by decide : 0 < 256)
  unfold checkHStream24kV2; dsimp only; rw [htg]
  simp only [show (31 == 0) = false by decide, show (31 == 40) = false by decide,
    show (31 == 1) = false by decide, show (31 == 41) = false by decide,
    show (31 == 2) = false by decide, show (31 == 42) = false by decide,
    show (31 == 3) = false by decide, show (31 == 43) = false by decide,
    show (31 == 11) = false by decide, show (31 == 31) = true by decide,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hok31 : checkTag31V2 b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t
      s_lo s_hi hb_lo hj_lo ht_lo
      (if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo)
      (packW30 31 ts js bs 0) = true := by
    unfold checkTag31V2; dsimp only; rw [hft, hfj, hfb]
    rw [ite_eq_right (by simp [show ¬ (B2b - hb_lo < bs) by omega, show ¬ (B2j - hj_lo < js) by omega, show ¬ (B2t - ht_lo < ts) by omega])]
    have hrc_le1 := rc_le_getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    have hrc_le4 := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    set rc_v2 := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo
    by_cases hrc : rc_v2 < dim2
    · rw [ite_eq_left hrc]
    · rw [ite_eq_right hrc]
      have hc1 : ¬ (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) := by omega
      simp only [hc1, decide_false, Bool.cond_false] at h
      cases hok : (bif Nat.ble (getRcFast1 card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts) then true else
          bif decide (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2) then true else
          Nat.ble (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo - dim2 + 1) (ambLbFast24k bs js ts))
      · rw [hok] at h; simp at h
      · rw [hok] at h; simp only [Bool.not_true, Bool.cond_false] at h
        have hlb := okCnt_sound hrc_le1 hrc_le4 hrc hok
        rw [ite_eq_right (by omega)]
        have hrem_eq : (bif Nat.ble (4 * r) s_hi then 0 else 4 * r - s_hi) = (if 4 * r ≤ s_hi then 0 else 4 * r - s_hi) := by
          cases hb : Nat.ble (4 * r) s_hi
          · simp [show ¬ (4 * r ≤ s_hi) from ble_false_not_le hb]
          · simp [Nat.le_of_ble_eq_true hb]
        rw [hrem_eq] at h
        set rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
        cases hrem0 : Nat.beq rem_s 0
        · rw [hrem0] at h; simp only [Bool.cond_false, Bool.not_eq_true'] at h
          have hpos : 0 < rem_s := Nat.pos_of_ne_zero (beq_false_ne hrem0)
          have hcf := canFitN24k_false_of_fast hsz h
          simp [hpos, hcf]
        · rw [hrem0] at h; simp at h
  rw [hok31]; rfl

/-! ## Section 4: `BpeOut`, Binary-Tree `unpackBC8`, `checkBC8` & Soundness -/

inductive BpeOut where
  | b2 (x0 x1 : ℕ)
  | b3 (x0 x1 x2 : ℕ)
  | b4 (x0 x1 x2 x3 : ℕ)
  | b5 (x0 x1 x2 x3 x4 : ℕ)
  | b6 (x0 x1 x2 x3 x4 x5 : ℕ)
  | b7 (x0 x1 x2 x3 x4 x5 x6 : ℕ)
  | b8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)

@[inline] def bpePush (bpeLookup : ℕ → BpeOut) (b : ℕ) (acc : List ℕ) : List ℕ :=
  bif Nat.ble b 127 then b :: acc else
  match bpeLookup b with
  | .b2 x0 x1 => x0 :: x1 :: acc
  | .b3 x0 x1 x2 => x0 :: x1 :: x2 :: acc
  | .b4 x0 x1 x2 x3 => x0 :: x1 :: x2 :: x3 :: acc
  | .b5 x0 x1 x2 x3 x4 => x0 :: x1 :: x2 :: x3 :: x4 :: acc
  | .b6 x0 x1 x2 x3 x4 x5 => x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: acc
  | .b7 x0 x1 x2 x3 x4 x5 x6 => x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: acc
  | .b8 x0 x1 x2 x3 x4 x5 x6 x7 => x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: acc

def u64 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  let lo := Nat.mod n 4294967296; let hi := Nat.div n 4294967296
  let a0 := Nat.mod lo 65536; let a1 := Nat.div lo 65536
  let a2 := Nat.mod hi 65536; let a3 := Nat.div hi 65536
  bpePush bpeLookup (Nat.mod a0 256) (bpePush bpeLookup (Nat.div a0 256)
    (bpePush bpeLookup (Nat.mod a1 256) (bpePush bpeLookup (Nat.div a1 256)
      (bpePush bpeLookup (Nat.mod a2 256) (bpePush bpeLookup (Nat.div a2 256)
        (bpePush bpeLookup (Nat.mod a3 256) (bpePush bpeLookup (Nat.div a3 256) acc)))))))

def u128 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  u64 bpeLookup (Nat.div n 18446744073709551616) (u64 bpeLookup (Nat.mod n 18446744073709551616) acc)

def u256 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  u128 bpeLookup (Nat.div n 340282366920938463463374607431768211456)
                 (u128 bpeLookup (Nat.mod n 340282366920938463463374607431768211456) acc)

def u512 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  u256 bpeLookup (Nat.div n 115792089237316195423570985008687907853269984665640564039457584007913129639936)
                 (u256 bpeLookup (Nat.mod n 115792089237316195423570985008687907853269984665640564039457584007913129639936) acc)

def u1024 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  let P512 : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096
  u512 bpeLookup (Nat.div n P512) (u512 bpeLookup (Nat.mod n P512) acc)

def unpack2048 (bpeLookup : ℕ → BpeOut) (n : ℕ) (acc : List ℕ) : List ℕ :=
  let P1024 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
  u1024 bpeLookup (Nat.div n P1024) (u1024 bpeLookup (Nat.mod n P1024) acc)

def unpackBC8 (bpeLookup : ℕ → BpeOut) : List ℕ → List ℕ
  | [] => []
  | c :: rest => unpack2048 bpeLookup c (unpackBC8 bpeLookup rest)

def lb4F : ℕ → ℕ | 0 => 5 | 1 => 1 | 2 => 0 | _ => 31
def fk4F : ℕ → ℕ × ℕ | 0 => (2, 2) | 1 => (0, 2) | 2 => (1, 2) | _ => (2, 3)

def linTrimJ1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_hi hj_lo ht_hi s_lo k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    bif !(Nat.ble 1 wG0.2.1) then hj_lo else
    let rhs := Nat.mul s_lo (Nat.mul 19200000000000000 MA_u)
    let bv := Nat.mul 4 (Nat.add (Nat.mul wG0.1 hb_hi) (Nat.mul wG0.2.2 ht_hi))
    bif nlt bv rhs then nmax hj_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul 4 wG0.2.1)) 1) else hj_lo
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk; let a4 := Nat.mul 4 (a.get kk)
    bif !(Nat.ble 1 sc.2.1) then hj_lo else bif !(Nat.ble 1 a4) then hj_lo else
    let rhs := Nat.mul 1000000000 s_lo
    let bv := Nat.mul a4 (Nat.add (Nat.mul sc.1 hb_hi) (Nat.mul sc.2.2 ht_hi))
    bif nlt bv rhs then nmax hj_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul a4 sc.2.1)) 1) else hj_lo

def linTrimB1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_lo hj_hi ht_hi s_lo k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    bif !(Nat.ble 1 wG0.1) then hb_lo else
    let rhs := Nat.mul s_lo (Nat.mul 19200000000000000 MA_u)
    let bv := Nat.mul 4 (Nat.add (Nat.mul wG0.2.1 hj_hi) (Nat.mul wG0.2.2 ht_hi))
    bif nlt bv rhs then nmax hb_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul 4 wG0.1)) 1) else hb_lo
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk; let a4 := Nat.mul 4 (a.get kk)
    bif !(Nat.ble 1 sc.1) then hb_lo else bif !(Nat.ble 1 a4) then hb_lo else
    let rhs := Nat.mul 1000000000 s_lo
    let bv := Nat.mul a4 (Nat.add (Nat.mul sc.2.1 hj_hi) (Nat.mul sc.2.2 ht_hi))
    bif nlt bv rhs then nmax hb_lo (Nat.add (Nat.div (Nat.sub (Nat.sub rhs bv) 1) (Nat.mul a4 sc.1)) 1) else hb_lo

def linTrimS1 (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (MA_u hb_hi hj_hi ht_hi s_hi k : ℕ) : ℕ :=
  match Nat.beq k 0 with
  | true =>
    nmin s_hi (Nat.add (Nat.div (Nat.mul 4 (Nat.add (Nat.add (Nat.mul wG0.1 hb_hi) (Nat.mul wG0.2.1 hj_hi)) (Nat.mul wG0.2.2 ht_hi))) (Nat.mul 19200000000000000 MA_u)) 1)
  | false =>
    let kk := Nat.sub k 1; let sc := slopeCoeffsF kk
    nmin s_hi (Nat.add (Nat.div (Nat.mul (Nat.mul 4 (a.get kk)) (Nat.add (Nat.add (Nat.mul sc.1 hb_hi) (Nat.mul sc.2.1 hj_hi)) (Nat.mul sc.2.2 ht_hi))) 1000000000) 1)

def readOffBC8 (span : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b0 :: rest =>
    bif Nat.ble span 32 then some (b0, rest)
    else bif nlt b0 32 then some (Nat.div (Nat.mul span b0) 32, rest)
    else bif nlt b0 127 then
      match rest with
      | [] => none
      | b1 :: r2 => some (Nat.add (Nat.mul (Nat.sub b0 32) 128) b1, r2)
    else
      match rest with
      | b1 :: b2 :: b3 :: r4 => some (Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3, r4)
      | _ => none

def bc8LeafExt (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  match rest with
  | [] => none
  | sub :: rest' =>
    bif Nat.beq sub 0 then
      match rest' with
      | i1 :: i2 :: r2 =>
        let idx := Nat.add (Nat.mul i1 128) i2
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        let ti := Nat.div idx 13; let ji := Nat.mod idx 13; let ts := Nat.div (Nat.mul rt ti) 10
        bif nlt rj (Nat.mul 3 ts) then none else
        let js := Nat.add (Nat.mul 3 ts) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 ts)) ji) 12)
        let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi 255
        let bs := bif Nat.ble wf1 (Nat.add (Nat.mul 5 js) (Nat.mul 9 ts)) then Nat.add rb 1 else nmin rb (Nat.sub (Nat.sub (Nat.sub wf1 1) (Nat.mul 5 js)) (Nat.mul 9 ts))
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts 255 then some r2 else none
      | _ => none
    else bif Nat.beq sub 1 then
      match rest' with
      | s1 :: s2 :: r2 =>
        let shi := Nat.add (Nat.mul s1 128) s2
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.div (Nat.mul rb shi) 256) (Nat.div (Nat.mul rj shi) 256) (Nat.div (Nat.mul rt shi) 256) 255 then some r2 else none
      | _ => none
    else bif Nat.beq sub 2 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: m1 :: m2 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3; let m := Nat.add (Nat.mul m1 128) m2
        bif checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts m then some r2 else none
      | _ => none
    else bif Nat.beq sub 3 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        bif checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs js ts then some r2 else none
      | _ => none
    else bif Nat.beq sub 4 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: r2 =>
        let ts := Nat.add (Nat.mul t1 128) t2; let js := Nat.add (Nat.mul j1 128) j2
        let bs := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        bif checkTag31Direct b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo bs js ts then some r2 else none
      | _ => none
    else bif Nat.beq sub 5 then
      match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [13] with
      | some [] => some rest'
      | _ => none
    else bif Nat.beq sub 6 then
      match rest' with
      | k :: r2 =>
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [Nat.add 14 k] with
        | some [] => some r2
        | _ => none
      | _ => none
    else bif Nat.beq sub 7 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: l1f1 :: l2f2 :: r2 =>
        let t_cut := Nat.add (Nat.mul t1 128) t2; let j_cut := Nat.add (Nat.mul j1 128) j2
        let b_cut := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        let lb1 := Nat.div l1f1 4; let fk1 := Nat.mod l1f1 4
        let lb2 := Nat.div l2f2 4; let fk2 := Nat.mod l2f2 4
        bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
      | _ => none
    else bif Nat.beq sub 8 then
      match rest' with
      | t1 :: t2 :: j1 :: j2 :: b1 :: b2 :: b3 :: l1f1 :: m1 :: m2 :: r2 =>
        let t_cut := Nat.add (Nat.mul t1 128) t2; let j_cut := Nat.add (Nat.mul j1 128) j2
        let b_cut := Nat.add (Nat.add (Nat.mul b1 16384) (Nat.mul b2 128)) b3
        let lb1 := Nat.div l1f1 4; let fk1 := Nat.mod l1f1 4; let m := Nat.add (Nat.mul m1 128) m2
        bif checkTag35Direct MA_u ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m then some r2 else none
      | _ => none
    else none

private theorem bc8LeafExt_to_V2 {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {G : BAGram} {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ}
    (hsz : alpha_N.size = 14) (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ}
    {rest out : List ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : bc8LeafExt b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
      (Alpha14.ofList alpha_N.toList)
      (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest = some out) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold bc8LeafExt at h
  rcases rest with _ | ⟨sub, rest'⟩
  · simp at h
  · dsimp only at h
    cases h0 : Nat.beq sub 0
    · rw [h0] at h; simp only [Bool.cond_false] at h
      cases h1 : Nat.beq sub 1
      · rw [h1] at h; simp only [Bool.cond_false] at h
        cases h2 : Nat.beq sub 2
        · rw [h2] at h; simp only [Bool.cond_false] at h
          cases h3 : Nat.beq sub 3
          · rw [h3] at h; simp only [Bool.cond_false] at h
            cases h4 : Nat.beq sub 4
            · rw [h4] at h; simp only [Bool.cond_false] at h
              cases h5 : Nat.beq sub 5
              · rw [h5] at h; simp only [Bool.cond_false] at h
                cases h6 : Nat.beq sub 6
                · rw [h6] at h; simp only [Bool.cond_false] at h
                  cases h7 : Nat.beq sub 7
                  · rw [h7] at h; simp only [Bool.cond_false] at h
                    cases h8 : Nat.beq sub 8
                    · rw [h8] at h; simp at h
                    · rw [h8] at h; simp only [Bool.cond_true] at h
                      rcases rest' with _ | ⟨t1, _ | ⟨t2, _ | ⟨j1, _ | ⟨j2, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨l1f1, _ | ⟨m1, _ | ⟨m2, r2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
                      cases hc : checkTag35Direct MA_u _ r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _
                      · rw [hc] at h; simp at h
                      · exact checkTag35Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
                  · rw [h7] at h; simp only [Bool.cond_true] at h
                    rcases rest' with _ | ⟨t1, _ | ⟨t2, _ | ⟨j1, _ | ⟨j2, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨l1f1, _ | ⟨l2f2, r2⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
                    cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
                    · rw [hc] at h; simp at h
                    · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
                · rw [h6] at h; simp only [Bool.cond_true] at h
                  rcases rest' with _ | ⟨k, r2⟩ <;> simp at h
                  cases hc : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
                      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [14 + k] with
                  | none => rw [hc] at h; simp at h
                  | some l => cases l with | nil => exact ⟨14 + k, hc⟩ | cons _ _ => rw [hc] at h; simp at h
              · rw [h5] at h; simp only [Bool.cond_true] at h
                cases hc : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
                    s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [13] with
                | none => rw [hc] at h; simp at h
                | some l => cases l with | nil => exact ⟨13, hc⟩ | cons _ _ => rw [hc] at h; simp at h
            · rw [h4] at h; simp only [Bool.cond_true] at h
              rcases rest' with _ | ⟨t1, _ | ⟨t2, _ | ⟨j1, _ | ⟨j2, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r2⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
              cases hc : checkTag31Direct b_lo j_lo t_lo W_lo MA_u ex_num wG0 _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo _ _ _
              · rw [hc] at h; simp at h
              · exact checkTag31Direct_to_V2 hsz hB2b hB2j hB2t hc
          · rw [h3] at h; simp only [Bool.cond_true] at h
            rcases rest' with _ | ⟨t1, _ | ⟨t2, _ | ⟨j1, _ | ⟨j2, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r2⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
            cases hc : checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _
            · rw [hc] at h; simp at h
            · exact checkTag30Direct_to_V2 hB2b hB2j hB2t hc
        · rw [h2] at h; simp only [Bool.cond_true] at h
          rcases rest' with _ | ⟨t1, _ | ⟨t2, _ | ⟨j1, _ | ⟨j2, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨m1, _ | ⟨m2, r2⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
          cases hc : checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _
          · rw [hc] at h; simp at h
          · exact checkTag32Direct_to_V2 hB2b hB2j hB2t hc
      · rw [h1] at h; simp only [Bool.cond_true] at h
        rcases rest' with _ | ⟨s1, _ | ⟨s2, r2⟩⟩ <;> simp at h
        cases hc : checkTag32Direct MA_u W_r_need r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ 255
        · rw [hc] at h; simp at h
        · exact checkTag32Direct_to_V2 hB2b hB2j hB2t hc
    · rw [h0] at h; simp only [Bool.cond_true] at h
      rcases rest' with _ | ⟨i1, _ | ⟨i2, r2⟩⟩ <;> simp at h
      exact checkTag32Direct_to_V2 hB2b hB2j hB2t h.2.1

def bc8LeafHigh (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 80 then
    bif !(Nat.ble 1 s_lo) then none else
    bif canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi s_lo r (Nat.sub op 64) then some rest else none
  else bif nlt op 112 then
    bif checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (t34Top32 (Nat.sub op 80)) then some rest else none
  else bif Nat.ble op 118 then
    bif Nat.beq op 112 then
      match rest with
      | b1 :: b2 :: r2 =>
        bif checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.add (Nat.mul b1 128) b2) then some r2 else none
      | _ => none
    else bif Nat.ble op 114 then
      match rest with
      | b1 :: r2 =>
        let shi := Nat.add (Nat.mul (Nat.sub op 113) 128) b1
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        bif checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi (Nat.div (Nat.mul rb shi) 256) (Nat.div (Nat.mul rj shi) 256) (Nat.div (Nat.mul rt shi) 256) then some r2 else none
      | _ => none
    else
      match rest with
      | b1 :: b2 :: r2 =>
        let (fk1, fk2) := fk4F (Nat.sub op 115)
        let pi := Nat.div b1 8
        let q5 := Nat.add (Nat.mul (Nat.mod b1 8) 4) (Nat.div b2 16)
        let lb1 := lb4F (Nat.mod (Nat.div b2 4) 4)
        let lb2 := lb4F (Nat.mod b2 4)
        let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
        let (pt, pj) := p16Pair pi
        let t_cut := Nat.div (Nat.mul rt pt) 10
        let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
        let b_cut := Nat.div (Nat.mul rb (Nat.mul q5 8)) 256
        bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
      | _ => none
  else bif Nat.beq op 119 then
    match rest with
    | b1 :: b2 :: r2 =>
      let pi := Nat.div b1 4; let (fk1, fk2) := fk4F (Nat.mod b1 4)
      let lb1 := lb4F (Nat.div b2 4); let lb2 := lb4F (Nat.mod b2 4)
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut rb lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 120 then
    match rest with
    | b1 :: b2 :: lb1 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let q5 := Nat.div b2 4; let fk2 := Nat.mod b2 4
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let b_cut := Nat.div (Nat.mul rb (Nat.mul q5 8)) 256
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 124 then
    match rest with
    | b1 :: bv1 :: bv2 :: l1f2 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let bv := Nat.add (Nat.mul bv1 128) bv2
      let lb1 := Nat.div l1f2 4; let fk2 := Nat.mod l1f2 4
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let b_cut := Nat.div (Nat.mul rb bv) 256
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 125 then
    match rest with
    | b1 :: bv1 :: bv2 :: bv3 :: l1f2 :: lb2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4
      let b_cut := Nat.add (Nat.add (Nat.mul bv1 16384) (Nat.mul bv2 128)) bv3
      let lb1 := Nat.div l1f2 4; let fk2 := Nat.mod l1f2 4
      let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      bif checkTag39Direct W_lo MA_u G ft r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 lb2 fk2 then some r2 else none
    | _ => none
  else bif Nat.beq op 126 then
    match rest with
    | b1 :: lb1 :: m1 :: m2 :: r2 =>
      let pi := Nat.div b1 4; let fk1 := Nat.mod b1 4; let m := Nat.add (Nat.mul m1 128) m2
      let rb := Nat.sub B2b hb_lo; let rj := Nat.sub B2j hj_lo; let rt := Nat.sub B2t ht_lo
      let (pt, pj) := p16Pair pi
      let t_cut := Nat.div (Nat.mul rt pt) 10
      let j_cut := Nat.add (Nat.mul 3 t_cut) (Nat.div (Nat.mul (Nat.sub rj (Nat.mul 3 t_cut)) pj) 12)
      let wf1 := computeWf1Fast W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m
      let b_cut := bif Nat.ble wf1 (Nat.add (Nat.mul 5 j_cut) (Nat.mul 9 t_cut)) then Nat.add rb 1 else nmin rb (Nat.sub (Nat.sub (Nat.sub wf1 1) (Nat.mul 5 j_cut)) (Nat.mul 9 t_cut))
      bif checkTag35Direct MA_u ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi t_cut j_cut b_cut lb1 fk1 m then some r2 else none
    | _ => none
  else bif Nat.beq op 127 then
    bc8LeafExt b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest
  else none

private theorem bc8LeafHigh_to_V2 {t34Top32 : ℕ → ℕ} {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ}
    {G : BAGram} {wG0 : ℕ × ℕ × ℕ} {alpha_N : Array ℕ}
    (hsz : alpha_N.size = 14) (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    {r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ}
    {rest out : List ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (h : bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
      (Alpha14.ofList alpha_N.toList)
      (mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList))
      r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest = some out) :
    ∃ w, checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
      s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] := by
  unfold bc8LeafHigh at h
  cases h80 : nlt op 80
  · rw [h80] at h; simp only [Bool.cond_false] at h
    cases h112 : nlt op 112
    · rw [h112] at h; simp only [Bool.cond_false] at h
      cases h118 : Nat.ble op 118
      · rw [h118] at h; simp only [Bool.cond_false] at h
        cases h119 : Nat.beq op 119
        · rw [h119] at h; simp only [Bool.cond_false] at h
          cases h120 : Nat.beq op 120
          · rw [h120] at h; simp only [Bool.cond_false] at h
            cases h124 : Nat.beq op 124
            · rw [h124] at h; simp only [Bool.cond_false] at h
              cases h125 : Nat.beq op 125
              · rw [h125] at h; simp only [Bool.cond_false] at h
                cases h126 : Nat.beq op 126
                · rw [h126] at h; simp only [Bool.cond_false] at h
                  cases h127 : Nat.beq op 127
                  · rw [h127] at h; simp at h
                  · rw [h127] at h; simp only [Bool.cond_true] at h
                    exact bc8LeafExt_to_V2 hsz hak_pos hB2b hB2j hB2t h
                · rw [h126] at h; simp only [Bool.cond_true] at h
                  rcases rest with _ | ⟨b1, _ | ⟨lb1, _ | ⟨m1, _ | ⟨m2, r2⟩⟩⟩⟩ <;> simp at h
                  cases hc : checkTag35Direct MA_u _ r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _
                  · rw [hc] at h; simp at h
                  · exact checkTag35Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
              · rw [h125] at h; simp only [Bool.cond_true] at h
                rcases rest with _ | ⟨b1, _ | ⟨bv1, _ | ⟨bv2, _ | ⟨bv3, _ | ⟨l1f2, _ | ⟨lb2, r2⟩⟩⟩⟩⟩⟩ <;> simp at h
                cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
                · rw [hc] at h; simp at h
                · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
            · rw [h124] at h; simp only [Bool.cond_true] at h
              rcases rest with _ | ⟨b1, _ | ⟨bv1, _ | ⟨bv2, _ | ⟨l1f2, _ | ⟨lb2, r2⟩⟩⟩⟩⟩ <;> simp at h
              cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
              · rw [hc] at h; simp at h
              · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
          · rw [h120] at h; simp only [Bool.cond_true] at h
            rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨lb1, _ | ⟨lb2, r2⟩⟩⟩⟩ <;> simp at h
            cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
            · rw [hc] at h; simp at h
            · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
        · rw [h119] at h; simp only [Bool.cond_true] at h
          rcases rest with _ | ⟨b1, _ | ⟨b2, r2⟩⟩ <;> simp at h
          cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
          · rw [hc] at h; simp at h
          · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
      · rw [h118] at h; simp only [Bool.cond_true] at h
        cases h112e : Nat.beq op 112
        · rw [h112e] at h; simp only [Bool.cond_false] at h
          cases h114 : Nat.ble op 114
          · rw [h114] at h; simp only [Bool.cond_false] at h
            rcases rest with _ | ⟨b1, _ | ⟨b2, r2⟩⟩ <;> simp at h
            cases hc : checkTag39Direct W_lo MA_u G _ r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _ _ _ _ _
            · rw [hc] at h; simp at h
            · exact checkTag39Direct_to_V2 hsz hak_pos hB2b hB2j hB2t hc
          · rw [h114] at h; simp only [Bool.cond_true] at h
            rcases rest with _ | ⟨b1, r2⟩ <;> simp at h
            cases hc : checkTag30Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _ _ _
            · rw [hc] at h; simp at h
            · exact checkTag30Direct_to_V2 hB2b hB2j hB2t hc
        · rw [h112e] at h; simp only [Bool.cond_true] at h
          rcases rest with _ | ⟨b1, _ | ⟨b2, r2⟩⟩ <;> simp at h
          cases hc : checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _
          · rw [hc] at h; simp at h
          · obtain ⟨bs, js, ts, h30⟩ := checkTag34Direct_to_30 hc
            exact checkTag30Direct_to_V2 hB2b hB2j hB2t h30
    · rw [h112] at h; simp only [Bool.cond_true] at h
      cases hc : checkTag34Direct W_lo MA_u G r dim2 card2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi _
      · rw [hc] at h; simp at h
      · obtain ⟨bs, js, ts, h30⟩ := checkTag34Direct_to_30 hc
        exact checkTag30Direct_to_V2 hB2b hB2j hB2t h30
  · rw [h80] at h; simp only [Bool.cond_true] at h
    cases hs1 : Nat.ble 1 s_lo
    · rw [hs1] at h; simp at h
    · rw [hs1] at h; simp only [Bool.not_true, Bool.cond_false, nsub_eq] at h
      cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 (Alpha14.ofList alpha_N.toList) hb_hi hj_hi ht_hi s_lo r (op - 64)
      · rw [hcf] at h; simp at h
      · have hspos : 0 < s_lo := Nat.le_of_ble_eq_true hs1
        have hcf24 := canFitN24k_false_of_kill1 hsz hcf
        refine ⟨11, ?_⟩
        unfold checkHStream24kV2; dsimp only
        simp [hspos, hcf24]

abbrev BC8RecFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)

def checkBC8_sp (recCall : BC8RecFn) (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif Nat.beq op 121 then
    match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
    | none => none
    | some (off, r1) =>
      let bm := Nat.add hb_lo off
      bif !(nlt bm hb_hi) then none else
      match recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1 with
      | none => none
      | some r2 => recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2
  else bif Nat.beq op 122 then
    match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
    | none => none
    | some (off, r1) =>
      let jm := Nat.add hj_lo off
      bif !(nlt jm hj_hi) then none else
      match recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1 with
      | none => none
      | some r2 => recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r2
  else
    match readOffBC8 (Nat.sub ht_hi ht_lo) rest with
    | none => none
    | some (off, r1) =>
      let tm := Nat.add ht_lo off
      bif !(nlt tm ht_hi) then none else
      match recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1 with
      | none => none
      | some r2 => recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi (Nat.add tm 1) ht_hi r2

def checkBC8_trim (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r : ℕ) (recCall : BC8RecFn) (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ)
    (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 32 then
    let k := Nat.sub op 16
    let jmin := linTrimJ1 wG0 a MA_u hb_hi hj_lo ht_hi s_lo k
    bif !(Nat.ble 1 s_lo) then none else bif !(nlt hj_lo jmin) then none else bif !(Nat.ble jmin hj_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi (Nat.sub jmin 1) ht_hi s_lo r k) then none else
    recCall s_lo s_hi hb_lo hb_hi jmin hj_hi ht_lo ht_hi rest
  else bif nlt op 48 then
    let k := Nat.sub op 32
    let sm := linTrimS1 wG0 a MA_u hb_hi hj_hi ht_hi s_hi k
    bif !(nlt s_lo sm) then none else bif !(nlt sm s_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi sm r k) then none else
    recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest
  else
    let k := Nat.sub op 48
    let bmin := linTrimB1 wG0 a MA_u hb_lo hj_hi ht_hi s_lo k
    bif !(Nat.ble 1 s_lo) then none else bif !(nlt hb_lo bmin) then none else bif !(Nat.ble bmin hb_hi) then none else
    bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a (Nat.sub bmin 1) hj_hi ht_hi s_lo r k) then none else
    recCall s_lo s_hi bmin hb_hi hj_lo hj_hi ht_lo ht_hi rest

def checkBC8_lo0 (dim2 card2 B2b B2j B2t : ℕ) (recCall : BC8RecFn)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ) (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 4 then
    bif nlt op 2 then
      bif Nat.beq op 0 then
        let sm := Nat.div (Nat.add s_lo s_hi) 2
        bif !(nlt s_lo sm) then none else bif !(nlt sm s_hi) then none else
        match recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1
      else
        let bm := Nat.div (Nat.add hb_lo hb_hi) 2
        bif !(Nat.ble hb_lo bm) then none else bif !(nlt bm hb_hi) then none else
        match recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r1
    else
      bif Nat.beq op 2 then
        let jm := Nat.div (Nat.add hj_lo hj_hi) 2
        bif !(Nat.ble hj_lo jm) then none else bif !(nlt jm hj_hi) then none else
        match recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi rest with
        | none => none
        | some r1 => recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r1
      else
        let tm := Nat.div (Nat.add ht_lo ht_hi) 2
        bif !(Nat.ble ht_lo tm) then none else bif !(nlt tm ht_hi) then none else
        match recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest with
        | none => none
        | some r1 => recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi (Nat.add tm 1) ht_hi r1
  else
    bif nlt op 6 then
      bif Nat.beq op 4 then
        let bgeo := bif nlt ht_hi hj_lo then Nat.div (Nat.add (Nat.sub hj_lo ht_hi) 1) 2 else 0
        bif !(nlt hb_lo bgeo) then none else bif !(Nat.ble bgeo hb_hi) then none else
        recCall s_lo s_hi bgeo hb_hi hj_lo hj_hi ht_lo ht_hi rest
      else
        let tm := Nat.div hj_hi 3
        bif !(Nat.ble ht_lo tm) then none else bif !(nlt tm ht_hi) then none else
        recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest
    else
      bif Nat.beq op 6 then
        bif nlt hj_hi (Nat.mul 3 ht_lo) then some rest else
        bif nlt (Nat.add (Nat.mul 2 hb_hi) ht_hi) hj_lo then some rest else
        bif nlt hb_hi hb_lo then some rest else bif nlt hj_hi hj_lo then some rest else bif nlt ht_hi ht_lo then some rest else none
      else
        bif nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo) dim2 then some rest else none

def checkBC8_lo8 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r dim2 card2 B2b B2j B2t : ℕ) (recCall : BC8RecFn)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ) (rest : List ℕ) : Option (List ℕ) :=
  bif nlt op 12 then
    bif nlt op 10 then
      bif Nat.beq op 8 then
        bif !(Nat.beq s_lo 0) then none else bif !(nlt 1 s_hi) then none else
        match Nat.beq hj_lo 0 with
        | true =>
          match recCall 0 1 0 B2b 0 B2j 0 B2t rest with
          | none => none
          | some r1 => recCall 1 s_hi (nmax 1 hb_lo) hb_hi (nmax 2 hj_lo) hj_hi ht_lo ht_hi r1
        | false =>
          match recCall 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
          | none => none
          | some r1 => recCall 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1
      else
        match readOffBC8 (Nat.sub (Nat.sub s_hi s_lo) 1) rest with
        | none => none
        | some (off, r1) =>
          let sm := Nat.add (Nat.add s_lo 1) off
          bif !(nlt sm s_hi) then none else
          match recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 with
          | none => none
          | some r2 => recCall sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2
    else
      bif Nat.beq op 10 then
        match readOffBC8 (Nat.sub ht_hi ht_lo) rest with
        | none => none
        | some (off, r1) =>
          let tm := Nat.add ht_lo off
          bif !(nlt tm ht_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo (Nat.add tm 1)) dim2) then none else
          recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1
      else
        match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
        | none => none
        | some (off, r1) =>
          let jm := Nat.add hj_lo off
          bif !(nlt jm hj_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo hb_lo (Nat.add jm 1) ht_lo) dim2) then none else
          recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1
  else
    bif nlt op 14 then
      bif Nat.beq op 12 then
        match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
        | none => none
        | some (off, r1) =>
          let bm := Nat.add hb_lo off
          bif !(nlt bm hb_hi) then none else bif !(nlt (getRcFast card2 B2b B2j B2t s_lo (Nat.add bm 1) hj_lo ht_lo) dim2) then none else
          recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1
      else
        match readOffBC8 (Nat.sub (Nat.sub s_hi s_lo) 1) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let sm := Nat.add (Nat.add s_lo 1) off
            bif !(nlt sm s_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi hj_hi ht_hi sm r ck) then none else
            recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2
    else
      bif Nat.beq op 14 then
        match readOffBC8 (Nat.sub hj_hi hj_lo) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let jm := Nat.add hj_lo off
            bif !(Nat.ble 1 s_lo) then none else bif !(nlt jm hj_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a hb_hi jm ht_hi s_lo r ck) then none else
            recCall s_lo s_hi hb_lo hb_hi (Nat.add jm 1) hj_hi ht_lo ht_hi r2
      else
        match readOffBC8 (Nat.sub hb_hi hb_lo) rest with
        | none => none
        | some (off, r1) =>
          match r1 with
          | [] => none
          | ck :: r2 =>
            let bm := Nat.add hb_lo off
            bif !(Nat.ble 1 s_lo) then none else bif !(nlt bm hb_hi) then none else
            bif !(canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a bm hj_hi ht_hi s_lo r ck) then none else
            recCall s_lo s_hi (Nat.add bm 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2

/-- Fast flat-list bytecode verifier (`checkBC8`). -/
def checkBC8 (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _, [] => none
  | fuel + 1, s_lo, s_hi, hb_lo, hb_hi, hj_lo, hj_hi, ht_lo, ht_hi, op :: rest =>
    bif Nat.ble 64 op then
      bif Nat.ble op 120 then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
      else bif Nat.ble 124 op then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
      else checkBC8_sp (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else bif Nat.ble 16 op then
      checkBC8_trim b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else bif nlt op 8 then
      checkBC8_lo0 dim2 card2 B2b B2j B2t (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
    else
      checkBC8_lo8 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r dim2 card2 B2b B2j B2t (checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need fuel) s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest

private theorem checkBC8_sp_sound {M S hb hj ht B2t : ℕ} {recCall : BC8RecFn}
    (ih : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out,
      recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs = some out →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ} {rest out : List ℕ}
    (hchk : checkBC8_sp recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest = some out)
    (hs_lo : s_lo * M ≤ S) (hs_hi : S ≤ s_hi * M)
    (hhb_lo : hb_lo ≤ hb) (hhb_hi : hb ≤ hb_hi)
    (hhj_lo : hj_lo ≤ hj) (hhj_hi : hj ≤ hj_hi)
    (hht_lo : ht_lo ≤ ht) (hht_hi : ht ≤ ht_hi) (hht_hi_B2 : ht_hi ≤ B2t) : False := by
  unfold checkBC8_sp at hchk; simp only [nadd_eq, nsub_eq] at hchk
  cases h121 : Nat.beq op 121
  · rw [h121] at hchk; simp only [Bool.cond_false] at hchk
    cases h122 : Nat.beq op 122
    · rw [h122] at hchk; simp only [Bool.cond_false] at hchk
      cases ho : readOffBC8 (ht_hi - ht_lo) rest with
      | none => rw [ho] at hchk; cases hchk
      | some p =>
        obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
        set tm := ht_lo + off
        by_cases htm : tm < ht_hi
        · simp only [htm, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1 with
          | none => rw [hl] at hchk; cases hchk
          | some r2 =>
            rw [hl] at hchk
            by_cases hle : ht ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1 r2 hl hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi r2 out hchk hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · simp [htm] at hchk
    · rw [h122] at hchk; simp only [Bool.cond_true] at hchk
      cases ho : readOffBC8 (hj_hi - hj_lo) rest with
      | none => rw [ho] at hchk; cases hchk
      | some p =>
        obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
        set jm := hj_lo + off
        by_cases hjm : jm < hj_hi
        · simp only [hjm, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1 with
          | none => rw [hl] at hchk; cases hchk
          | some r2 =>
            rw [hl] at hchk
            by_cases hle : hj ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1 r2 hl hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi r2 out hchk hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · simp [hjm] at hchk
  · rw [h121] at hchk; simp only [Bool.cond_true] at hchk
    cases ho : readOffBC8 (hb_hi - hb_lo) rest with
    | none => rw [ho] at hchk; cases hchk
    | some p =>
      obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
      set bm := hb_lo + off
      by_cases hbm : bm < hb_hi
      · simp only [hbm, decide_true, Bool.not_true, Bool.cond_false] at hchk
        cases hl : recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1 with
        | none => rw [hl] at hchk; cases hchk
        | some r2 =>
          rw [hl] at hchk
          by_cases hle : hb ≤ bm
          · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1 r2 hl hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2 out hchk hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
      · simp [hbm] at hchk

private theorem checkBC8_trim_sound {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ} {a14 : Alpha14}
    {r M S hb hj ht B2t : ℕ} {recCall : BC8RecFn}
    (ih : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out,
      recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs = some out →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    (hkill_cf : ∀ s_lo hb_hi hj_hi ht_hi ck,
      1 ≤ s_lo → canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi hj_hi ht_hi s_lo r ck = true →
      s_lo * M ≤ S → hb ≤ hb_hi → hj ≤ hj_hi → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ} {rest out : List ℕ}
    (hchk : checkBC8_trim b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 r recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest = some out)
    (hs_lo : s_lo * M ≤ S) (hs_hi : S ≤ s_hi * M)
    (hhb_lo : hb_lo ≤ hb) (hhb_hi : hb ≤ hb_hi)
    (hhj_lo : hj_lo ≤ hj) (hhj_hi : hj ≤ hj_hi)
    (hht_lo : ht_lo ≤ ht) (hht_hi : ht ≤ ht_hi) (hht_hi_B2 : ht_hi ≤ B2t) : False := by
  unfold checkBC8_trim at hchk; simp only [nsub_eq, nlt_eq] at hchk
  by_cases h32 : op < 32
  · simp only [h32, decide_true, Bool.cond_true] at hchk
    set k := op - 16
    set jmin := linTrimJ1 wG0 a14 MA_u hb_hi hj_lo ht_hi s_lo k
    cases hs1 : Nat.ble 1 s_lo
    · rw [hs1] at hchk; simp at hchk
    · rw [hs1] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
      by_cases h1 : hj_lo < jmin ∧ jmin ≤ hj_hi
      · simp only [h1.1, decide_true, Nat.ble_eq.mpr h1.2, Bool.not_true, Bool.cond_false] at hchk
        cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi (jmin - 1) ht_hi s_lo r k
        · rw [hcf] at hchk; simp at hchk
        · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
          by_cases hle : hj ≤ jmin - 1
          · exact hkill_cf s_lo hb_hi (jmin - 1) ht_hi k (Nat.le_of_ble_eq_true hs1) hcf hs_lo hhb_hi hle hht_hi hht_hi_B2
          · exact ih s_lo s_hi hb_lo hb_hi jmin hj_hi ht_lo ht_hi rest out hchk hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
      · by_cases h1a : hj_lo < jmin
        · have hbf : Nat.ble jmin hj_hi = false := by cases hc : Nat.ble jmin hj_hi; rfl; exfalso; exact h1 ⟨h1a, Nat.le_of_ble_eq_true hc⟩
          simp [h1a, hbf] at hchk
        · simp [h1a] at hchk
  · simp only [h32, decide_false, Bool.cond_false] at hchk
    by_cases h48 : op < 48
    · simp only [h48, decide_true, Bool.cond_true] at hchk
      set k := op - 32
      set sm := linTrimS1 wG0 a14 MA_u hb_hi hj_hi ht_hi s_hi k
      by_cases h1 : s_lo < sm ∧ sm < s_hi
      · simp only [h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
        cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi hj_hi ht_hi sm r k
        · rw [hcf] at hchk; simp at hchk
        · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
          by_cases hle : S ≤ sm * M
          · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest out hchk hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · exact hkill_cf sm hb_hi hj_hi ht_hi k (by omega) hcf (by omega) hhb_hi hhj_hi hht_hi hht_hi_B2
      · by_cases h1a : s_lo < sm
        · simp [h1a, show ¬ (sm < s_hi) by omega] at hchk
        · simp [h1a] at hchk
    · simp only [h48, decide_false, Bool.cond_false] at hchk
      set k := op - 48
      set bmin := linTrimB1 wG0 a14 MA_u hb_lo hj_hi ht_hi s_lo k
      cases hs1 : Nat.ble 1 s_lo
      · rw [hs1] at hchk; simp at hchk
      · rw [hs1] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
        by_cases h1 : hb_lo < bmin ∧ bmin ≤ hb_hi
        · simp only [h1.1, decide_true, Nat.ble_eq.mpr h1.2, Bool.not_true, Bool.cond_false] at hchk
          cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 (bmin - 1) hj_hi ht_hi s_lo r k
          · rw [hcf] at hchk; simp at hchk
          · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
            by_cases hle : hb ≤ bmin - 1
            · exact hkill_cf s_lo (bmin - 1) hj_hi ht_hi k (Nat.le_of_ble_eq_true hs1) hcf hs_lo hle hhj_hi hht_hi hht_hi_B2
            · exact ih s_lo s_hi bmin hb_hi hj_lo hj_hi ht_lo ht_hi rest out hchk hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · by_cases h1a : hb_lo < bmin
          · have hbf : Nat.ble bmin hb_hi = false := by cases hc : Nat.ble bmin hb_hi; rfl; exfalso; exact h1 ⟨h1a, Nat.le_of_ble_eq_true hc⟩
            simp [h1a, hbf] at hchk
          · simp [h1a] at hchk

private theorem checkBC8_lo0_sound {dim2 card2 B2b B2j B2t M S hb hj ht : ℕ} {recCall : BC8RecFn}
    (h3tj : 3 * ht ≤ hj) (hj2bt : hj ≤ 2 * hb + ht)
    (ih : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out,
      recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs = some out →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    (hkill_12 : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi,
      getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2 →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ} {rest out : List ℕ}
    (hchk : checkBC8_lo0 dim2 card2 B2b B2j B2t recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest = some out)
    (hs_lo : s_lo * M ≤ S) (hs_hi : S ≤ s_hi * M)
    (hhb_lo : hb_lo ≤ hb) (hhb_hi : hb ≤ hb_hi)
    (hhj_lo : hj_lo ≤ hj) (hhj_hi : hj ≤ hj_hi)
    (hht_lo : ht_lo ≤ ht) (hht_hi : ht ≤ ht_hi) (hht_hi_B2 : ht_hi ≤ B2t) : False := by
  unfold checkBC8_lo0 at hchk; simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq] at hchk
  cases h4 : nlt op 4
  · rw [h4] at hchk; simp only [Bool.cond_false] at hchk
    cases h6 : nlt op 6
    · rw [h6] at hchk; simp only [Bool.cond_false] at hchk
      cases he6 : Nat.beq op 6
      · rw [he6] at hchk; simp only [Bool.cond_false, nlt_eq] at hchk
        by_cases hlt : getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2
        · exact hkill_12 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi hlt hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · simp [hlt] at hchk
      · rw [he6] at hchk; simp only [Bool.cond_true, nlt_eq] at hchk
        simp [show ¬ (hj_hi < 3 * ht_lo) by omega, show ¬ (2 * hb_hi + ht_hi < hj_lo) by omega,
          show ¬ (hb_hi < hb_lo) by omega, show ¬ (hj_hi < hj_lo) by omega, show ¬ (ht_hi < ht_lo) by omega] at hchk
    · rw [h6] at hchk; simp only [Bool.cond_true] at hchk
      cases he4 : Nat.beq op 4
      · rw [he4] at hchk; simp only [Bool.cond_false, nlt_eq] at hchk
        set tm := hj_hi / 3
        by_cases h1 : ht_lo ≤ tm ∧ tm < ht_hi
        · simp only [Nat.ble_eq.mpr h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
          have ht_le : ht ≤ tm := by dsimp [tm]; omega
          exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest out hchk hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo ht_le (by omega)
        · cases hc1 : Nat.ble ht_lo tm
          · rw [hc1] at hchk; simp at hchk
          · have := Nat.le_of_ble_eq_true hc1; rw [hc1] at hchk; simp [show ¬ (tm < ht_hi) by omega] at hchk
      · rw [he4] at hchk; simp only [Bool.cond_true, nlt_eq] at hchk
        set bgeo := bif decide (ht_hi < hj_lo) then (hj_lo - ht_hi + 1) / 2 else 0
        by_cases h1 : hb_lo < bgeo ∧ bgeo ≤ hb_hi
        · simp only [h1.1, decide_true, Nat.ble_eq.mpr h1.2, Bool.not_true, Bool.cond_false] at hchk
          have hbg_le : bgeo ≤ hb := by
            dsimp only [bgeo]; cases hth : decide (ht_hi < hj_lo)
            · simp
            · simp only [Bool.cond_true]; have := of_decide_eq_true hth; omega
          exact ih s_lo s_hi bgeo hb_hi hj_lo hj_hi ht_lo ht_hi rest out hchk hs_lo hs_hi hbg_le hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · by_cases h1a : hb_lo < bgeo
          · have hbf : Nat.ble bgeo hb_hi = false := by cases hc : Nat.ble bgeo hb_hi; rfl; exfalso; exact h1 ⟨h1a, Nat.le_of_ble_eq_true hc⟩
            simp [h1a, hbf] at hchk
          · simp [h1a] at hchk
  · rw [h4] at hchk; simp only [Bool.cond_true] at hchk
    cases h2 : nlt op 2
    · rw [h2] at hchk; simp only [Bool.cond_false] at hchk
      cases he2 : Nat.beq op 2
      · rw [he2] at hchk; simp only [Bool.cond_false, nlt_eq] at hchk
        set tm := (ht_lo + ht_hi) / 2
        by_cases h1 : ht_lo ≤ tm ∧ tm < ht_hi
        · simp only [Nat.ble_eq.mpr h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest with
          | none => rw [hl] at hchk; cases hchk
          | some r1 =>
            rw [hl] at hchk
            by_cases hle : ht ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm rest r1 hl hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi r1 out hchk hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · cases hc1 : Nat.ble ht_lo tm
          · rw [hc1] at hchk; simp at hchk
          · have := Nat.le_of_ble_eq_true hc1; rw [hc1] at hchk; simp [show ¬ (tm < ht_hi) by omega] at hchk
      · rw [he2] at hchk; simp only [Bool.cond_true, nlt_eq] at hchk
        set jm := (hj_lo + hj_hi) / 2
        by_cases h1 : hj_lo ≤ jm ∧ jm < hj_hi
        · simp only [Nat.ble_eq.mpr h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi rest with
          | none => rw [hl] at hchk; cases hchk
          | some r1 =>
            rw [hl] at hchk
            by_cases hle : hj ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi rest r1 hl hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi r1 out hchk hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · cases hc1 : Nat.ble hj_lo jm
          · rw [hc1] at hchk; simp at hchk
          · have := Nat.le_of_ble_eq_true hc1; rw [hc1] at hchk; simp [show ¬ (jm < hj_hi) by omega] at hchk
    · rw [h2] at hchk; simp only [Bool.cond_true] at hchk
      cases he0 : Nat.beq op 0
      · rw [he0] at hchk; simp only [Bool.cond_false, nlt_eq] at hchk
        set bm := (hb_lo + hb_hi) / 2
        by_cases h1 : hb_lo ≤ bm ∧ bm < hb_hi
        · simp only [Nat.ble_eq.mpr h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi rest with
          | none => rw [hl] at hchk; cases hchk
          | some r1 =>
            rw [hl] at hchk
            by_cases hle : hb ≤ bm
            · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi rest r1 hl hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi r1 out hchk hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · cases hc1 : Nat.ble hb_lo bm
          · rw [hc1] at hchk; simp at hchk
          · have := Nat.le_of_ble_eq_true hc1; rw [hc1] at hchk; simp [show ¬ (bm < hb_hi) by omega] at hchk
      · rw [he0] at hchk; simp only [Bool.cond_true, nlt_eq] at hchk
        set sm := (s_lo + s_hi) / 2
        by_cases h1 : s_lo < sm ∧ sm < s_hi
        · simp only [h1.1, h1.2, decide_true, Bool.not_true, Bool.cond_false] at hchk
          cases hl : recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
          | none => rw [hl] at hchk; cases hchk
          | some r1 =>
            rw [hl] at hchk
            by_cases hle : S ≤ sm * M
            · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest r1 hl hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 out hchk (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · by_cases h1a : s_lo < sm
          · simp [h1a, show ¬ (sm < s_hi) by omega] at hchk
          · simp [h1a] at hchk

private theorem checkBC8_lo8_sound {b_lo j_lo t_lo W_lo MA_u ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ} {a14 : Alpha14}
    {r dim2 card2 B2b B2j B2t M S hb hj ht : ℕ} {recCall : BC8RecFn}
    (hhh_B2 : hb ≤ B2b ∧ hj ≤ B2j ∧ ht ≤ B2t)
    (hnoncyl_step : 1 * M ≤ S → 2 ≤ hj ∧ 1 ≤ hb)
    (ih : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out,
      recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs = some out →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    (hkill_cf : ∀ s_lo hb_hi hj_hi ht_hi ck,
      1 ≤ s_lo → canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi hj_hi ht_hi s_lo r ck = true →
      s_lo * M ≤ S → hb ≤ hb_hi → hj ≤ hj_hi → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    (hkill_12 : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi,
      getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2 →
      s_lo * M ≤ S → S ≤ s_hi * M → hb_lo ≤ hb → hb ≤ hb_hi →
      hj_lo ≤ hj → hj ≤ hj_hi → ht_lo ≤ ht → ht ≤ ht_hi → ht_hi ≤ B2t → False)
    {s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op : ℕ} {rest out : List ℕ}
    (hchk : checkBC8_lo8 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 r dim2 card2 B2b B2j B2t recCall s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest = some out)
    (hs_lo : s_lo * M ≤ S) (hs_hi : S ≤ s_hi * M)
    (hhb_lo : hb_lo ≤ hb) (hhb_hi : hb ≤ hb_hi)
    (hhj_lo : hj_lo ≤ hj) (hhj_hi : hj ≤ hj_hi)
    (hht_lo : ht_lo ≤ ht) (hht_hi : ht ≤ ht_hi) (hht_hi_B2 : ht_hi ≤ B2t) : False := by
  unfold checkBC8_lo8 at hchk; simp only [nadd_eq, nsub_eq, nmax_eq] at hchk
  cases h12 : nlt op 12
  · rw [h12] at hchk; simp only [Bool.cond_false] at hchk
    cases h14 : nlt op 14
    · rw [h14] at hchk; simp only [Bool.cond_false] at hchk
      cases he14 : Nat.beq op 14
      · rw [he14] at hchk; simp only [Bool.cond_false] at hchk
        cases ho : readOffBC8 (hb_hi - hb_lo) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk
          cases r1 with | nil => cases hchk | cons ck r2 =>
            dsimp only at hchk; simp only [nlt_eq] at hchk
            set bm := hb_lo + off
            cases hs1 : Nat.ble 1 s_lo
            · rw [hs1] at hchk; simp at hchk
            · rw [hs1] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
              by_cases hbm : bm < hb_hi
              · simp only [hbm, decide_true, Bool.not_true, Bool.cond_false] at hchk
                cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 bm hj_hi ht_hi s_lo r ck
                · rw [hcf] at hchk; simp at hchk
                · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
                  by_cases hle : hb ≤ bm
                  · exact hkill_cf s_lo bm hj_hi ht_hi ck (Nat.le_of_ble_eq_true hs1) hcf hs_lo hle hhj_hi hht_hi hht_hi_B2
                  · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi r2 out hchk hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · simp [hbm] at hchk
      · rw [he14] at hchk; simp only [Bool.cond_true] at hchk
        cases ho : readOffBC8 (hj_hi - hj_lo) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk
          cases r1 with | nil => cases hchk | cons ck r2 =>
            dsimp only at hchk; simp only [nlt_eq] at hchk
            set jm := hj_lo + off
            cases hs1 : Nat.ble 1 s_lo
            · rw [hs1] at hchk; simp at hchk
            · rw [hs1] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
              by_cases hjm : jm < hj_hi
              · simp only [hjm, decide_true, Bool.not_true, Bool.cond_false] at hchk
                cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi jm ht_hi s_lo r ck
                · rw [hcf] at hchk; simp at hchk
                · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
                  by_cases hle : hj ≤ jm
                  · exact hkill_cf s_lo hb_hi jm ht_hi ck (Nat.le_of_ble_eq_true hs1) hcf hs_lo hhb_hi hle hht_hi hht_hi_B2
                  · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi r2 out hchk hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
              · simp [hjm] at hchk
    · rw [h14] at hchk; simp only [Bool.cond_true] at hchk
      cases he12 : Nat.beq op 12
      · rw [he12] at hchk; simp only [Bool.cond_false] at hchk
        cases ho : readOffBC8 (s_hi - s_lo - 1) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk
          cases r1 with | nil => cases hchk | cons ck r2 =>
            dsimp only at hchk; simp only [nlt_eq] at hchk
            set sm := s_lo + 1 + off
            by_cases hsm : sm < s_hi
            · simp only [hsm, decide_true, Bool.not_true, Bool.cond_false] at hchk
              cases hcf : canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi hj_hi ht_hi sm r ck
              · rw [hcf] at hchk; simp at hchk
              · rw [hcf] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
                by_cases hle : S ≤ sm * M
                · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2 out hchk hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact hkill_cf sm hb_hi hj_hi ht_hi ck (by omega) hcf (by omega) hhb_hi hhj_hi hht_hi hht_hi_B2
            · simp [hsm] at hchk
      · rw [he12] at hchk; simp only [Bool.cond_true] at hchk
        cases ho : readOffBC8 (hb_hi - hb_lo) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
          set bm := hb_lo + off
          by_cases hbm : bm < hb_hi
          · simp only [hbm, decide_true, Bool.not_true, Bool.cond_false] at hchk
            by_cases hrc : getRcFast card2 B2b B2j B2t s_lo (bm + 1) hj_lo ht_lo < dim2
            · simp only [hrc, decide_true, Bool.not_true, Bool.cond_false] at hchk
              by_cases hle : hb ≤ bm
              · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi r1 out hchk hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact hkill_12 s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi hrc hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · simp [hrc] at hchk
          · simp [hbm] at hchk
  · rw [h12] at hchk; simp only [Bool.cond_true] at hchk
    cases h10 : nlt op 10
    · rw [h10] at hchk; simp only [Bool.cond_false] at hchk
      cases he10 : Nat.beq op 10
      · rw [he10] at hchk; simp only [Bool.cond_false] at hchk
        cases ho : readOffBC8 (hj_hi - hj_lo) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
          set jm := hj_lo + off
          by_cases hjm : jm < hj_hi
          · simp only [hjm, decide_true, Bool.not_true, Bool.cond_false] at hchk
            by_cases hrc : getRcFast card2 B2b B2j B2t s_lo hb_lo (jm + 1) ht_lo < dim2
            · simp only [hrc, decide_true, Bool.not_true, Bool.cond_false] at hchk
              by_cases hle : hj ≤ jm
              · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi r1 out hchk hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
              · exact hkill_12 s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi hrc hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
            · simp [hrc] at hchk
          · simp [hjm] at hchk
      · rw [he10] at hchk; simp only [Bool.cond_true] at hchk
        cases ho : readOffBC8 (ht_hi - ht_lo) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
          set tm := ht_lo + off
          by_cases htm : tm < ht_hi
          · simp only [htm, decide_true, Bool.not_true, Bool.cond_false] at hchk
            by_cases hrc : getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo (tm + 1) < dim2
            · simp only [hrc, decide_true, Bool.not_true, Bool.cond_false] at hchk
              by_cases hle : ht ≤ tm
              · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm r1 out hchk hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
              · exact hkill_12 s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi hrc hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
            · simp [hrc] at hchk
          · simp [htm] at hchk
    · rw [h10] at hchk; simp only [Bool.cond_true] at hchk
      cases he8 : Nat.beq op 8
      · rw [he8] at hchk; simp only [Bool.cond_false] at hchk
        cases ho : readOffBC8 (s_hi - s_lo - 1) rest with
        | none => rw [ho] at hchk; cases hchk
        | some p =>
          obtain ⟨off, r1⟩ := p; rw [ho] at hchk; simp only [nlt_eq] at hchk
          set sm := s_lo + 1 + off
          by_cases hsm : sm < s_hi
          · simp only [hsm, decide_true, Bool.not_true, Bool.cond_false] at hchk
            cases hl : recCall s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 with
            | none => rw [hl] at hchk; cases hchk
            | some r2 =>
              rw [hl] at hchk
              by_cases hle : S ≤ sm * M
              · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 r2 hl hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r2 out hchk (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · simp [hsm] at hchk
      · rw [he8] at hchk; simp only [Bool.cond_true, nlt_eq] at hchk
        cases hs0 : Nat.beq s_lo 0
        · rw [hs0] at hchk; simp at hchk
        · rw [hs0] at hchk; simp only [Bool.not_true, Bool.cond_false] at hchk
          by_cases h1s : 1 < s_hi
          · simp only [h1s, decide_true, Bool.not_true, Bool.cond_false] at hchk
            cases hj0 : Nat.beq hj_lo 0
            · rw [hj0] at hchk
              cases hl : recCall 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest with
              | none => rw [hl] at hchk; cases hchk
              | some r1 =>
                rw [hl] at hchk
                by_cases hle : S ≤ 1 * M
                · exact ih 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest r1 hl (by simp) hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact ih 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi r1 out hchk (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · rw [hj0] at hchk
              cases hl : recCall 0 1 0 B2b 0 B2j 0 B2t rest with
              | none => rw [hl] at hchk; cases hchk
              | some r1 =>
                rw [hl] at hchk
                by_cases hle : S ≤ 1 * M
                · exact ih 0 1 0 B2b 0 B2j 0 B2t rest r1 hl (by simp) hle (Nat.zero_le _) hhh_B2.1 (Nat.zero_le _) hhh_B2.2.1 (Nat.zero_le _) hhh_B2.2.2 le_rfl
                · have hge1 : 1 * M ≤ S := by omega
                  have ⟨hj2, hb1⟩ := hnoncyl_step hge1
                  exact ih 1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi r1 out hchk
                    hge1 hs_hi (max_le hb1 hhb_lo) hhb_hi (max_le hj2 hhj_lo) hhj_hi hht_lo hht_hi hht_hi_B2
          · simp [h1s] at hchk

theorem checkBC8_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {t34Top32 : ℕ → ℕ}
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) (hak_pos : ∀ k < 14, 0 < alpha_N[k]!)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r dim2 card2 B2b B2j B2t : ℕ}
    (hr3 : 3 ≤ r) (hdim2 : 2 ≤ dim2)
    (hcard2 : card2 = ambCount24000 B2b B2j B2t)
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_mem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q') :
    ∀ fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out,
      checkBC8 t34Top32 b_lo j_lo t_lo W_lo (capW8000 W_lo) ex_num
        (mkBAGram (g0Box b_hi j_hi t_hi))
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N (Alpha14.ofList alpha_N.toList)
        (mkFarkasTab b_lo j_lo t_lo (capW8000 W_lo) ex_num
          (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
            (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
          (Alpha14.ofList alpha_N.toList))
        r dim2 card2 B2b B2j B2t ((r * W_lo + 1) / 2)
        fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs = some out →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t →
      False := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set wG0 := baLinWeights G g0B.b g0B.j g0B.t
  set a14 := Alpha14.ofList alpha_N.toList
  set ft := mkFarkasTab b_lo j_lo t_lo MA_u ex_num wG0 a14
  set W_r_need := (r * W_lo + 1) / 2
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide); omega
  have hhh_B2 : (shape4 h).b ≤ B2b ∧ (shape4 h).j ≤ B2j ∧ (shape4 h).t ≤ B2t := by
    have hU_ne : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
    obtain ⟨q0, hq0U, hq00⟩ : ∃ q ∈ U, q ≠ 0 := by by_contra hno; push Not at hno; exact hU_ne (eq_bot_iff.mpr hno)
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q0 hq0U).1)
    have hsm := shape4_mul_eq hh0 hq00
    have h1 : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm.1
    have h2 : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm.2.1
    have h3 : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm.2.2
    omega
  have hnoncyl_step : 1 * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      2 ≤ (shape4 h).j ∧ 1 ≤ (shape4 h).b := by
    intro hge1
    have hsum_pos : 0 < ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by omega
    have hne0 : ∃ i0 ∈ ctx.T, ctx.vP i0 h ≠ 0 := by
      by_contra hall0; push Not at hall0
      have : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
      omega
    obtain ⟨i0, hi0, hvne⟩ := hne0
    have hhP : h ∈ ctx.P i0 := by by_contra hnm; exact hvne (ctx.vP_zero_of_not_mem i0 hi0 h hnm)
    exact ctx.hnoncyl i0 hi0 h hhP hh0
  have hleafV2 : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi w,
      checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] = some [] →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t → False :=
    fun s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi w hw =>
      checkHStream24kV2_sound ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hWlo hM hex halpha hr3 hdim2 hcard2 hB2b hB2j hB2t
        hh0 hU_dim hU_mem hU_coprime 1 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi [w] [] hw
  have hkill_cf : ∀ s_lo hb_hi hj_hi ht_hi ck,
      1 ≤ s_lo →
      canFitKill1 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a14 hb_hi hj_hi ht_hi s_lo r ck = true →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      (shape4 h).b ≤ hb_hi → (shape4 h).j ≤ hj_hi → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t → False := by
    intro s_lo hb_hi hj_hi ht_hi ck hs1 hcf hs_lo hhb hhj hht hhtB
    have hcf24 := canFitN24k_false_of_kill1 hsz hcf
    have hcf0 := canFitN_eq_false_of_canFitN24k hcf24
    have hlt := canFitN_sound24k ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hWlo hM (by dsimp [T_MAX24000] at hB2t; omega) hex halpha hcf0 hh0 hhb hhj hht
    omega
  have hkill_12 : ∀ s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi,
      getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo < dim2 →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t → False := by
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi hlt
    have hrc_le := rc_le_getRcFast card2 B2b B2j B2t s_lo hb_lo hj_lo ht_lo
    have h12 : checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [12] = some [] := by
      unfold checkHStream24kV2; dsimp only
      simp only [show (12 &&& 63) = 12 by decide,
        show (12 == 0) = false by decide, show (12 == 40) = false by decide,
        show (12 == 1) = false by decide, show (12 == 41) = false by decide,
        show (12 == 2) = false by decide, show (12 == 42) = false by decide,
        show (12 == 3) = false by decide, show (12 == 43) = false by decide,
        show (12 == 11) = false by decide, show (12 == 31) = false by decide,
        show (12 == 39) = false by decide, show (12 == 36) = false by decide,
        show (12 == 35) = false by decide, show (12 == 37) = false by decide,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      unfold checkHStream24k; dsimp only
      simp only [show (12 &&& 63) = 12 by decide,
        show (12 == 0) = false by decide, show (12 == 40) = false by decide,
        show (12 == 1) = false by decide, show (12 == 41) = false by decide,
        show (12 == 2) = false by decide, show (12 == 42) = false by decide,
        show (12 == 3) = false by decide, show (12 == 43) = false by decide,
        show (12 == 10) = false by decide, show (12 == 11) = false by decide,
        show (12 == 12) = true by decide,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega)]
    exact hleafV2 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 12 h12
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hchk; simp [checkBC8] at hchk
  | succ f ih =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bs out hchk
      hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
    cases bs with
    | nil => simp [checkBC8] at hchk
    | cons op rest =>
      unfold checkBC8 at hchk
      cases h64 : Nat.ble 64 op
      · rw [h64] at hchk; simp only [Bool.cond_false] at hchk
        cases h16 : Nat.ble 16 op
        · rw [h16] at hchk; simp only [Bool.cond_false] at hchk
          cases h8 : nlt op 8
          · rw [h8] at hchk; simp only [Bool.cond_false] at hchk
            exact checkBC8_lo8_sound hhh_B2 hnoncyl_step ih hkill_cf hkill_12 hchk
              hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [h8] at hchk; simp only [Bool.cond_true] at hchk
            exact checkBC8_lo0_sound (shape4_three_t_le_j h) (shape4_j_le_two_b_add_t h) ih hkill_12 hchk
              hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [h16] at hchk; simp only [Bool.cond_true] at hchk
          exact checkBC8_trim_sound ih hkill_cf hchk
            hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
      · rw [h64] at hchk; simp only [Bool.cond_true] at hchk
        cases h120 : Nat.ble op 120
        · rw [h120] at hchk; simp only [Bool.cond_false] at hchk
          cases h124 : Nat.ble 124 op
          · rw [h124] at hchk; simp only [Bool.cond_false] at hchk
            exact checkBC8_sp_sound ih hchk
              hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [h124] at hchk; simp only [Bool.cond_true] at hchk
            obtain ⟨w, hw⟩ := bc8LeafHigh_to_V2 hsz hak_pos hB2b hB2j hB2t hchk
            exact hleafV2 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi w hw
              hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [h120] at hchk; simp only [Bool.cond_true] at hchk
          obtain ⟨w, hw⟩ := bc8LeafHigh_to_V2 hsz hak_pos hB2b hB2j hB2t hchk
          exact hleafV2 s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi w hw
            hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2

/-! ## Section 5: Fast `checkTileCert24kV4`, `checkBranch1Kill24kV4` & Soundness -/

/-- Pure-`Nat.*` `wCapCountN24kF` (zero typeclass dispatch!). -/
def wCapCountN24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) : ℕ :=
  let L := bif Nat.beq r 1 then W_lo else Nat.div (Nat.add (Nat.mul r W_lo) 1) 2
  bif nlt 140640 L then 0
  else
    let idx := nmin (Nat.div L 12) 11720
    let entry := wSubF idx
    bif nlt (Nat.add (Nat.add entry.1 (Nat.mul 5 entry.2.1)) (Nat.mul 9 entry.2.2.1)) L then Nat.sub S4_24000 entry.2.2.2 else S4_24000

private theorem wCapCountN24kV4_eq (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) :
    wCapCountN24kV4 wSubF r W_lo = wCapCountN24kF wSubF r W_lo := by
  unfold wCapCountN24kV4 wCapCountN24kF
  simp only [nadd_eq, nsub_eq, nmul_eq, ndiv_eq, nmin_eq, nlt_eq]
  have hL : (bif Nat.beq r 1 then W_lo else (r * W_lo + 1) / 2) =
      (if (r == 1) = true then W_lo else (r * W_lo + 1) / 2) := by
    cases h : Nat.beq r 1 <;> simp [show (r == 1) = Nat.beq r 1 from rfl, h]
  rw [hL]
  set L := if (r == 1) = true then W_lo else (r * W_lo + 1) / 2
  have h140 : B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 = 140640 := by decide
  rw [h140]
  by_cases hbig : 140640 < L
  · simp [hbig]
  · simp only [hbig, decide_false, Bool.cond_false, ↓reduceIte]
    have hstep : WSUB_STEP24000 = 12 := rfl
    rw [hstep]
    set entry := wSubF (min (L / 12) 11720)
    by_cases he : entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L <;> simp [he]

/-- Consume sorted head breakpoints with `bp.1 ≤ r` in O(1) amortized time per `r`! -/
def popBpsV4 (r : ℕ) : List (ℕ × ℕ × ℤ × ℤ × List ℕ) → ℕ → ℕ × List (ℕ × ℕ × ℤ × ℤ × List ℕ)
  | [], cur => (cur, [])
  | bp :: rest, cur =>
    bif Nat.ble bp.1 r then popBpsV4 r rest (nmin cur bp.2.1)
    else (cur, bp :: rest)

/-- Pure-`Nat.*` Type-B order-sum loop with O(1) plateau & tail jumps! -/
def typeBLoop24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (W_lo : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℤ × ℤ × List ℕ) → ℕ → ℕ → ℕ × Bool
  | 0, _, _, cur, tot => (tot, Nat.beq cur 0)
  | fuel + 1, r, bps, cur, tot =>
    let wc := wCapCountN24kV4 wSubF r W_lo
    match popBpsV4 r bps cur with
    | (cur', bps') =>
      let c := nmin cur' wc
      bif Nat.beq c 0 then (tot, true)
      else
        match bps' with
        | bpNext :: _ =>
          let rNext := bpNext.1
          bif Nat.ble (Nat.add r 2) rNext && Nat.ble cur' (wCapCountN24kV4 wSubF (Nat.sub rNext 1) W_lo) then
            typeBLoop24kV4 wSubF W_lo fuel rNext bps' cur' (Nat.add tot (Nat.mul (Nat.sub rNext r) c))
          else
            typeBLoop24kV4 wSubF W_lo fuel (Nat.add r 1) bps' cur' (Nat.add tot c)
        | [] =>
          bif Nat.beq c (wCapCountN24kV4 wSubF (Nat.add r 15) W_lo) then
            typeBLoop24kV4 wSubF W_lo fuel (Nat.add r 16) [] cur' (Nat.add tot (Nat.mul 16 c))
          else
            typeBLoop24kV4 wSubF W_lo fuel (Nat.add r 1) [] cur' (Nat.add tot c)

private theorem finrank_Icc_split_le {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {r0 step c : ℕ} (hstep : 1 ≤ step)
    (h0 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ c) :
    ∑ r ∈ Finset.Icc r0 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
    step * c + ∑ r ∈ Finset.Icc (r0 + step) maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  have hle_all : ∀ r ≥ r0,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ c := fun r hr =>
    (Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hr))).trans h0
  by_cases hleM : r0 + step ≤ maxOrder24000 + 1
  · have hsp : Finset.Icc r0 maxOrder24000 = Finset.Icc r0 (r0 + step - 1) ∪ Finset.Icc (r0 + step) maxOrder24000 := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc r0 (r0 + step - 1)) (Finset.Icc (r0 + step) maxOrder24000) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdisj]
    have hblk : ∑ r ∈ Finset.Icc r0 (r0 + step - 1),
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ step * c := by
      calc ∑ r ∈ Finset.Icc r0 (r0 + step - 1),
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          ≤ ∑ _r ∈ Finset.Icc r0 (r0 + step - 1), c :=
            Finset.sum_le_sum fun r hr => hle_all r (Finset.mem_Icc.mp hr).1
        _ = (Finset.Icc r0 (r0 + step - 1)).card * c := by simp
        _ = step * c := by rw [Nat.card_Icc]; congr 1; omega
    omega
  · have hemp2 : Finset.Icc (r0 + step) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp2, Finset.sum_empty, add_zero]
    have hsub : Finset.Icc r0 maxOrder24000 ⊆ Finset.Icc r0 (r0 + step - 1) := by
      intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    calc ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
        ≤ ∑ _r ∈ Finset.Icc r0 maxOrder24000, c :=
          Finset.sum_le_sum fun r hr => hle_all r (Finset.mem_Icc.mp hr).1
      _ = (Finset.Icc r0 maxOrder24000).card * c := by simp
      _ ≤ (Finset.Icc r0 (r0 + step - 1)).card * c := Nat.mul_le_mul_right c (Finset.card_le_card hsub)
      _ = step * c := by rw [Nat.card_Icc]; congr 1; omega

private theorem popBpsV4_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {r : ℕ} :
    ∀ bps cur,
      (∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) →
      (∀ r' ≥ r, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤ cur) →
      (∀ r' ≥ r, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤ (popBpsV4 r bps cur).1) ∧
      (∀ bp ∈ (popBpsV4 r bps cur).2, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) := by
  intro bps
  induction bps with
  | nil => intro cur _ hcur; exact ⟨hcur, fun _ h => by cases h⟩
  | cons bp rest ih =>
    intro cur hbps hcur
    unfold popBpsV4
    cases hle : Nat.ble bp.1 r
    · simp only [Bool.cond_false]
      exact ⟨hcur, hbps⟩
    · simp only [Bool.cond_true, nmin_eq]
      have hbp_le : bp.1 ≤ r := Nat.le_of_ble_eq_true hle
      have hbp_fin : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 :=
        hbps bp (by simp)
      refine ih (min cur bp.2.1) (fun b hb => hbps b (by simp [hb])) (fun r' hr' => ?_)
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (by omega)))
      exact le_min (hcur r' hr') (hmono.trans hbp_fin)

private theorem typeBLoop24kV4_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {W_lo : ℕ} (hWlo : W_lo ≤ ctx.CW) :
    ∀ fuel r0 bps cur acc, 1 ≤ r0 →
      (∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) →
      (∀ r' ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤ cur) →
      (typeBLoop24kV4 wSubF W_lo fuel r0 bps cur acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeBLoop24kV4 wSubF W_lo fuel r0 bps cur acc).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r0 bps cur acc _ _ hcur hstop
    unfold typeBLoop24kV4 at hstop ⊢; dsimp only at hstop ⊢
    have hc0 : cur = 0 := beq_true_eq hstop
    have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have := hcur r (Finset.mem_Icc.mp hr).1; omega
    rw [hz, add_zero]
  | succ m ih =>
    intro r0 bps cur acc hr0 hbps hcur hstop
    unfold typeBLoop24kV4 at hstop ⊢; dsimp only at hstop ⊢
    obtain ⟨hcur', hbps'⟩ := popBpsV4_sound ctx bps cur hbps hcur
    have hwc : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        wCapCountN24kV4 wSubF r0 W_lo := by
      rw [wCapCountN24kV4_eq, wCapCountN24kF_eq]
      exact wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) hr0 hWlo
    set p := popBpsV4 r0 bps cur
    have hdim_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        min p.1 (wCapCountN24kV4 wSubF r0 W_lo) := le_min (hcur' r0 le_rfl) hwc
    simp only [nmin_eq, nadd_eq, nmul_eq, nsub_eq] at hstop ⊢
    set c := min p.1 (wCapCountN24kV4 wSubF r0 W_lo)
    cases hc0 : Nat.beq c 0
    · rw [hc0] at hstop; simp only [Bool.cond_false] at hstop ⊢
      cases hbps_eq : p.2 with
      | nil =>
        rw [hbps_eq] at hstop; dsimp only at hstop ⊢
        cases hjmp : Nat.beq c (wCapCountN24kV4 wSubF (r0 + 15) W_lo)
        · rw [hjmp] at hstop; simp only [Bool.cond_false] at hstop ⊢
          have hrec := ih (r0 + 1) [] p.1 (acc + c) (by omega)
            (fun _ hb => by cases hb) (fun r' hr' => hcur' r' (by omega)) hstop
          have hsp := finrank_Icc_split_le ctx (step := 1) (by omega) hdim_le
          omega
        · rw [hjmp] at hstop; simp only [Bool.cond_true] at hstop ⊢
          have hrec := ih (r0 + 16) [] p.1 (acc + 16 * c) (by omega)
            (fun _ hb => by cases hb) (fun r' hr' => hcur' r' (by omega)) hstop
          have hsp := finrank_Icc_split_le ctx (step := 16) (by omega) hdim_le
          omega
      | cons bpNext rest =>
        rw [hbps_eq] at hstop hbps'; dsimp only at hstop ⊢
        cases hjmp : (Nat.ble (r0 + 2) bpNext.1 && Nat.ble p.1 (wCapCountN24kV4 wSubF (bpNext.1 - 1) W_lo))
        · rw [hjmp] at hstop; simp only [Bool.cond_false] at hstop ⊢
          have hrec := ih (r0 + 1) (bpNext :: rest) p.1 (acc + c) (by omega)
            hbps' (fun r' hr' => hcur' r' (by omega)) hstop
          have hsp := finrank_Icc_split_le ctx (step := 1) (by omega) hdim_le
          omega
        · rw [hjmp] at hstop; simp only [Bool.cond_true] at hstop ⊢
          have hr2 : r0 + 2 ≤ bpNext.1 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hjmp).1
          have hrec := ih bpNext.1 (bpNext :: rest) p.1 (acc + (bpNext.1 - r0) * c) (by omega)
            hbps' (fun r' hr' => hcur' r' (by omega)) hstop
          have hsp := finrank_Icc_split_le ctx (step := bpNext.1 - r0) (by omega) hdim_le
          rw [show r0 + (bpNext.1 - r0) = bpNext.1 by omega] at hsp
          omega
    · rw [hc0] at hstop; simp only [Bool.cond_true] at hstop ⊢
      have h0 : c = 0 := beq_true_eq hc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]

/-- Pure-`Nat.*` single-`e0` Type-A feasibility check (uses unrolled `Alpha14` + `slopesChkFastP`). -/
def typeAE0CheckV4 (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) (r e0 : ℕ) : Bool :=
  let eb := Nat.mul e0 b_lo; let ej := Nat.mul e0 j_lo; let et := Nat.mul e0 t_lo
  bif nlt B_MAX24000 eb || nlt J_MAX24000 ej || nlt T_MAX24000 et then false
  else
    let sub := Nat.mul e0 (Nat.add 10000 ex_num)
    let rE := Nat.mul r 10000
    bif Nat.ble rE sub then true
    else
      let rb := Nat.sub B_MAX24000 eb; let rj := Nat.sub J_MAX24000 ej; let rt := Nat.sub T_MAX24000 et
      let remE := Nat.sub rE sub
      bif Nat.beq rj 0 then false
      else bif nlt (Nat.mul (evalBALinFast wG0 rb rj rt) 10000) (Nat.mul remE MA1920) then false
      else slopesChkFastP a rb rj rt (Nat.mul 4000000000 remE)

/-- Pure-`Nat.*` Type-A minimal-`e0` finder starting at carried `e0` (O(1) amortized across `r`!). -/
def typeAE0FindV4 (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, e0 =>
    bif nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo) then none
    else bif typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e0 then some e0
    else typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r fuel (Nat.add e0 1)

/-- Pure-`Nat.*` Type-A loop using `ambUb4Fast` + 16-step plateau jump! -/
def typeALoop24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA1920 : ℕ)
    (wG0 : ℕ × ℕ × ℕ) (a : Alpha14) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, _, _, tot => (tot, false)
  | fuel + 1, r, e0_lo, c0_prev, tot =>
    let wc := wCapCountN24kV4 wSubF r W_lo
    bif Nat.beq wc 0 then (tot, true)
    else
      match typeAE0FindV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 a r (Nat.sub (Nat.add r 1) e0_lo) e0_lo with
      | none => (tot, true)
      | some e0 =>
        let c0 := bif Nat.beq e0 e0_lo then c0_prev
                  else bif Nat.beq e0 0 then S4_24000
                  else nmin S4_24000 (ambUb4Fast (Nat.sub B_MAX24000 (Nat.mul e0 tile.b_lo))
                    (Nat.sub J_MAX24000 (Nat.mul e0 tile.j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 tile.t_lo)) (Nat.mul e0 tile.b_lo))
        let c := nmin wc c0
        bif Nat.beq c 0 then (tot, true)
        else
          let r15 := Nat.add r 15
          let canJmp :=
            bif Nat.beq c c0 then
              Nat.ble c0 (wCapCountN24kV4 wSubF r15 W_lo) &&
              typeAE0CheckV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 a r15 e0
            else Nat.beq c (wCapCountN24kV4 wSubF r15 W_lo)
          bif canJmp then
            typeALoop24kV4 wSubF tile W_lo MA1920 wG0 a fuel (Nat.add r 16) e0 c0 (Nat.add tot (Nat.mul 16 c))
          else
            typeALoop24kV4 wSubF tile W_lo MA1920 wG0 a fuel (Nat.add r 1) e0 c0 (Nat.add tot c)

/-- Fast Type-A checker targeting `NEED_EFF_SHIFT1`. -/
def checkTypeAN24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (tile : TileCert) (W_lo MA_u : ℕ) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let (tot, stopped) := typeALoop24kV4 wSubF tile W_lo (Nat.mul (Nat.mul 1920 MA_u) CAP_UNIT) wG0 (Alpha14.ofList tile.alpha_N.toList) 2000 3 0 S4_24000 0
  stopped && (tot < NEED_EFF_SHIFT1)

/-- Pure-`Nat.*` fast `exR7Loop` using `capW8000F`. -/
def exR7LoopFast (W_hi t_lo MA_u : ℕ) (v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    let drop := bif Nat.ble v (Nat.add t_lo 1) then Nat.mul 25 (Nat.sub v 1) else 25
    let wu := nmin (Nat.sub W_hi drop) (Nat.div (Nat.mul 2 W_hi) v)
    exR7LoopFast W_hi t_lo MA_u (Nat.add v 1) fuel (Nat.add acc (nmin (capW8000F wu) MA_u))

private theorem exR7LoopFast_eq (W_hi t_lo MA_u : ℕ) :
    ∀ fuel v acc, exR7LoopFast W_hi t_lo MA_u v fuel acc = exR7Loop W_hi t_lo MA_u v fuel acc := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro v acc; unfold exR7LoopFast exR7Loop; dsimp only
    have hdrop : (bif Nat.ble v (Nat.add t_lo 1) then Nat.mul 25 (Nat.sub v 1) else 25) =
        (if v ≤ t_lo + 1 then 25 * (v - 1) else 25) := by
      cases h : Nat.ble v (Nat.add t_lo 1)
      · have hlt := ble_false_lt h; simp only [nadd_eq] at hlt
        rw [ite_eq_right (by omega)]; rfl
      · have hle := Nat.le_of_ble_eq_true h; simp only [nadd_eq] at hle
        rw [ite_eq_left hle]; rfl
    rw [hdrop]; simp only [nmin_eq, nsub_eq, ndiv_eq, nmul_eq, nadd_eq, capW8000F_eq]
    exact ih _ _

/-- O(1)-first pure-`Nat.*` `checkExNumN` (checks Cauchy–Schwarz first, falls back to `exR7LoopFast`!). -/
def checkExNumNFast (W_hi t_lo MA_u : ℕ) (g0 : Shape) (G : BAGram) (ex_num : ℕ) : Bool :=
  let Ms_u := bif Nat.ble 25 W_hi then nmin (capW8000F (Nat.sub W_hi 25)) MA_u else 0
  let Q_self := evalBAGramFast G g0.b g0.j g0.t g0.b g0.j g0.t
  let exM := Nat.mul ex_num MA_u
  bif Nat.ble (Nat.mul (Nat.mul 100000000 Ms_u) Q_self)
      (Nat.mul (Nat.mul 19200000000000000 exM) (Nat.add exM (Nat.mul 10000 Ms_u))) then true
  else
    let vmax := Nat.div (Nat.mul 2 W_hi) 11
    let r7sum := bif nlt vmax 2 then 0 else exR7LoopFast W_hi t_lo MA_u 2 (Nat.sub vmax 1) 0
    Nat.ble (Nat.mul 10000 r7sum) exM

theorem checkExNumNFast_imp {W_lo W_hi t_lo : ℕ} {g0 : Shape} {G : BAGram} {ex_num : ℕ}
    (h : checkExNumNFast W_hi t_lo (capW8000F W_lo) g0 G ex_num = true) :
    checkExNumN W_lo W_hi t_lo g0 G ex_num = true := by
  unfold checkExNumNFast at h; unfold checkExNumN; dsimp only at h ⊢
  simp only [capW8000F_eq] at h
  set MA_u := capW8000 W_lo
  have hMs : (bif Nat.ble 25 W_hi then nmin (capW8000 (Nat.sub W_hi 25)) MA_u else 0) =
      (if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0) := by
    cases hb : Nat.ble 25 W_hi
    · rw [ite_eq_right (ble_false_not_le hb)]; rfl
    · rw [ite_eq_left (Nat.le_of_ble_eq_true hb)]; simp only [Bool.cond_true, nmin_eq, nsub_eq]
  have hQ : evalBAGramFast G g0.b g0.j g0.t g0.b g0.j g0.t = evalBAGram G g0.b g0.j g0.t g0.b g0.j g0.t := by
    unfold evalBAGramFast evalBAGram; rfl
  have hEX : EX_DEN = 10000 := rfl
  have hCAP : 1920 * CAP_UNIT = 19200000000000000 := by decide
  rw [hMs, hQ] at h
  set Ms_u := if 25 ≤ W_hi then min (capW8000 (W_hi - 25)) MA_u else 0
  set Q_self := evalBAGram G g0.b g0.j g0.t g0.b g0.j g0.t
  cases hcs : Nat.ble (Nat.mul (Nat.mul 100000000 Ms_u) Q_self)
      (Nat.mul (Nat.mul 19200000000000000 (Nat.mul ex_num MA_u)) (Nat.add (Nat.mul ex_num MA_u) (Nat.mul 10000 Ms_u)))
  · rw [hcs] at h; simp only [Bool.cond_false] at h
    have hr7 : (bif nlt (Nat.div (Nat.mul 2 W_hi) 11) 2 then 0
        else exR7LoopFast W_hi t_lo MA_u 2 (Nat.sub (Nat.div (Nat.mul 2 W_hi) 11) 1) 0) =
        (if 2 * W_hi / 11 < 2 then 0 else exR7Loop W_hi t_lo MA_u 2 (2 * W_hi / 11 - 1) 0) := by
      simp only [nlt_eq, ndiv_eq, nmul_eq, nsub_eq, exR7LoopFast_eq]
      by_cases hv : 2 * W_hi / 11 < 2
      · simp [hv]
      · simp [hv]
    rw [hr7] at h
    have hle := Nat.le_of_ble_eq_true h
    simp only [nmul_eq] at hle
    rw [ite_eq_left (by rw [hEX]; exact hle)]
  · have hle := Nat.le_of_ble_eq_true hcs
    simp only [nmul_eq, nadd_eq] at hle
    by_cases hr7 : EX_DEN * (if 2 * W_hi / 11 < 2 then 0 else exR7Loop W_hi t_lo MA_u 2 (2 * W_hi / 11 - 1) 0) ≤ ex_num * MA_u
    · rw [ite_eq_left hr7]
    · rw [ite_eq_right hr7, decide_eq_true_eq]
      have h1 : EX_DEN * EX_DEN * Ms_u * Q_self = 100000000 * Ms_u * Q_self := by rw [hEX]
      have h2 : 1920 * CAP_UNIT * ex_num * MA_u * (ex_num * MA_u + EX_DEN * Ms_u) =
          19200000000000000 * (ex_num * MA_u) * (ex_num * MA_u + 10000 * Ms_u) := by
        rw [hEX, hCAP]; ring
      rw [h1, h2]; exact hle

/-- Fast Type-B `BC8` checker targeting `NEED_EFF_SHIFT1` (strict `match` on `b2F` & `wG0` to eliminate CBN re-eval!). -/
def checkTypeBN24kV4 (unpack : List ℕ → List ℕ) (t34Top32 : ℕ → ℕ)
    (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (tile : TileCert) (W_raw W_cap MA_u : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  match wG0 with
  | (w0, w1, w2) =>
    let wG := (w0, w1, w2)
    let a14 := Alpha14.ofList tile.alpha_N.toList
    let ft := mkFarkasTab tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG a14
    let bpsOk := tile.bps.toList.all fun bp =>
      let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
      (3 ≤ r) &&
      if 0 ≤ b2i then
        match b2F b2i.toNat with
        | (B2b, B2j, B2t, card2) =>
          let dim2 := Nat.sub (Nat.add card2 Nr) S4_24000
          let W_r_need := Nat.div (Nat.add (Nat.mul r W_cap) 1) 2
          (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ card2 + Nr) &&
          match checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num G wG tile.alpha_N a14 ft
              r dim2 card2 B2b B2j B2t W_r_need
              65536 0 (Nat.mul 4 r) 0 B2b 0 B2j 0 B2t (unpack ws) with
          | some _ => true
          | none => false
      else if 0 ≤ subi then
        match b2F subi.toNat with
        | (B2b, B2j, B2t, card2) =>
          (subi.toNat < b2Size) && (S4_24000 - card2 ≤ Nr) &&
          !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG a14 B2b B2j B2t (Nat.mul 4 r) r)
      else if Nr == 0 then
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG a14 B_MAX24000 J_MAX24000 T_MAX24000 (Nat.mul 4 r) r)
      else wCapCountN24kF wSubF r W_raw ≤ Nr
    if !bpsOk then false
    else
      let (tot, stopped) := typeBLoop24kV4 wSubF W_raw 1500 3 tile.bps.toList S4_24000 0
      stopped && (tot < NEED_EFF_SHIFT1)

/-- Main `V4-BC8` tile verifier at locked `shift = 1` (`W_cap := min W_raw 546`, `MA_u := capW8000F W_cap`). -/
def checkTileCert24kV4 (unpack : List ℕ → List ℕ) (t34Top32 : ℕ → ℕ)
    (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (b2F : ℕ → ℕ × ℕ × ℕ × ℕ) (b2Size : ℕ)
    (gOwnRow : Array ℕ) (tile : TileCert) : Bool :=
  if tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
     tile.t_lo == 0 || tile.t_hi > 22 then false
  else
    let W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
    let W_cap := nmin W_raw W_CAP_EFF_MAX
    let W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
    let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
    let G := tile.gram
    if !((mkBAGram g0).beq G) then false
    else
      let wG0 := baLinWeightsFast G g0.b g0.j g0.t
      let MA_u := capW8000F W_cap
      checkExNumNFast W_hi tile.t_lo MA_u g0 G tile.ex_num &&
      checkAlphaAllN24kFast W_cap MA_u g0 G gOwnRow tile.alpha_N &&
      (if tile.isTypeA then checkTypeAN24kV4 wSubF tile W_raw MA_u wG0
       else checkTypeBN24kV4 unpack t34Top32 wSubF b2F b2Size tile W_raw W_cap MA_u G wG0)

/-- Branch-1 kill verifier at locked `shift = 1` (`CW_kill = 554`, `tot < NEED_EFF_SHIFT1`). -/
def checkBranch1Kill24kV4 (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (CW_kill : ℕ) : Bool :=
  let (tot, stopped) := checkBranch1Kill24kLoopF wSubF CW_kill 1500 3 0
  stopped && (tot < NEED_EFF_SHIFT1)

private theorem checkBranch1Kill24kLoopF_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBranch1Kill24kLoopF] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold checkBranch1Kill24kLoopF at hstop ⊢; dsimp only at hstop ⊢
    have hwc : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        wCapCountN24kF wSubF r0 CW_kill := by
      rw [wCapCountN24kF_eq]; exact wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) hr0 hCW
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24kF wSubF r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN24kF wSubF r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]; omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec; omega

theorem branch1_kill_sound24kV4 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) (hchk : checkBranch1Kill24kV4 wSubF CW_kill = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_SHIFT1 := by
  unfold checkBranch1Kill24kV4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := checkBranch1Kill24kLoopF_sound ctx hwSub hCW 1500 3 0 (by omega) hchk.1
  rw [zero_add] at hsum; exact hsum.trans_lt hchk.2

private theorem typeALoop24kF_sound_v4 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {tile : TileCert} {W_raw W_cap : ℕ}
    (hb_lo_pos : 1 ≤ tile.b_lo) (hj_lo_pos : 1 ≤ tile.j_lo) (ht_lo_pos : 1 ≤ tile.t_lo) (hWcap_pos : 1 ≤ W_cap)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (htlo : tile.t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hWraw : W_raw ≤ ctx.CW) (hM : capW8000 W_cap * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ tile.ex_num * ctx.M)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (typeALoop24kF wSubF tile W_raw (1920 * capW8000 W_cap * CAP_UNIT)
        (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
          (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
          (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeALoop24kF wSubF tile W_raw (1920 * capW8000 W_cap * CAP_UNIT)
          (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
            (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
            (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).1 := by
  set MA1920 := 1920 * capW8000 W_cap * CAP_UNIT
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [typeALoop24kF] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold typeALoop24kF at hstop ⊢; dsimp only at hstop ⊢
    have hdim_zero_all : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) = 0 →
        ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
      intro h0
      refine Finset.sum_eq_zero fun r hr => ?_
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
      omega
    have hwc : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        wCapCountN24kF wSubF r0 W_raw := by
      rw [wCapCountN24kF_eq]; exact wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) hr0 hWraw
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24kF wSubF r0 W_raw = 0 := beq_iff_eq.mp hwc0
      rw [hdim_zero_all (by omega), add_zero]
    · have hfind := typeAE0Find24k_dim_bound ctx (r := r0) hb_lo_pos hj_lo_pos ht_lo_pos hWcap_pos
        hblo hjlo htlo hbhi hjhi hthi hM hex halpha
      cases hf : typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r0 (r0 + 1) 0 with
      | none =>
        rw [hf] at hfind hstop; rw [hdim_zero_all hfind, add_zero]
      | some e0 =>
        rw [hf] at hfind hstop; dsimp only at hstop ⊢
        set c0 := if e0 == 0 then S4_24000
                  else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * tile.b_lo)
                    (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        have hdim_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
            min (wCapCountN24kF wSubF r0 W_raw) c0 := le_min hwc hfind
        split_ifs at hstop ⊢ with hc0
        · have : min (wCapCountN24kF wSubF r0 W_raw) c0 = 0 := beq_iff_eq.mp hc0
          rw [hdim_zero_all (by omega), add_zero]
        · have hrec := ih (r0 + 1) (acc + min (wCapCountN24kF wSubF r0 W_raw) c0) (by omega) hstop
          by_cases hleM : r0 ≤ maxOrder24000
          · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]; omega
          · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            rw [hemp2, Finset.sum_empty, add_zero] at hrec; omega

private theorem slopesChkFastP_eq_all14 {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) (B J T remE : ℕ) :
    slopesChkFastP (Alpha14.ofList alpha_N.toList) B J T (Nat.mul 4000000000 remE) =
    (List.range 14).all fun k => decide (remE * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k B J T) := by
  have hg (k : ℕ) (hk : k < 14) : (Alpha14.ofList alpha_N.toList).get k = alpha_N[k]! :=
    Alpha14.get_ofList_eq hsz hk
  have hc (k : ℕ) (hk : k < 14) (ak v : ℕ) (hak : ak = (Alpha14.ofList alpha_N.toList).get k) (hv : v = slopeVal k B J T) :
      chkSlopeOne ak v (Nat.mul 4000000000 remE) = decide (remE * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k B J T) := by
    rw [hak, hg k hk, hv]; unfold chkSlopeOne EX_DEN SCALE_A
    simp only [nmul_eq]
    have h4p : 40000 * (alpha_N[k]! * slopeVal k B J T) = 4 * (10000 * alpha_N[k]! * slopeVal k B J T) := by ring
    cases h : Nat.ble (4000000000 * remE) (40000 * (alpha_N[k]! * slopeVal k B J T))
    · have hlt := ble_false_lt h; rw [h4p] at hlt
      simp [show ¬ (remE * 1000000000 ≤ 10000 * alpha_N[k]! * slopeVal k B J T) by omega]
    · have hle := Nat.le_of_ble_eq_true h; rw [h4p] at hle
      simp [show remE * 1000000000 ≤ 10000 * alpha_N[k]! * slopeVal k B J T by omega]
  have hstep (k : ℕ) (hk : k < 14) (ak v : ℕ) (hak : ak = (Alpha14.ofList alpha_N.toList).get k)
      (hv : v = slopeVal k B J T) (d1 d2 : Bool) (hd : d1 = d2) :
      (bif !(chkSlopeOne ak v (Nat.mul 4000000000 remE)) then false else d1) =
      (decide (remE * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k B J T) && d2) := by
    rw [hc k hk ak v hak hv, hd]; cases decide (remE * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k B J T) <;> rfl
  have h14 : List.range 14 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13] := by decide
  rw [h14]; unfold slopesChkFastP
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  refine hstep 0 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 1 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 2 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 3 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 4 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 5 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 6 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 7 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 8 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 9 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 10 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 11 (by decide) _ _ rfl rfl _ _ ?_
  refine hstep 12 (by decide) _ _ rfl rfl _ _ ?_
  exact hc 13 (by decide) _ _ rfl rfl

private theorem typeAE0CheckV4_anti_r {b_lo j_lo t_lo MA1920 ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ} {a : Alpha14}
    {r r' e0 : ℕ} (hle : r ≤ r')
    (hf : typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e0 = false) :
    typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r' e0 = false := by
  unfold typeAE0CheckV4 at hf ⊢; dsimp only at hf ⊢
  cases hbd : (nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo))
  · rw [hbd] at hf; simp only [Bool.cond_false] at hf ⊢
    cases hsub : Nat.ble (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num))
    · rw [hsub] at hf; simp only [Bool.cond_false] at hf
      have hsub_lt : Nat.mul e0 (Nat.add 10000 ex_num) < Nat.mul r 10000 := ble_false_lt hsub
      have hsub' : Nat.ble (Nat.mul r' 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) = false := by
        simp only [nmul_eq, nadd_eq] at hsub_lt ⊢
        cases h : Nat.ble (r' * 10000) (e0 * (10000 + ex_num))
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      rw [hsub']; simp only [Bool.cond_false]
      have hrem : Nat.sub (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) ≤
          Nat.sub (Nat.mul r' 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) := by
        simp only [nsub_eq, nmul_eq, nadd_eq]; omega
      cases hrj : Nat.beq (Nat.sub J_MAX24000 (Nat.mul e0 j_lo)) 0
      · rw [hrj] at hf; simp only [Bool.cond_false] at hf ⊢
        cases hba : nlt (Nat.mul (evalBALinFast wG0 (Nat.sub B_MAX24000 (Nat.mul e0 b_lo)) (Nat.sub J_MAX24000 (Nat.mul e0 j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 t_lo))) 10000)
            (Nat.mul (Nat.sub (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num))) MA1920)
        · rw [hba] at hf; simp only [Bool.cond_false] at hf
          cases hba' : nlt (Nat.mul (evalBALinFast wG0 (Nat.sub B_MAX24000 (Nat.mul e0 b_lo)) (Nat.sub J_MAX24000 (Nat.mul e0 j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 t_lo))) 10000)
              (Nat.mul (Nat.sub (Nat.mul r' 10000) (Nat.mul e0 (Nat.add 10000 ex_num))) MA1920)
          · simp only [Bool.cond_false]
            have hmono_one (ak v r1 r2 : ℕ) (hr12 : r1 ≤ r2) (h1 : chkSlopeOne ak v r1 = false) :
                chkSlopeOne ak v r2 = false := by
              unfold chkSlopeOne at h1 ⊢
              have hlt := ble_false_lt h1
              cases h2 : Nat.ble r2 (Nat.mul 40000 (Nat.mul ak v))
              · rfl
              · have := Nat.le_of_ble_eq_true h2; omega
            have hmono_sl (B J T r1 r2 : ℕ) (hr12 : r1 ≤ r2) (h1 : slopesChkFastP a B J T r1 = false) :
                slopesChkFastP a B J T r2 = false := by
              unfold slopesChkFastP at h1 ⊢
              have hstep (ak v : ℕ) (d1 d2 : Bool)
                  (hd : d1 = false → d2 = false)
                  (h : (bif !(chkSlopeOne ak v r1) then false else d1) = false) :
                  (bif !(chkSlopeOne ak v r2) then false else d2) = false := by
                cases hc1 : chkSlopeOne ak v r1
                · rw [hmono_one ak v r1 r2 hr12 hc1]; rfl
                · rw [hc1] at h; cases hc2 : chkSlopeOne ak v r2
                  · rfl
                  · exact hd h
              exact hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _
                (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _
                (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hmono_one _ _ r1 r2 hr12))))))))))))) h1
            exact hmono_sl _ _ _ _ _ (Nat.mul_le_mul_left 4000000000 hrem) hf
          · rfl
        · have hba_lt : evalBALinFast wG0 (Nat.sub B_MAX24000 (Nat.mul e0 b_lo)) (Nat.sub J_MAX24000 (Nat.mul e0 j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 t_lo)) * 10000 <
              Nat.sub (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) * MA1920 := by
            rw [nlt_eq] at hba; exact of_decide_eq_true hba
          have hba' : nlt (Nat.mul (evalBALinFast wG0 (Nat.sub B_MAX24000 (Nat.mul e0 b_lo)) (Nat.sub J_MAX24000 (Nat.mul e0 j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 t_lo))) 10000)
              (Nat.mul (Nat.sub (Nat.mul r' 10000) (Nat.mul e0 (Nat.add 10000 ex_num))) MA1920) = true := by
            rw [nlt_eq]; simp only [nmul_eq, decide_eq_true_eq]
            exact lt_of_lt_of_le hba_lt (Nat.mul_le_mul_right MA1920 hrem)
          rw [hba']; rfl
      · rfl
    · rw [hsub] at hf; cases hf
  · rfl

private theorem typeAE0FindV4_succ (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (a : Alpha14)
    (r fuel e0 : ℕ) :
    typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r (fuel + 1) e0 =
    (bif nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo) then none
     else bif typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e0 then some e0
     else typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r fuel (Nat.add e0 1)) := rfl

private theorem typeAE0Find24k_succ (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r fuel e0 : ℕ) :
    typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (fuel + 1) e0 =
    (if B_MAX24000 < e0 * b_lo || J_MAX24000 < e0 * j_lo || T_MAX24000 < e0 * t_lo then none
     else
       let rb := B_MAX24000 - e0 * b_lo
       let rj := J_MAX24000 - e0 * j_lo
       let rt := T_MAX24000 - e0 * t_lo
       let sub := e0 * (EX_DEN + ex_num)
       if r * EX_DEN ≤ sub then some e0
       else
         let remE := r * EX_DEN - sub
         let ok := (0 < rj) && (remE * MA1920 ≤ evalBALin wG0 rb rj rt * EX_DEN) &&
           (List.range 14).all fun k => remE * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k rb rj rt
         if ok then some e0 else typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel (e0 + 1)) := rfl

private theorem helper_bool_eq (rj ba remE MA1920 : ℕ) (sl : Bool) :
    (bif Nat.beq rj 0 then false
     else bif nlt (Nat.mul ba 10000) (Nat.mul remE MA1920) then false
     else sl) =
    (decide (0 < rj) && decide (remE * MA1920 ≤ ba * EX_DEN) && sl) := by
  cases hrj0 : Nat.beq rj 0
  · have hpos : 0 < rj := Nat.pos_of_ne_zero (beq_false_ne hrj0)
    simp only [Bool.cond_false, decide_eq_true hpos, Bool.true_and, nlt_eq]
    unfold EX_DEN
    change (bif decide (ba * 10000 < remE * MA1920) then false else sl) = (decide (remE * MA1920 ≤ ba * 10000) && sl)
    cases hba : decide (ba * 10000 < remE * MA1920)
    · have hle : remE * MA1920 ≤ ba * 10000 := by have := of_decide_eq_false hba; omega
      simp only [Bool.cond_false, decide_eq_true hle, Bool.true_and]
    · have hlt : ba * 10000 < remE * MA1920 := of_decide_eq_true hba
      simp only [Bool.cond_true, decide_eq_false (show ¬ (remE * MA1920 ≤ ba * 10000) by omega), Bool.false_and]
  · have h0 : rj = 0 := beq_true_eq hrj0
    subst h0; simp only [Bool.cond_true, decide_eq_false (show ¬ (0 < 0) by omega), Bool.false_and]

private theorem typeAE0FindV4_eq_find24k {b_lo j_lo t_lo MA1920 ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ}
    {alpha_N : Array ℕ} (hsz : alpha_N.size = 14) (r : ℕ) :
    ∀ fuel e0,
      typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 (Alpha14.ofList alpha_N.toList) r fuel e0 =
      typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel e0 := by
  intro fuel; induction fuel with
  | zero => intro _; rfl
  | succ f ih =>
    intro e0
    rw [typeAE0FindV4_succ, typeAE0Find24k_succ]; dsimp only
    have hbd_eq : (nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo)) =
        (decide (B_MAX24000 < e0 * b_lo) || decide (J_MAX24000 < e0 * j_lo) || decide (T_MAX24000 < e0 * t_lo)) := by
      simp only [nlt_eq]; rfl
    rw [hbd_eq]
    cases hbd : (decide (B_MAX24000 < e0 * b_lo) || decide (J_MAX24000 < e0 * j_lo) || decide (T_MAX24000 < e0 * t_lo))
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      unfold typeAE0CheckV4; dsimp only
      rw [hbd_eq, hbd]; simp only [Bool.cond_false]
      have hsub_eq : Nat.ble (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) = decide (r * EX_DEN ≤ e0 * (EX_DEN + ex_num)) := by
        unfold EX_DEN
        change Nat.ble (r * 10000) (e0 * (10000 + ex_num)) = _
        cases h : Nat.ble (r * 10000) (e0 * (10000 + ex_num))
        · have := ble_false_lt h; exact (decide_eq_false (by omega)).symm
        · have := Nat.le_of_ble_eq_true h; exact (decide_eq_true this).symm
      by_cases hsub : r * EX_DEN ≤ e0 * (EX_DEN + ex_num)
      · have hsub_t : Nat.ble (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) = true := by
          rw [hsub_eq]; exact decide_eq_true hsub
        rw [hsub_t, ite_eq_left hsub]; rfl
      · have hsub_f : Nat.ble (Nat.mul r 10000) (Nat.mul e0 (Nat.add 10000 ex_num)) = false := by
          rw [hsub_eq]; exact decide_eq_false hsub
        rw [hsub_f, ite_eq_right hsub]; simp only [Bool.cond_false]
        have hsl_eq := slopesChkFastP_eq_all14 hsz (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (r * EX_DEN - e0 * (EX_DEN + ex_num))
        change (bif (bif Nat.beq (J_MAX24000 - e0 * j_lo) 0 then false
            else bif nlt (Nat.mul (evalBALinFast wG0 (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo)) 10000)
                (Nat.mul (r * EX_DEN - e0 * (EX_DEN + ex_num)) MA1920) then false
            else slopesChkFastP (Alpha14.ofList alpha_N.toList) (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo)
                (Nat.mul 4000000000 (r * EX_DEN - e0 * (EX_DEN + ex_num)))) then some e0
          else typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 (Alpha14.ofList alpha_N.toList) r f (e0 + 1)) = _
        rw [evalBALinFast_eq, hsl_eq, helper_bool_eq]
        set ok := decide (0 < J_MAX24000 - e0 * j_lo) &&
          decide ((r * EX_DEN - e0 * (EX_DEN + ex_num)) * MA1920 ≤ evalBALin wG0 (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) * EX_DEN) &&
          (List.range 14).all fun k => decide ((r * EX_DEN - e0 * (EX_DEN + ex_num)) * SCALE_A ≤ EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo))
        cases ok
        · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]; exact ih (e0 + 1)
        · simp only [Bool.cond_true, ↓reduceIte]
    · simp only [Bool.cond_true, ↓reduceIte]

private theorem typeAE0FindV4_skip {b_lo j_lo t_lo MA1920 ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ} {a : Alpha14} {r : ℕ} :
    ∀ k fuel e0,
      (∀ e, e0 ≤ e → e < e0 + k → typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e = false) →
      (∀ e, e0 ≤ e → e < e0 + k → ¬ (B_MAX24000 < e * b_lo ∨ J_MAX24000 < e * j_lo ∨ T_MAX24000 < e * t_lo)) →
      typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r (k + fuel) e0 =
      typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r fuel (e0 + k) := by
  intro k; induction k with
  | zero => intro fuel e0 _ _; simp
  | succ k ih =>
    intro fuel e0 hfail hnbd
    rw [show k + 1 + fuel = (k + fuel) + 1 by omega, typeAE0FindV4_succ]
    have hnbd0 := hnbd e0 le_rfl (by omega)
    have hbd : (nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo)) = false := by
      simp only [nlt_eq, nmul_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hbd, hfail e0 le_rfl (by omega)]
    simp only [Bool.cond_false, nadd_eq]
    rw [ih fuel (e0 + 1) (fun e h1 h2 => hfail e (by omega) (by omega)) (fun e h1 h2 => hnbd e (by omega) (by omega)),
        show e0 + 1 + k = e0 + (k + 1) by omega]

private theorem typeAE0FindV4_props {b_lo j_lo t_lo MA1920 ex_num : ℕ} {wG0 : ℕ × ℕ × ℕ} {a : Alpha14} {r : ℕ} :
    ∀ fuel e0 e1,
      typeAE0FindV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r fuel e0 = some e1 →
      e0 ≤ e1 ∧ e1 < e0 + fuel ∧
      (∀ e, e0 ≤ e → e < e1 → typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e = false) ∧
      ¬ (B_MAX24000 < e1 * b_lo ∨ J_MAX24000 < e1 * j_lo ∨ T_MAX24000 < e1 * t_lo) := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro e0 e1 h
    rw [typeAE0FindV4_succ] at h
    cases hbd : (nlt B_MAX24000 (Nat.mul e0 b_lo) || nlt J_MAX24000 (Nat.mul e0 j_lo) || nlt T_MAX24000 (Nat.mul e0 t_lo))
    · rw [hbd] at h; simp only [Bool.cond_false] at h
      have hnbd : ¬ (B_MAX24000 < e0 * b_lo ∨ J_MAX24000 < e0 * j_lo ∨ T_MAX24000 < e0 * t_lo) := by
        simp only [nlt_eq, nmul_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbd; omega
      cases hchk : typeAE0CheckV4 b_lo j_lo t_lo MA1920 ex_num wG0 a r e0
      · rw [hchk] at h; simp only [Bool.cond_false, nadd_eq] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (e0 + 1) e1 h
        refine ⟨by omega, by omega, fun e he1 he2 => ?_, h4⟩
        by_cases he : e = e0
        · subst he; exact hchk
        · exact h3 e (by omega) he2
      · rw [hchk] at h; simp only [Bool.cond_true, Option.some.injEq] at h
        subst h; exact ⟨le_rfl, by omega, fun _ h1 h2 => by omega, hnbd⟩
    · rw [hbd] at h; cases h

private theorem typeALoop24kV4_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} (hwSub : WSubValid24kF wSubF)
    {tile : TileCert} {W_raw W_cap : ℕ}
    (hb_lo_pos : 1 ≤ tile.b_lo) (hj_lo_pos : 1 ≤ tile.j_lo) (ht_lo_pos : 1 ≤ tile.t_lo) (hWcap_pos : 1 ≤ W_cap)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (htlo : tile.t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hWraw : W_raw ≤ ctx.CW) (hM : capW8000 W_cap * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ tile.ex_num * ctx.M)
    (hsz : tile.alpha_N.size = 14)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    let MA1920 := 1920 * capW8000 W_cap * CAP_UNIT
    let g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
    let wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
    ∀ fuel r e0_lo c0_prev tot,
      1 ≤ r → e0_lo ≤ r →
      (∀ e < e0_lo, typeAE0CheckV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 (Alpha14.ofList tile.alpha_N.toList) r e = false) →
      ¬ (B_MAX24000 < e0_lo * tile.b_lo ∨ J_MAX24000 < e0_lo * tile.j_lo ∨ T_MAX24000 < e0_lo * tile.t_lo) →
      c0_prev = (if e0_lo == 0 then S4_24000
        else min S4_24000 (ambUb4Fast (B_MAX24000 - e0_lo * tile.b_lo)
          (J_MAX24000 - e0_lo * tile.j_lo) (T_MAX24000 - e0_lo * tile.t_lo) (e0_lo * tile.b_lo))) →
      (typeALoop24kV4 wSubF tile W_raw MA1920 wG0 (Alpha14.ofList tile.alpha_N.toList) fuel r e0_lo c0_prev tot).2 = true →
      tot + ∑ r' ∈ Finset.Icc r maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤
      (typeALoop24kV4 wSubF tile W_raw MA1920 wG0 (Alpha14.ofList tile.alpha_N.toList) fuel r e0_lo c0_prev tot).1 := by
  dsimp only
  set MA1920 := 1920 * capW8000 W_cap * CAP_UNIT
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [typeALoop24kV4] at h
  | succ f ih =>
    intro r e0_lo c0_prev tot hr1 hle hfail hnbd hc0p hstop
    unfold typeALoop24kV4 at hstop ⊢; dsimp only at hstop ⊢
    have hdim_zero_all : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 →
        ∑ r' ∈ Finset.Icc r maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') = 0 := by
      intro h0
      refine Finset.sum_eq_zero fun r' hr' => ?_
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r') ≤
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr').1))
      omega
    have hwc : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        wCapCountN24kV4 wSubF r W_raw := by
      rw [wCapCountN24kV4_eq, wCapCountN24kF_eq]
      exact wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) hr1 hWraw
    cases hwc0 : Nat.beq (wCapCountN24kV4 wSubF r W_raw) 0
    · rw [hwc0] at hstop; simp only [Bool.cond_false] at hstop ⊢
      have hno_ex : ∀ e, 0 ≤ e → e < 0 + e0_lo → ¬ (B_MAX24000 < e * tile.b_lo ∨ J_MAX24000 < e * tile.j_lo ∨ T_MAX24000 < e * tile.t_lo) := by
        intro e _ he
        have hb := Nat.mul_le_mul_right tile.b_lo (le_of_lt (show e < e0_lo by omega))
        have hj := Nat.mul_le_mul_right tile.j_lo (le_of_lt (show e < e0_lo by omega))
        have ht := Nat.mul_le_mul_right tile.t_lo (le_of_lt (show e < e0_lo by omega))
        omega
      have hfind_eq : typeAE0FindV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 (Alpha14.ofList tile.alpha_N.toList) r (Nat.sub (Nat.add r 1) e0_lo) e0_lo =
          typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r (r + 1) 0 := by
        rw [← typeAE0FindV4_eq_find24k hsz r (r + 1) 0]
        have hsp : r + 1 = e0_lo + Nat.sub (Nat.add r 1) e0_lo := by simp only [nadd_eq, nsub_eq]; omega
        rw [hsp, typeAE0FindV4_skip e0_lo (Nat.sub (Nat.add r 1) e0_lo) 0 (fun e _ he => hfail e (by omega)) hno_ex, Nat.zero_add]
      have hfind_bd := typeAE0Find24k_dim_bound ctx (r := r) hb_lo_pos hj_lo_pos ht_lo_pos hWcap_pos
        hblo hjlo htlo hbhi hjhi hthi hM hex halpha
      rw [hfind_eq] at hstop ⊢
      cases hf : typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r (r + 1) 0 with
      | none =>
        rw [hf] at hfind_bd hstop; rw [hdim_zero_all hfind_bd, add_zero]
      | some e0 =>
        rw [hf] at hfind_bd hstop; dsimp only at hstop ⊢
        have hf' : typeAE0FindV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 (Alpha14.ofList tile.alpha_N.toList) r (Nat.sub (Nat.add r 1) e0_lo) e0_lo = some e0 := by
          rw [hfind_eq, hf]
        obtain ⟨he0_ge, he0_lt, he0_fail, he0_nbd⟩ := typeAE0FindV4_props (Nat.sub (Nat.add r 1) e0_lo) e0_lo e0 hf'
        have hc0_eq : (bif Nat.beq e0 e0_lo then c0_prev
            else bif Nat.beq e0 0 then S4_24000
            else nmin S4_24000 (ambUb4Fast (Nat.sub B_MAX24000 (Nat.mul e0 tile.b_lo))
              (Nat.sub J_MAX24000 (Nat.mul e0 tile.j_lo)) (Nat.sub T_MAX24000 (Nat.mul e0 tile.t_lo)) (Nat.mul e0 tile.b_lo))) =
            (if e0 == 0 then S4_24000
            else min S4_24000 (ambUb4Fast (B_MAX24000 - e0 * tile.b_lo)
              (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))) := by
          cases heq : Nat.beq e0 e0_lo
          · simp only [Bool.cond_false, nmin_eq, nsub_eq, nmul_eq]
            cases h0 : Nat.beq e0 0
            · have h0' : (e0 == 0) = false := h0; simp [h0']
            · have h0' : (e0 == 0) = true := h0; simp [h0']
          · have heq' : e0 = e0_lo := beq_true_eq heq
            subst heq'; exact hc0p
        rw [hc0_eq] at hstop ⊢
        set c0 := if e0 == 0 then S4_24000
          else min S4_24000 (ambUb4Fast (B_MAX24000 - e0 * tile.b_lo)
            (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        have hfind_le_c0 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ c0 := by
          dsimp only [c0]
          by_cases h0 : e0 = 0
          · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hfind_bd ⊢; exact hfind_bd
          · have h0b : (e0 == 0) = false := beq_false_of_ne h0
            simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hfind_bd ⊢
            exact hfind_bd.trans (min_le_min_left _ (ambCount24000_ub4_shift_le_ambUb4Fast _ _ _ _))
        have hdim_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            min (wCapCountN24kV4 wSubF r W_raw) c0 := le_min hwc hfind_le_c0
        simp only [nmin_eq, nadd_eq, nmul_eq] at hstop ⊢
        set c := min (wCapCountN24kV4 wSubF r W_raw) c0
        cases hc : Nat.beq c 0
        · rw [hc] at hstop; simp only [Bool.cond_false] at hstop ⊢
          have he0_lt' : e0 ≤ r := by simp only [nadd_eq, nsub_eq] at he0_lt; omega
          have hfail_next : ∀ r' ≥ r, ∀ e < e0,
              typeAE0CheckV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 (Alpha14.ofList tile.alpha_N.toList) r' e = false := by
            intro r' hr' e he
            refine typeAE0CheckV4_anti_r hr' ?_
            by_cases hlt : e < e0_lo
            · exact hfail e hlt
            · exact he0_fail e (by omega) he
          cases hjmp : (bif Nat.beq c c0 then
              Nat.ble c0 (wCapCountN24kV4 wSubF (r + 15) W_raw) &&
              typeAE0CheckV4 tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 (Alpha14.ofList tile.alpha_N.toList) (r + 15) e0
            else Nat.beq c (wCapCountN24kV4 wSubF (r + 15) W_raw))
          · rw [hjmp] at hstop; simp only [Bool.cond_false] at hstop ⊢
            have hrec := ih (r + 1) e0 c0 (tot + c) (by omega) (by omega) (hfail_next (r + 1) (by omega)) he0_nbd rfl hstop
            have hsp := finrank_Icc_split_le ctx (step := 1) (by omega) hdim_le
            omega
          · rw [hjmp] at hstop; simp only [Bool.cond_true] at hstop ⊢
            have hrec := ih (r + 16) e0 c0 (tot + 16 * c) (by omega) (by omega) (hfail_next (r + 16) (by omega)) he0_nbd rfl hstop
            have hsp := finrank_Icc_split_le ctx (step := 16) (by omega) hdim_le
            omega
        · rw [hc] at hstop; simp only [Bool.cond_true] at hstop ⊢
          have h0 : c = 0 := beq_true_eq hc
          rw [hdim_zero_all (by omega), add_zero]
    · rw [hwc0] at hstop; simp only [Bool.cond_true] at hstop ⊢
      have h0 : wCapCountN24kV4 wSubF r W_raw = 0 := beq_true_eq hwc0
      rw [hdim_zero_all (by omega), add_zero]

/-- Main soundness theorem for `checkTileCert24kV4` at locked `shift = 1` (`capW24k ctx.CW * CAP_UNIT ≤ ctx.M` → `< NEED_EFF_SHIFT1`). -/
theorem checkTileCert24kV4_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {unpack : List ℕ → List ℕ} {t34Top32 : ℕ → ℕ}
    {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {b2F : ℕ → ℕ × ℕ × ℕ × ℕ} {b2Size : ℕ}
    {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24kF wSubF) (hb2Tab : B2TabValid24kF b2F b2Size)
    (hb2_bounds : ∀ i < b2Size,
      (b2F i).1 ≤ B_MAX24000 ∧ (b2F i).2.1 ≤ J_MAX24000 ∧ (b2F i).2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_CAP_EFF_MAX) gOwnRow)
    (hM_cap : capW24k ctx.CW * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert24kV4 unpack t34Top32 wSubF b2F b2Size gOwnRow tile = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_SHIFT1 := by
  unfold checkTileCert24kV4 at hchk; dsimp only at hchk
  have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
      tile.t_lo == 0 || tile.t_hi > 22) = true := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hvalid] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
  have htlo_pos : 1 ≤ tile.t_lo := by omega
  have hthi22 : tile.t_hi ≤ 22 := by omega
  simp only [nmin_eq, baLinWeightsFast_eq] at hchk
  set W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  set W_lo := min W_raw W_CAP_EFF_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_raw, W_CAP_EFF_MAX]; omega
  have hWlo_551 : W_lo ≤ W_CAP_EFF_MAX := min_le_right _ _
  have hWraw_le : W_raw ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; dsimp [W_raw]; omega
  have hWlo_le : W_lo ≤ ctx.CW := (min_le_left _ _).trans hWraw_le
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M :=
    (Nat.mul_le_mul_right _ (capW8000_le_capW24k_of_le_551 hWlo_551 hWlo_le)).trans hM_cap
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram
      · exfalso; exact hgram_ok (by simp [hb])
      · rfl
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_fast, halpha_fast⟩, hmain_chk⟩ := hchk
  have hex_chk : checkExNumN W_lo W_hi tile.t_lo g0B (mkBAGram g0B) tile.ex_num = true :=
    checkExNumNFast_imp hex_fast
  rw [capW8000F_eq] at halpha_fast hmain_chk
  obtain ⟨hsz_a, hak_pos, halpha⟩ :=
    checkAlphaAllN24kFast_sound ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_fast
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  by_cases htypeA : tile.isTypeA = true
  · rw [ite_eq_left htypeA] at hmain_chk
    unfold checkTypeAN24kV4 at hmain_chk
    have hmul_eq : Nat.mul (Nat.mul 1920 (capW8000 W_lo)) CAP_UNIT = 1920 * capW8000 W_lo * CAP_UNIT := rfl
    rw [hmul_eq] at hmain_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hsum := typeALoop24kV4_sound ctx hwSub hblo_pos hjlo_pos htlo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hWraw_le hM hex hsz_a halpha
      2000 3 0 S4_24000 0 (by omega) (by omega) (fun _ h => by omega) (by simp) (by rfl) hmain_chk.1
    rw [zero_add] at hsum; exact hsum.trans_lt hmain_chk.2
  · rw [ite_eq_right htypeA] at hmain_chk
    unfold checkTypeBN24kV4 at hmain_chk; dsimp only at hmain_chk
    split_ifs at hmain_chk with hbps_neg
    have hbps_ok : (tile.bps.toList.all fun bp =>
        let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
        (3 ≤ r) &&
        if 0 ≤ b2i then
          let box := b2F b2i.toNat
          let dim2 := box.2.2.2 + Nr - S4_24000
          let W_r_need := (r * W_lo + 1) / 2
          (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
          match checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
              (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N (Alpha14.ofList tile.alpha_N.toList)
              (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
                (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
              r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
              65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
          | some _ => true
          | none => false
        else if 0 ≤ subi then
          let box := b2F subi.toNat
          (subi.toNat < b2Size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
          !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
            box.1 box.2.1 box.2.2.1 (4 * r) r)
        else if Nr == 0 then
          !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
            B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
        else wCapCountN24kF wSubF r W_raw ≤ Nr) = true :=
      Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hbps_sound : ∀ bp ∈ tile.bps.toList,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
      intro bp hbp
      have hok := List.all_eq_true.mp hbps_ok bp hbp
      dsimp only at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hr1, hbranch⟩ := hok
      set r := bp.1; set Nr := bp.2.1; set b2i := bp.2.2.1; set subi := bp.2.2.2.1; set ws := bp.2.2.2.2
      by_cases hb2i : 0 ≤ b2i
      · rw [ite_eq_left hb2i] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
        set box := b2F b2i.toNat
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
        have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
        by_contra hgt; push Not at hgt
        set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
        set B2 := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1
        set W2 := W ⊓ B2
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k) (W := W) (B₂ := B2)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        set dim2 := box.2.2.2 + Nr - S4_24000
        have hW2_dim : dim2 ≤ Module.finrank k W2 := by
          have hW_gt : Nr < Module.finrank k W := hgt
          have hgr' : Module.finrank k W + box.2.2.2 ≤ S4_24000 + Module.finrank k W2 := hgr
          omega
        have hW2_nz : ∃ f ∈ W2, f ≠ 0 := by
          have hne_bot : W2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hW2_dim; omega
          by_contra hno; push Not at hno; exact hne_bot (eq_bot_iff.mpr hno)
        obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
        set U := quotientSubmodule W2 h
        have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
        have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU => ⟨hqU.2, hqU.1.2⟩
        have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := fun q hqU hq0 =>
          exists_coprime_in_submodule_infinite hU_cop hqU hq0
        have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
        obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
          by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
        have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
        have hsm0 := shape4_mul_eq hh0 hq0_ne
        have hh_le_b : (shape4 h).b ≤ box.1 := by have := hsm0.1; omega
        have hh_le_j : (shape4 h).j ≤ box.2.1 := by have := hsm0.2.1; omega
        have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by have := hsm0.2.2; omega
        have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
          have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
          calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
            _ = 4 * r * ctx.M := by ring
        cases hres : checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            (Alpha14.ofList tile.alpha_N.toList)
            (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
              (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
            65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
        | none => rw [hres] at hstream; cases hstream
        | some out =>
          exact checkBC8_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex hsz_a hak_pos halpha hr1 (by omega)
            hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) out hres
            (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
      rw [ite_eq_right hb2i] at hbranch
      by_cases hsubi : 0 ≤ subi
      · rw [ite_eq_left hsubi] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
        obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf_fast⟩ := hbranch
        have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
        set box := b2F subi.toNat
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
        have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
        have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
            jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨⟨_, hfr⟩, hfb⟩; by_contra hf0
          have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k)
          (W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          (B₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        omega
      rw [ite_eq_right hsubi] at hbranch
      by_cases hNr0 : (Nr == 0) = true
      · rw [ite_eq_left hNr0] at hbranch
        have hcf_fast : canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
            B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by simpa [Bool.not_eq_true'] using hbranch
        have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
        have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
          rw [eq_bot_iff]; intro f ⟨hfB, hfr⟩; by_contra hf0
          have hfb : (shape4 f).b ≤ B_MAX24000 := by
            simp only [shape4, MvPolynomial.totalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
            have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
            rw [hg]; exact this
          have hfj : (shape4 f).j ≤ J_MAX24000 := by
            simp only [shape4, MvPolynomial.weightedTotalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
            have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
            rw [ho]; exact this
          have hft : (shape4 f).t ≤ T_MAX24000 := by
            simp only [shape4, MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        rw [hbot, finrank_bot]; exact Nat.zero_le _
      · rw [ite_eq_right hNr0] at hbranch
        rw [wCapCountN24kF_eq] at hbranch
        exact (wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) (by omega) hWraw_le).trans (of_decide_eq_true hbranch)
    have hS4_all : ∀ r ≥ 3, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
      intro r _
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
    have hsum := typeBLoop24kV4_sound ctx hwSub hWraw_le 1500 3 tile.bps.toList S4_24000 0 (by omega) hbps_sound hS4_all hmain_chk.1
    rw [zero_add] at hsum; exact hsum.trans_lt hmain_chk.2

end Koala6978.Jet4.Subcase2bSound24k_V4

end
