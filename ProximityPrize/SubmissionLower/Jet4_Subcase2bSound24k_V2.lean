import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option autoImplicit false
set_option Elab.async false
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
