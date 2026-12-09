import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Subcase2bPers24Base

open Finset
open K1_13 (Shape InBox)
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp gradeWeight oldWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns capped_card mem_cappedColumns)
open Koala6978.Jet4.Row4Bank24000 (cap24000 cap24000_antitone jetExponents24000 jetExponents24000_finite
  jetColumns24000 jetColumns24000_card symCount24000 layerNeed24000 maxOrder24000)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open scoped BigOperators

abbrev S4_24000 : ℕ := 1911342284634230
abbrev B_MAX24000 : ℕ := 32160
abbrev J_MAX24000 : ℕ := 13920
abbrev T_MAX24000 : ℕ := 4320
abbrev Q0_24000 : ℕ := 28800

abbrev PERS24_TARGET : ℕ := 27371
abbrev PERS24_W_KILL : ℕ := 552
abbrev PERS24_SB : ℕ := 120
abbrev PERS24_SJ : ℕ := 30
abbrev PERS24_PAD : ℕ := 264
abbrev PERS24_VSTEP : ℕ := 600
abbrev PERS24_NV : ℕ := 175
abbrev PERS24_WSTEP : ℕ := 750
abbrev PERS24_NW : ℕ := 193

private theorem cappedCount_nonneg (d u cap : ℕ) :
    0 ≤ cappedCount (d : ℤ) (u : ℤ) (cap : ℤ) := by
  rw [← capped_card K1_13_2_2_2.proof]; exact Nat.cast_nonneg _

noncomputable def fitsBox24000 (B J T : ℕ) (m : JetExp) : Bool :=
  decide (m.weight gradeWeight ≤ B ∧ m.weight oldWeight ≤ J ∧ m 3 ≤ T)

noncomputable def ambCount24000 (B J T : ℕ) : ℕ :=
  (jetColumns24000.filter (fun m => fitsBox24000 B J T m)).card

theorem ambCount24000_mono {B₁ B₂ J₁ J₂ T₁ T₂ : ℕ}
    (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂) (hT : T₁ ≤ T₂) :
    ambCount24000 B₁ J₁ T₁ ≤ ambCount24000 B₂ J₂ T₂ := by
  unfold ambCount24000
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, fitsBox24000, decide_eq_true_eq] at hm ⊢
  exact ⟨hm.1, hm.2.1.trans hB, hm.2.2.1.trans hJ, hm.2.2.2.trans hT⟩

theorem ambCount24000_le_S4 (B J T : ℕ) : ambCount24000 B J T ≤ S4_24000 := by
  unfold ambCount24000
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq jetColumns24000_card)

theorem ambCount24000_clamp (B J T : ℕ) :
    ambCount24000 B J T = ambCount24000 (min B 32160) (min J 13920) (min T 4320) := by
  unfold ambCount24000
  congr 1; ext m
  simp only [Finset.mem_filter, fitsBox24000, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, h1, h2, h3⟩
    have hex := jetExponents24000_finite.mem_toFinset.mp hm
    exact ⟨hm, le_min h1 hex.1, le_min h2 hex.2.1, le_min h3 hex.2.2.1⟩
  · rintro ⟨hm, h1, h2, h3⟩
    exact ⟨hm, h1.trans (min_le_left _ _), h2.trans (min_le_left _ _), h3.trans (min_le_left _ _)⟩


theorem ambCount24000_eq_sum (B J T : ℕ) (hB : B ≤ 32160) (hJ : J ≤ 13920) (hT : T ≤ 4320) :
    (ambCount24000 B J T : ℤ) =
      ∑ q ∈ Finset.range (B + 1), cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (J : ℤ) (T : ℤ) := by
  let S := jetColumns24000.filter (fun m => fitsBox24000 B J T m)
  let Tuples : Finset (Σ _ : ℕ, JetExp) :=
    (Finset.range (B + 1)).sigma fun q => cappedColumns ((min q (cap24000 q) : ℕ) : ℤ) (J : ℤ) (T : ℤ)
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  let mkExp (a0 a1 a2 a3 : ℕ) : JetExp := Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
  have hmk0 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 0 = a0 := rfl
  have hmk1 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 1 = a1 := rfl
  have hmk2 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 2 = a2 := rfl
  have hmk3 (a0 a1 a2 a3 : ℕ) : mkExp a0 a1 a2 a3 3 = a3 := rfl
  let trim (q : ℕ) (m : JetExp) : JetExp := mkExp (min q (cap24000 q) - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
  let fill (q : ℕ) (m : JetExp) : JetExp := mkExp (q - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
  have hcard : S.card = Tuples.card := by
    refine Finset.card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
      (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [S, Finset.mem_filter, fitsBox24000, decide_eq_true_eq] at hm
      have hex := jetExponents24000_finite.mem_toFinset.mp hm.1
      have hq : m.weight gradeWeight < B + 1 := Nat.lt_succ_of_le hm.2.1
      have hdiff : m 1 + m 2 + m 3 ≤ min (m.weight gradeWeight) (cap24000 (m.weight gradeWeight)) := by
        have h1 : m 1 + m 2 + m 3 ≤ m.weight gradeWeight := by rw [hsumG]; omega
        exact le_min h1 hex.2.2.2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
      rw [mem_cappedColumns, mem_cumulativeColumns]
      have htG : (trim (m.weight gradeWeight) m).weight gradeWeight =
          min (m.weight gradeWeight) (cap24000 (m.weight gradeWeight)) := by
        rw [hsumG]; simp only [trim, hmk0, hmk1, hmk2, hmk3]; omega
      have htO : (trim (m.weight gradeWeight) m).weight oldWeight = m.weight oldWeight := by
        rw [hsumO, hsumO]; simp only [trim, hmk1, hmk2, hmk3]
      have ht3 : (trim (m.weight gradeWeight) m) 3 = m 3 := hmk3 _ _ _ _
      exact ⟨⟨by exact_mod_cast htG, by rw [htO]; exact_mod_cast hm.2.2.1⟩,
        by rw [ht3]; exact_mod_cast hm.2.2.2⟩
    · rintro ⟨q, m⟩ hu
      have hq : q < B + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hu).1
      have hm := (Finset.mem_sigma.mp hu).2
      rw [mem_cappedColumns, mem_cumulativeColumns] at hm
      have hmG : m.weight gradeWeight = min q (cap24000 q) := by exact_mod_cast hm.1.1
      have hmO : m.weight oldWeight ≤ J := by exact_mod_cast hm.1.2
      have hm3 : m 3 ≤ T := by exact_mod_cast hm.2
      have hdiff : m 1 + m 2 + m 3 ≤ min q (cap24000 q) := by rw [← hmG, hsumG]; omega
      have hfG : (fill q m).weight gradeWeight = q := by
        rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
      have hfO : (fill q m).weight oldWeight = m.weight oldWeight := by
        rw [hsumO, hsumO]; simp only [fill, hmk1, hmk2, hmk3]
      have hf3 : (fill q m) 3 = m 3 := hmk3 _ _ _ _
      have hfD : (fill q m) 1 + (fill q m) 2 + (fill q m) 3 = m 1 + m 2 + m 3 := by
        simp only [fill, hmk1, hmk2, hmk3]
      simp only [S, Finset.mem_filter, fitsBox24000, decide_eq_true_eq]
      refine ⟨jetExponents24000_finite.mem_toFinset.mpr ?_, by omega, by omega, by omega⟩
      exact ⟨by omega, by omega, by omega, by rw [hfG, hfD]; exact hdiff.trans (min_le_right _ _)⟩
    · intro m hm
      simp only [S, Finset.mem_filter] at hm
      ext i
      fin_cases i
      · change (fill (m.weight gradeWeight) (trim (m.weight gradeWeight) m)) 0 = m 0
        simp only [fill, trim, hmk0, hmk1, hmk2, hmk3]; rw [hsumG]; omega
      · exact hmk1 _ _ _ _
      · exact hmk2 _ _ _ _
      · exact hmk3 _ _ _ _
    · rintro ⟨q, m⟩ hu
      have hm := (Finset.mem_sigma.mp hu).2
      rw [mem_cappedColumns, mem_cumulativeColumns] at hm
      have hmG : m.weight gradeWeight = min q (cap24000 q) := by exact_mod_cast hm.1.1
      have hdiff : m 1 + m 2 + m 3 ≤ min q (cap24000 q) := by rw [← hmG, hsumG]; omega
      have hfG : (fill q m).weight gradeWeight = q := by
        rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
      refine Sigma.ext hfG ?_
      apply heq_of_eq
      rw [hfG]
      ext i
      fin_cases i
      · change (trim q (fill q m)) 0 = m 0
        simp only [trim, fill, hmk0, hmk1, hmk2, hmk3]; rw [hsumG] at hmG; omega
      · exact hmk1 _ _ _ _
      · exact hmk2 _ _ _ _
      · exact hmk3 _ _ _ _
  change (S.card : ℤ) = _
  rw [hcard, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q _ => capped_card K1_13_2_2_2.proof _ _ _


theorem exact4dO1Raw_eq_ambCount24000 (b j t : ℕ)
    (hb : b ≤ 32160) (hj : j ≤ 13920) (ht : t ≤ 4320)
    (hjb : j ≤ b) (hcap : ∀ q ≤ b, j ≤ cap24000 q) :
    exact4dO1_8000 b j t = ambCount24000 b j t := by
  let K := min (min t b) (j / 3) + 1
  let fib (k : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.range ((j - 3 * k) / 2 + 1)).sigma fun m2 =>
      (Finset.range (j - 3 * k - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (b - k - m2 - m1 + 1)
  let dom : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range K).sigma fib
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  have hcard : ambCount24000 b j t = dom.card := by
    unfold ambCount24000
    refine Finset.card_bij (fun m _ => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, fitsBox24000, decide_eq_true_eq] at hm
      have hG := hm.2.1; rw [hsumG] at hG
      have hO := hm.2.2.1; rw [hsumO] at hO
      have h3 := hm.2.2.2
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro m₁ _ m₂ _ heq
      ext i
      fin_cases i
      · exact congrArg (fun x => x.2.2.2) heq
      · exact congrArg (fun x => x.2.2.1) heq
      · exact congrArg (fun x => x.2.1) heq
      · exact congrArg (fun x => x.1) heq
    · rintro ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩ hmem
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range] at hmem
      obtain ⟨hm3, hm2, hm1, hm0⟩ := hmem
      let m : JetExp := Finsupp.equivFunOnFinite.symm ![m0, m1, m2, m3]
      have h0 : m 0 = m0 := rfl
      have h1 : m 1 = m1 := rfl
      have h2 : m 2 = m2 := rfl
      have h3 : m 3 = m3 := rfl
      have hmG : m.weight gradeWeight = m0 + m1 + m2 + m3 := by rw [hsumG, h0, h1, h2, h3]
      have hmO : m.weight oldWeight = m1 + 2 * m2 + 3 * m3 := by rw [hsumO, h1, h2, h3]
      have hq : m0 + m1 + m2 + m3 ≤ b := by omega
      have hcapm : m1 + m2 + m3 ≤ cap24000 (m0 + m1 + m2 + m3) := by
        have h1' : m1 + m2 + m3 ≤ j := by omega
        exact h1'.trans (hcap _ hq)
      refine ⟨m, ?_, by simp only [h0, h1, h2, h3]⟩
      simp only [Finset.mem_filter, fitsBox24000, decide_eq_true_eq]
      refine ⟨jetExponents24000_finite.mem_toFinset.mpr ⟨by omega, by omega, by rw [h3]; omega, ?_⟩,
        by omega, by omega, by rw [h3]; omega⟩
      rw [hmG, h1, h2, h3]; exact hcapm
  have hstrip : ∀ k ∈ Finset.range K,
      8 * ((fib k).card : ℤ) =
        (2 * ((b - k : ℕ) : ℤ) - ((j - 3 * k : ℕ) : ℤ) + 2) *
          ((((j - 3 * k : ℕ) : ℤ) + 2) ^ 2 - (((j - 3 * k) % 2 : ℕ) : ℤ)) := by
    intro k hk
    have hk' : k < K := Finset.mem_range.mp hk
    have hjbk : j - 3 * k ≤ b - k := by omega
    have h1 : (fib k).card =
        ∑ m2 ∈ Finset.range ((j - 3 * k) / 2 + 1),
          ∑ m1 ∈ Finset.range (j - 3 * k - 2 * m2 + 1), (b - k - m2 - m1 + 1) := by
      simp [fib, Finset.card_sigma, Finset.card_range]
    set B' := b - k
    set J' := j - 3 * k
    rw [h1]
    have hinner (m2 : ℕ) (hm2 : m2 ∈ Finset.range (J' / 2 + 1)) :
        2 * ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1), (B' - m2 - m1 + 1) =
          (J' - 2 * m2 + 1) * (2 * B' - J' + 2) := by
      have hm2' : 2 * m2 ≤ J' := by have := Finset.mem_range.mp hm2; omega
      set R := J' - 2 * m2
      have hsum : ∑ m1 ∈ Finset.range (R + 1), (B' - m2 - m1 + 1) =
          ∑ u ∈ Finset.range (R + 1), ((B' - m2 - R + 1) + u) := by
        refine Finset.sum_bij (fun m1 _ => R - m1) ?_ ?_ ?_ ?_
        · intro m1 hm1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm1; omega)
        · intro x hx y hy hxy; have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy; omega
        · intro u hu; exact ⟨R - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
            by have := Finset.mem_range.mp hu; omega⟩
        · intro m1 hm1; have := Finset.mem_range.mp hm1; omega
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_range_id]
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (R + 1)).two_dvd
      simp only [Nat.add_sub_cancel] at hc
      have hdiv : (R + 1) * R / 2 = c := by
        rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
      rw [show R + 1 - 1 = R from rfl, hdiv]
      have h2 : 2 * ((R + 1) * (B' - m2 - R + 1) + c) = (R + 1) * (2 * (B' - m2 - R + 1) + R) := by
        calc _ = 2 * ((R + 1) * (B' - m2 - R + 1)) + 2 * c := by ring
          _ = 2 * ((R + 1) * (B' - m2 - R + 1)) + (R + 1) * R := by rw [← hc]
          _ = _ := by ring
      rw [h2]; congr 1; omega
    have h2sum : 2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) =
        (∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl hinner
    have hodd_sum : 4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) + J' % 2 = (J' + 2) ^ 2 := by
      have hex : ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) =
          (J' / 2 + 1) * (J' + 1 - J' / 2) := by
        have hstep : ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) +
            2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), m2 =
            ∑ _ ∈ Finset.range (J' / 2 + 1), (J' + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m2 hm2 => by have := Finset.mem_range.mp hm2; omega
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id] at hstep
        obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self (J' / 2 + 1)).two_dvd
        simp only [Nat.add_sub_cancel] at hc
        have hdiv : (J' / 2 + 1) * (J' / 2) / 2 = c := by
          rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
        rw [show J' / 2 + 1 - 1 = J' / 2 from rfl, hdiv] at hstep
        have hmul : (J' / 2 + 1) * (J' + 1) = (J' / 2 + 1) * (J' + 1 - J' / 2) + (J' / 2 + 1) * (J' / 2) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      rw [hex]
      set q := J' / 2
      have hqdef : 2 * q + J' % 2 = J' := Nat.div_add_mod J' 2
      rcases (show J' % 2 = 0 ∨ J' % 2 = 1 by omega) with h | h
      · have hJ' : J' = 2 * q := by omega
        have h1' : J' + 1 - q = q + 1 := by omega
        rw [h1', h]; have : (J' + 2) ^ 2 = 4 * ((q + 1) * (q + 1)) := by rw [hJ']; ring
        omega
      · have hJ' : J' = 2 * q + 1 := by omega
        have h1' : J' + 1 - q = q + 2 := by omega
        rw [h1', h]; have : (J' + 2) ^ 2 = 4 * ((q + 1) * (q + 2)) + 1 := by rw [hJ']; ring
        omega
    have h8eq : 8 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) =
        (4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
      calc _ = 4 * (2 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
              (B' - m2 - m1 + 1)) := by ring
        _ = (4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1)) * (2 * B' - J' + 2) := by
              rw [h2sum]; ring
    have h4z : ((4 * ∑ m2 ∈ Finset.range (J' / 2 + 1), (J' - 2 * m2 + 1) : ℕ) : ℤ) =
        (((J' + 2) ^ 2 : ℕ) : ℤ) - ((J' % 2 : ℕ) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hodd_sum; rw [Nat.cast_add] at this; linarith
    have hcast : (((2 * B' - J' + 2) : ℕ) : ℤ) = 2 * (B' : ℤ) - (J' : ℤ) + 2 := by omega
    have h8z : ((8 * ∑ m2 ∈ Finset.range (J' / 2 + 1), ∑ m1 ∈ Finset.range (J' - 2 * m2 + 1),
        (B' - m2 - m1 + 1) : ℕ) : ℤ) =
        (((2 * B' - J' + 2 : ℕ) : ℤ)) * (((J' + 2) ^ 2 : ℕ) - (J' % 2 : ℕ)) := by
      rw [h8eq, Nat.cast_mul, h4z]; ring
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, hcast] using h8z
  have hKpos : 0 < K := Nat.succ_pos _
  have hs1 : (∑ k ∈ Finset.range K, (k : ℤ)) = ((K * (K - 1) / 2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  have hs2 : 6 * (∑ k ∈ Finset.range K, (k : ℤ) ^ 2) = (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) := by
    clear hcard hstrip hKpos
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hs3 : 4 * (∑ k ∈ Finset.range K, (k : ℤ) ^ 3) = ((K : ℤ) * ((K : ℤ) - 1)) ^ 2 := by
    clear hcard hstrip hKpos
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hodd : ∑ k ∈ Finset.range K, ((2 * b + 2 - j + k) * ((j + k) % 2)) =
      (2 * b + 2 - j) * ((K + j % 2) / 2) +
        ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1) := by
    clear hcard hstrip hKpos hs1 hs2 hs3
    induction K with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases (show (j + n) % 2 = 0 ∨ (j + n) % 2 = 1 by omega) with hev | hodd'
      · have hc : (n + 1 + j % 2) / 2 = (n + j % 2) / 2 := by omega
        rw [hev, hc]; simp
      · set c := (n + j % 2) / 2
        set r := 1 - j % 2
        have hc1 : (n + 1 + j % 2) / 2 = c + 1 := by omega
        have hneq : n = 2 * c + r := by omega
        rw [hodd', hc1, mul_one]
        have hstep : (c + 1) * (r + (c + 1) - 1) = c * (r + c - 1) + n := by
          rcases Nat.eq_zero_or_pos c with hc0 | hcpos
          · rw [hc0] at hneq ⊢
            have e0 : r + (0 + 1) - 1 = r := by omega
            rw [e0]; omega
          · obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
            rw [hc'] at hneq ⊢
            have e1 : r + (c' + 1 + 1) - 1 = r + c' + 1 := by omega
            have e2 : r + (c' + 1) - 1 = r + c' := by omega
            rw [e1, e2, hneq]; ring
        rw [hstep, Nat.mul_add, mul_one]; omega
  have h8dom : 8 * (dom.card : ℤ) =
      ∑ k ∈ Finset.range K,
        ((2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) -
          (((2 * b + 2 - j + k) * ((j + k) % 2) : ℕ) : ℤ)) := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    rw [hstrip k hk]
    have h1 : ((b - k : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by omega
    have h2 : ((j - 3 * k : ℕ) : ℤ) = (j : ℤ) - 3 * (k : ℤ) := by omega
    have h3 : (j - 3 * k) % 2 = (j + k) % 2 := by omega
    have h4 : ((2 * b + 2 - j + k : ℕ) : ℤ) = 2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ) := by omega
    rw [h1, h2, h3, Nat.cast_mul, h4]; ring
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hodd] at h8dom
  have hd2z : ((K * (K - 1) * (2 * K - 1) / 6 : ℕ) : ℤ) = ∑ k ∈ Finset.range K, (k : ℤ) ^ 2 := by
    have hKcast : ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) = (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hKpos, Nat.cast_sub (by omega : 1 ≤ 2 * K),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h6 : 6 ∣ K * (K - 1) * (2 * K - 1) := by
      have h6z : (6 : ℤ) ∣ ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) :=
        ⟨∑ k ∈ Finset.range K, (k : ℤ) ^ 2, by linarith⟩
      exact Int.ofNat_dvd.mp h6z
    obtain ⟨c, hc⟩ := h6
    have hdiv : K * (K - 1) * (2 * K - 1) / 6 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 6)]
    rw [hdiv]
    have hcz : (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) = 6 * (c : ℤ) := by
      have : ((K * (K - 1) * (2 * K - 1) : ℕ) : ℤ) = 6 * (c : ℤ) := by exact_mod_cast hc
      linarith
    linarith
  have hd3z : (((K * (K - 1) / 2) * (K * (K - 1) / 2) : ℕ) : ℤ) = ∑ k ∈ Finset.range K, (k : ℤ) ^ 3 := by
    have hsq : 4 * (((K * (K - 1) / 2 : ℕ) : ℤ) ^ 2) = ((K : ℤ) * ((K : ℤ) - 1)) ^ 2 := by
      obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self K).two_dvd
      have hdiv : K * (K - 1) / 2 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
      rw [hdiv]
      have hcz : (K : ℤ) * ((K : ℤ) - 1) = 2 * (c : ℤ) := by
        have : ((K * (K - 1) : ℕ) : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
        rw [Nat.cast_mul, Nat.cast_sub hKpos, Nat.cast_one] at this; exact this
      rw [hcz]; ring
    rw [Nat.cast_mul, ← sq]; linarith
  have hpoly : ∑ k ∈ Finset.range K,
      (2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) =
      (((2 * b + 2) * ((j + 2) * (j + 2)) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (K * (K - 1) / 2) +
        9 * (2 * b + 2) * (K * (K - 1) * (2 * K - 1) / 6) + 9 * ((K * (K - 1) / 2) * (K * (K - 1) / 2)) : ℕ) : ℤ) -
      (((j * ((j + 2) * (j + 2)) * K + 6 * (2 * b + 2) * (j + 2) * (K * (K - 1) / 2) +
        (9 * j + 6 * (j + 2)) * (K * (K - 1) * (2 * K - 1) / 6) : ℕ) : ℤ)) := by
    have hexp : ∀ k ∈ Finset.range K,
        (2 * (b : ℤ) - (j : ℤ) + 2 + (k : ℤ)) * (((j : ℤ) + 2 - 3 * (k : ℤ)) ^ 2) =
        ((2 * (b : ℤ) + 2) * ((j : ℤ) + 2) ^ 2 - (j : ℤ) * ((j : ℤ) + 2) ^ 2) +
        (((j : ℤ) + 2) ^ 2 + 6 * (j : ℤ) * ((j : ℤ) + 2) - 6 * (2 * (b : ℤ) + 2) * ((j : ℤ) + 2)) * (k : ℤ) +
        (9 * (2 * (b : ℤ) + 2) - (9 * (j : ℤ) + 6 * ((j : ℤ) + 2))) * (k : ℤ) ^ 2 +
        9 * (k : ℤ) ^ 3 := fun k _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hs1, ← hd2z, ← hd3z]
    push_cast; ring
  rw [hpoly] at h8dom
  rw [hcard]
  unfold exact4dO1_8000
  dsimp only
  change (((2 * b + 2) * ((j + 2) * (j + 2)) * K + ((j + 2) * (j + 2) + 6 * j * (j + 2)) * (K * (K - 1) / 2) +
      9 * (2 * b + 2) * (K * (K - 1) * (2 * K - 1) / 6) + 9 * ((K * (K - 1) / 2) * (K * (K - 1) / 2))) -
    (j * ((j + 2) * (j + 2)) * K + 6 * (2 * b + 2) * (j + 2) * (K * (K - 1) / 2) +
      (9 * j + 6 * (j + 2)) * (K * (K - 1) * (2 * K - 1) / 6)) -
    ((2 * b + 2 - j) * ((K + j % 2) / 2) +
      ((K + j % 2) / 2) * (1 - j % 2 + (K + j % 2) / 2 - 1))) / 8 = dom.card
  omega


/-- Pure `O(1)` 8-block Riemann upper sum on `[q2 + 1 .. B]` for antitone `cap24000`. -/
def taperSumUB24 (q2 B J T : ℕ) : ℕ :=
  if B ≤ q2 then 0
  else
    let rem := B - q2
    let nblk := min rem 8
    (List.range nblk).foldl (fun acc i =>
      let prev := q2 + (rem * i) / nblk
      let cur := q2 + (rem * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure (cap24000 (prev + 1)) J T) 0

/-- Pure `O(1)` 8-block Riemann lower sum on `[q2 + 1 .. B]` for antitone `cap24000`. -/
def taperSumLB24 (q2 B J T : ℕ) : ℕ :=
  if B ≤ q2 then 0
  else
    let rem := B - q2
    let nblk := min rem 8
    (List.range nblk).foldl (fun acc i =>
      let prev := q2 + (rem * i) / nblk
      let cur := q2 + (rem * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure (cap24000 cur) J T) 0

/-- Pure `O(1)` 8-block Riemann upper sum on `[0 .. B]` when `B < J` (`cap24000 q = 13920 ≥ q`). -/
def flatSmallUB24 (B J T : ℕ) : ℕ :=
  let c0 := cappedNatPure 0 J T
  if B == 0 then c0
  else
    let nblk := min B 8
    (List.range nblk).foldl (fun acc i =>
      let prev := (B * i) / nblk
      let cur := (B * (i + 1)) / nblk
      acc + (cur - prev) * cappedNatPure cur J T) c0

/-- Pure `O(1)` 8-block Riemann UPPER bound on `ambCount24000 B J T`. -/
def ambCount24000_ub (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min J 13920
  let Tt := min T 4320
  if Bb < Jj then
    min (flatSmallUB24 Bb Jj Tt) S4_24000
  else
    let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
    let q2 := min Bb qFlat
    min (exact4dO1_8000 q2 Jj Tt + taperSumUB24 q2 Bb Jj Tt) S4_24000

/-- Pure `O(1)` 8-block Riemann LOWER bound on `ambCount24000 B J T`. -/
def ambCount24000_lb (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min (min J 13920) Bb
  let Tt := min T 4320
  let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
  let q2 := min Bb qFlat
  exact4dO1_8000 q2 Jj Tt + taperSumLB24 q2 Bb Jj Tt

private theorem riemann_blocks_sum_antitone (f : ℕ → ℕ) (hf : Antitone f) (q2 B nblk : ℕ)
    (hn : 0 < nblk) (hB : q2 ≤ B) :
    (∑ q ∈ Finset.Ioc q2 B, f q) ≤
      (List.range nblk).foldl (fun acc i =>
        let prev := q2 + ((B - q2) * i) / nblk
        let cur := q2 + ((B - q2) * (i + 1)) / nblk
        acc + (cur - prev) * f (prev + 1)) 0 := by
  have hfold : ∀ k ≤ nblk,
      (∑ q ∈ Finset.Ioc q2 (q2 + ((B - q2) * k) / nblk), f q) ≤
        (List.range k).foldl (fun acc i =>
          let prev := q2 + ((B - q2) * i) / nblk
          let cur := q2 + ((B - q2) * (i + 1)) / nblk
          acc + (cur - prev) * f (prev + 1)) 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := q2 + ((B - q2) * k) / nblk
      set cur := q2 + ((B - q2) * (k + 1)) / nblk
      have hpc : prev ≤ cur := by
        dsimp only [prev, cur]
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))) _
      have hqp : q2 ≤ prev := Nat.le_add_right _ _
      have hsplit : Finset.Ioc q2 cur = Finset.Ioc q2 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc q2 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc ∑ q ∈ Finset.Ioc prev cur, f q
          ≤ ∑ _ ∈ Finset.Ioc prev cur, f (prev + 1) :=
            Finset.sum_le_sum fun q hq => hf (by have := (Finset.mem_Ioc.mp hq).1; omega)
        _ = (cur - prev) * f (prev + 1) := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn, Nat.add_sub_of_le hB] at h

private theorem riemann_blocks_sum_antitone_lb (f : ℕ → ℕ) (hf : Antitone f) (q2 B nblk : ℕ)
    (hn : 0 < nblk) (hB : q2 ≤ B) :
    (List.range nblk).foldl (fun acc i =>
        let prev := q2 + ((B - q2) * i) / nblk
        let cur := q2 + ((B - q2) * (i + 1)) / nblk
        acc + (cur - prev) * f cur) 0 ≤
      ∑ q ∈ Finset.Ioc q2 B, f q := by
  have hfold : ∀ k ≤ nblk,
      (List.range k).foldl (fun acc i =>
          let prev := q2 + ((B - q2) * i) / nblk
          let cur := q2 + ((B - q2) * (i + 1)) / nblk
          acc + (cur - prev) * f cur) 0 ≤
        ∑ q ∈ Finset.Ioc q2 (q2 + ((B - q2) * k) / nblk), f q := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := q2 + ((B - q2) * k) / nblk
      set cur := q2 + ((B - q2) * (k + 1)) / nblk
      have hpc : prev ≤ cur := by
        dsimp only [prev, cur]
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))) _
      have hqp : q2 ≤ prev := Nat.le_add_right _ _
      have hsplit : Finset.Ioc q2 cur = Finset.Ioc q2 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc q2 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc (cur - prev) * f cur
          = ∑ _ ∈ Finset.Ioc prev cur, f cur := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ioc prev cur, f q :=
            Finset.sum_le_sum fun q hq => hf (Finset.mem_Ioc.mp hq).2
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn, Nat.add_sub_of_le hB] at h

private theorem riemann_blocks_sum_monotone_ub (f : ℕ → ℕ) (hf : Monotone f) (B nblk : ℕ)
    (hn : 0 < nblk) :
    (∑ q ∈ Finset.Ioc 0 B, f q) ≤
      (List.range nblk).foldl (fun acc i =>
        let prev := (B * i) / nblk
        let cur := (B * (i + 1)) / nblk
        acc + (cur - prev) * f cur) 0 := by
  have hfold : ∀ k ≤ nblk,
      (∑ q ∈ Finset.Ioc 0 ((B * k) / nblk), f q) ≤
        (List.range k).foldl (fun acc i =>
          let prev := (B * i) / nblk
          let cur := (B * (i + 1)) / nblk
          acc + (cur - prev) * f cur) 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (B * k) / nblk
      set cur := (B * (k + 1)) / nblk
      have hpc : prev ≤ cur := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))
      have hsplit : Finset.Ioc 0 cur = Finset.Ioc 0 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => if h : x ≤ prev then Or.inl ⟨h1, h⟩ else Or.inr ⟨Nat.lt_of_not_le h, h2⟩,
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.trans hpc⟩) (fun ⟨h1, h2⟩ => ⟨lt_of_le_of_lt (Nat.zero_le _) h1, h2⟩)⟩
      have hdisj : Disjoint (Finset.Ioc 0 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc ∑ q ∈ Finset.Ioc prev cur, f q
          ≤ ∑ _ ∈ Finset.Ioc prev cur, f cur :=
            Finset.sum_le_sum fun q hq => hf (Finset.mem_Ioc.mp hq).2
        _ = (cur - prev) * f cur := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn] at h

private theorem foldl_add_shift {α : Type*} (l : List α) (g : α → ℕ) (a : ℕ) :
    l.foldl (fun acc i => acc + g i) a = a + l.foldl (fun acc i => acc + g i) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + g x), ih (g x), Nat.add_assoc]

private theorem qFlat_cap_ge (Jj q : ℕ) (hJ : Jj ≤ 13920)
    (hq : q ≤ max 28799 ((1041100 - 25 * Jj) / 26)) : Jj ≤ cap24000 q := by
  unfold cap24000
  split_ifs with hlt
  · exact hJ
  · omega

theorem ambCount24000_ub_ge (B J T : ℕ) : ambCount24000 B J T ≤ ambCount24000_ub B J T := by
  rw [ambCount24000_clamp]
  unfold ambCount24000_ub
  set Bb := min B 32160
  set Jj := min J 13920
  set Tt := min T 4320
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  have hS4 : ambCount24000 Bb Jj Tt ≤ S4_24000 := ambCount24000_le_S4 Bb Jj Tt
  dsimp only
  split_ifs with hlt
  · refine le_min ?_ hS4
    have hsum := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
    have hcap_flat : ∀ q ∈ Finset.range (Bb + 1), min q (cap24000 q) = q := by
      intro q hq
      have hq' : q ≤ Bb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hq28800 : q < 28800 := by omega
      have hc : cap24000 q = 13920 := by unfold cap24000; rw [ite_eq_left hq28800]
      rw [hc]; omega
    have hnat : ambCount24000 Bb Jj Tt =
        ∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : (ambCount24000 Bb Jj Tt : ℤ) =
          ((∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hsum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hcap_flat q hq, Int.toNat_of_nonneg (cappedCount_nonneg q Jj Tt)]
      exact_mod_cast h1
    rw [hnat]
    unfold flatSmallUB24
    simp only [cappedNatPure_eq]
    by_cases hB0 : Bb = 0
    · rw [hB0]; simp
    · simp only [beq_iff_eq, hB0, ite_false]
      rw [foldl_add_shift]
      have hsplit : Finset.range (Bb + 1) = insert 0 (Finset.Ioc 0 Bb) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      refine Nat.add_le_add_left ?_ _
      have hmono : Monotone (fun q : ℕ => (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
        Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg a) (by exact_mod_cast hab))
      exact riemann_blocks_sum_monotone_ub _ hmono Bb (min Bb 8) (by omega)
  · refine le_min ?_ hS4
    set qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
    set q2 := min Bb qFlat
    have hq2B : q2 ≤ Bb := min_le_left _ _
    have hJq2 : Jj ≤ q2 := by dsimp only [q2, qFlat]; omega
    have hflat : exact4dO1_8000 q2 Jj Tt = ambCount24000 q2 Jj Tt :=
      exact4dO1Raw_eq_ambCount24000 q2 Jj Tt (hq2B.trans hB) hJ hT hJq2
        (fun q hq => qFlat_cap_ge Jj q hJ (hq.trans (min_le_right _ _)))
    rw [hflat]
    by_cases hBq2 : Bb ≤ q2
    · have heq : Bb = q2 := le_antisymm hBq2 hq2B
      rw [heq]; exact Nat.le_add_right _ _
    · have hsumB := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
      have hsum2 := ambCount24000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
      have hsplit : Finset.range (Bb + 1) = Finset.range (q2 + 1) ∪ Finset.Ioc q2 Bb := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 Bb) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
      have htail_nat : ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt =
          ∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
        have h1 : ((ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt : ℕ) : ℤ) =
            ((∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
          have hle : ambCount24000 q2 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono hq2B le_rfl le_rfl
          rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqgt : q2 < q := (Finset.mem_Ioc.mp hq).1
          have hq28800 : 28800 ≤ q := by dsimp only [q2, qFlat] at hqgt; omega
          have hcap_le : cap24000 q ≤ q := by unfold cap24000; rw [ite_eq_right (by omega)]; omega
          rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
        exact_mod_cast h1
      have hanti : Antitone (fun q => (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
        Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap24000_antitone hab))
      have hle_tail : ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt ≤ taperSumUB24 q2 Bb Jj Tt := by
        rw [htail_nat]; unfold taperSumUB24; rw [ite_eq_right hBq2]
        simp only [cappedNatPure_eq]
        exact riemann_blocks_sum_antitone _ hanti q2 Bb (min (Bb - q2) 8) (by omega) hq2B
      omega

theorem ambCount24000_lb_le (B J T : ℕ) : ambCount24000_lb B J T ≤ ambCount24000 B J T := by
  rw [ambCount24000_clamp]
  unfold ambCount24000_lb
  set Bb := min B 32160
  set Jj := min (min J 13920) Bb
  set Tt := min T 4320
  have hmonoJ : ambCount24000 Bb Jj Tt ≤ ambCount24000 Bb (min J 13920) Tt :=
    ambCount24000_mono le_rfl (min_le_left _ _) le_rfl
  refine le_trans ?_ hmonoJ
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := (min_le_left _ _).trans (min_le_right _ _)
  have hJB : Jj ≤ Bb := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  set qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
  set q2 := min Bb qFlat
  have hq2B : q2 ≤ Bb := min_le_left _ _
  have hJq2 : Jj ≤ q2 := by dsimp only [q2, qFlat]; omega
  have hflat : exact4dO1_8000 q2 Jj Tt = ambCount24000 q2 Jj Tt :=
    exact4dO1Raw_eq_ambCount24000 q2 Jj Tt (hq2B.trans hB) hJ hT hJq2
      (fun q hq => qFlat_cap_ge Jj q hJ (hq.trans (min_le_right _ _)))
  dsimp only; rw [hflat]
  by_cases hBq2 : Bb ≤ q2
  · unfold taperSumLB24; rw [ite_eq_left hBq2, add_zero]
    exact ambCount24000_mono hq2B le_rfl le_rfl
  · have hsumB := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
    have hsum2 := ambCount24000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (q2 + 1) ∪ Finset.Ioc q2 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
    have htail_nat : ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt =
        ∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt : ℕ) : ℤ) =
          ((∑ q ∈ Finset.Ioc q2 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        have hle : ambCount24000 q2 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono hq2B le_rfl le_rfl
        rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqgt : q2 < q := (Finset.mem_Ioc.mp hq).1
        have hq28800 : 28800 ≤ q := by dsimp only [q2, qFlat] at hqgt; omega
        have hcap_le : cap24000 q ≤ q := by unfold cap24000; rw [ite_eq_right (by omega)]; omega
        rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
      Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap24000_antitone hab))
    have hge_tail : taperSumLB24 q2 Bb Jj Tt ≤ ambCount24000 Bb Jj Tt - ambCount24000 q2 Jj Tt := by
      rw [htail_nat]; unfold taperSumLB24; rw [ite_eq_right hBq2]
      simp only [cappedNatPure_eq]
      exact riemann_blocks_sum_antitone_lb _ hanti q2 Bb (min (Bb - q2) 8) (by omega) hq2B
    have hle : ambCount24000 q2 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono hq2B le_rfl le_rfl
    change ambCount24000 q2 Jj Tt + taperSumLB24 q2 Bb Jj Tt ≤ ambCount24000 Bb Jj Tt
    omega

/-- Pure `O(1)` 32-block Riemann LOWER bound on `ambCount24000 B J T` (matches C `ambCount_lb32`). -/
def taperSumLB32_24 (B J T : ℕ) : ℕ :=
  let rem := B - 28799
  (List.range 32).foldl (fun acc i =>
    let prev := 28799 + (rem * i) / 32
    let cur := 28799 + (rem * (i + 1)) / 32
    acc + (cur - prev) * cappedNatPure (cap24000 cur) J T) 0

def ambCount24000_lb32 (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min (min J 13920) Bb
  let Tt := min T 4320
  if Bb < 28800 then exact4dO1_8000 Bb Jj Tt
  else exact4dO1_8000 28799 Jj Tt + taperSumLB32_24 Bb Jj Tt

theorem ambCount24000_lb32_le (B J T : ℕ) : ambCount24000_lb32 B J T ≤ ambCount24000 B J T := by
  rw [ambCount24000_clamp]
  unfold ambCount24000_lb32
  set Bb := min B 32160
  set Jj := min (min J 13920) Bb
  set Tt := min T 4320
  have hmonoJ : ambCount24000 Bb Jj Tt ≤ ambCount24000 Bb (min J 13920) Tt :=
    ambCount24000_mono le_rfl (min_le_left _ _) le_rfl
  refine le_trans ?_ hmonoJ
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := (min_le_left _ _).trans (min_le_right _ _)
  have hJB : Jj ≤ Bb := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  dsimp only
  split_ifs with hlt
  · rw [exact4dO1Raw_eq_ambCount24000 Bb Jj Tt hB hJ hT hJB (fun q hq => by
      unfold cap24000; rw [ite_eq_left (by omega)]; exact hJ)]
  · have h28799B : 28799 ≤ Bb := by omega
    have hflat : exact4dO1_8000 28799 Jj Tt = ambCount24000 28799 Jj Tt :=
      exact4dO1Raw_eq_ambCount24000 28799 Jj Tt (by omega) hJ hT (by omega) (fun q hq => by
        unfold cap24000; rw [ite_eq_left (by omega)]; exact hJ)
    rw [hflat]
    have hsumB := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
    have hsum2 := ambCount24000_eq_sum 28799 Jj Tt (by omega) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (28799 + 1) ∪ Finset.Ioc 28799 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (28799 + 1)) (Finset.Ioc 28799 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ← hsum2] at hsumB
    have htail_nat : ambCount24000 Bb Jj Tt - ambCount24000 28799 Jj Tt =
        ∑ q ∈ Finset.Ioc 28799 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((ambCount24000 Bb Jj Tt - ambCount24000 28799 Jj Tt : ℕ) : ℤ) =
          ((∑ q ∈ Finset.Ioc 28799 Bb, (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        have hle : ambCount24000 28799 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono h28799B le_rfl le_rfl
        rw [Nat.cast_sub hle, hsumB, add_sub_cancel_left, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqgt : 28799 < q := (Finset.mem_Ioc.mp hq).1
        have hcap_le : cap24000 q ≤ q := by unfold cap24000; rw [ite_eq_right (by omega)]; omega
        rw [min_eq_right hcap_le, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (cap24000 q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
      Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast cap24000_antitone hab))
    have hge_tail : taperSumLB32_24 Bb Jj Tt ≤ ambCount24000 Bb Jj Tt - ambCount24000 28799 Jj Tt := by
      rw [htail_nat]; unfold taperSumLB32_24
      simp only [cappedNatPure_eq]
      exact riemann_blocks_sum_antitone_lb _ hanti 28799 Bb 32 (by decide) h28799B
    have hle : ambCount24000 28799 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono h28799B le_rfl le_rfl
    change ambCount24000 28799 Jj Tt + taperSumLB32_24 Bb Jj Tt ≤ ambCount24000 Bb Jj Tt
    omega

/-- Convex-hull linear cap `5723 * q + 3361 * u ≤ 211603814 - 5723 * shift` merged with `cap24000`. -/
def capLinShift24 (q shift : ℕ) : ℕ :=
  max (min 13920 ((211603814 - 5723 * shift - 5723 * q) / 3361)) (cap24000 q)

theorem capLinShift24_antitone (shift : ℕ) : Antitone (fun q => capLinShift24 q shift) := by
  intro a b hab
  unfold capLinShift24
  exact max_le_max (min_le_min_left 13920 (Nat.div_le_div_right (by omega))) (cap24000_antitone hab)

theorem jetExponents24000_linear_hull {m : JetExp} (hm : m ∈ jetExponents24000) :
    5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) ≤ 211603814 := by
  rcases hm with ⟨hq, hj, ht, hcap⟩
  have hsumO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  have hu : m 1 + m 2 + m 3 ≤ 13920 := by omega
  unfold cap24000 at hcap
  split_ifs at hcap with hlt
  · omega
  · have hq28800 : 28800 ≤ m.weight gradeWeight := by omega
    have hmul : 25 * (m 1 + m 2 + m 3) ≤ 1041100 - 26 * m.weight gradeWeight := by omega
    have hqle : m.weight gradeWeight ≤ 32160 := hq
    -- Pure linear arithmetic: 25 * (5723*q + 3361*u) ≤ 25*5723*q + 3361*(1041100 - 26*q) = 3499137100 + 55689*q ≤ 25 * 211603814!
    have hlin : 25 * (5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3)) ≤ 25 * 211603814 := by omega
    omega

theorem capLinShift24_eq_cap24000_of_ge1309 {q shift : ℕ} (hq : 28800 ≤ q) (hs : 1309 ≤ shift) :
    capLinShift24 q shift = cap24000 q := by
  unfold capLinShift24 cap24000
  rw [ite_eq_right (by omega)]
  set a := 211603814 - 5723 * shift - 5723 * q
  set b := 1041100 - 26 * q
  have h1 : a / 3361 ≤ b / 25 := by
    by_cases hqhi : 1041100 < 26 * q
    · have ha0 : a = 0 := by dsimp only [a]; omega
      rw [ha0]; exact Nat.zero_le _
    · have hab : 25 * a ≤ 3361 * (b - 24) ∨ a = 0 := by dsimp only [a, b]; omega
      rcases hab with h | ha0
      · have hd1 : 3361 * (a / 3361) ≤ a := Nat.mul_div_le a 3361
        have hd2 : b - 24 ≤ 25 * (b / 25) := by omega
        have : 3361 * (25 * (a / 3361)) ≤ 3361 * (25 * (b / 25)) := by nlinarith
        omega
      · rw [ha0]; exact Nat.zero_le _
  omega

/-- Shifted ambient exponent set `(jetExponents24000 ∪ {5723*q + 3361*u ≤ 211603814 - 5723*shift}) ∩ Box₄(B, J, T)`. -/
def jetExponentsShift24 (B J T shift : ℕ) : Set JetExp :=
  { m | m.weight gradeWeight ≤ min B 32160 ∧ m.weight oldWeight ≤ min J 13920 ∧ m 3 ≤ min T 4320 ∧
        m 1 + m 2 + m 3 ≤ capLinShift24 (m.weight gradeWeight) shift }

theorem jetExponentsShift24_finite (B J T shift : ℕ) : (jetExponentsShift24 B J T shift).Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) (min B 32160)).subset
    (fun _ h => h.1)

/-- Pure `O(1)` 8-block Riemann UPPER bound on `|(jetExponentsShift24 rb rj rt shift).toFinset|`
(matches C `ambCount_ub_shift` bit-for-bit!). -/
def ambCount24000_ub_shift (rb rj rt shift : ℕ) : ℕ :=
  let Bb := min rb 32160
  let Jj := min rj 13920
  let Tt := min rt 4320
  if Bb < 28800 || 1309 ≤ shift then ambCount24000_ub Bb Jj Tt
  else
    let rem := Bb - 28799
    let tail := (List.range 8).foldl (fun acc k =>
      let prev := 28799 + (rem * k) / 8
      let cur := 28799 + (rem * (k + 1)) / 8
      acc + (cur - prev) * cappedNatPure (capLinShift24 (prev + 1) shift) Jj Tt) 0
    exact4dO1_8000 28799 Jj Tt + tail

theorem ambCount24000_ub_shift_ge (rb rj rt shift : ℕ) :
    (jetExponentsShift24_finite rb rj rt shift).toFinset.card ≤ ambCount24000_ub_shift rb rj rt shift := by
  set Bb := min rb 32160
  set Jj := min rj 13920
  set Tt := min rt 4320
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  -- Fiber decomposition by grade q = m.weight gradeWeight ∈ [0..Bb] (exact same trim/fill bijection as ambCount24000_eq_sum!)
  have hcard_eq : ((jetExponentsShift24_finite rb rj rt shift).toFinset.card : ℤ) =
      ∑ q ∈ Finset.range (Bb + 1),
        cappedCount (min q (capLinShift24 q shift) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    let S := (jetExponentsShift24_finite rb rj rt shift).toFinset
    let Tset := (Finset.range (Bb + 1)).sigma fun q =>
      cappedColumns (min q (capLinShift24 q shift)) Jj Tt
    let mk4 (a0 a1 a2 a3 : ℕ) : JetExp :=
      Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
    have hmk0 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 0 = a0 := fun _ _ _ _ => rfl
    have hmk1 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 1 = a1 := fun _ _ _ _ => rfl
    have hmk2 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 2 = a2 := fun _ _ _ _ => rfl
    have hmk3 : ∀ a0 a1 a2 a3, mk4 a0 a1 a2 a3 3 = a3 := fun _ _ _ _ => rfl
    have hsumG : ∀ m : JetExp, m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
      intro m; simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have hsumO : ∀ m : JetExp, m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
      intro m; simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    let trim (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (min q (capLinShift24 q shift) - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    let fill (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (q - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    have hbij : S.card = Tset.card := by
      refine Finset.card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
        (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Set.Finite.mem_toFinset] at hm
        rcases hm with ⟨hmB, hmJ, hmT, hmC⟩
        have hq : m.weight gradeWeight < Bb + 1 := Nat.lt_succ_of_le hmB
        have hdiff : m 1 + m 2 + m 3 ≤ min (m.weight gradeWeight) (capLinShift24 (m.weight gradeWeight) shift) := by
          have h1 : m 1 + m 2 + m 3 ≤ m.weight gradeWeight := by rw [hsumG]; omega
          exact le_min h1 hmC
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
        rw [mem_cappedColumns, mem_cumulativeColumns]
        have htG : (trim (m.weight gradeWeight) m).weight gradeWeight =
            min (m.weight gradeWeight) (capLinShift24 (m.weight gradeWeight) shift) := by
          rw [hsumG]; simp only [trim, hmk0, hmk1, hmk2, hmk3]; omega
        have htO : (trim (m.weight gradeWeight) m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [trim, hmk1, hmk2, hmk3]
        have ht3 : (trim (m.weight gradeWeight) m) 3 = m 3 := hmk3 _ _ _ _
        exact ⟨⟨by exact_mod_cast htG, by rw [htO]; exact_mod_cast hmJ⟩,
          by rw [ht3]; exact_mod_cast hmT⟩
      · rintro ⟨q, m⟩ hu
        have hq : q < Bb + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hu).1
        have hm := (Finset.mem_sigma.mp hu).2
        rw [mem_cappedColumns, mem_cumulativeColumns] at hm
        have hmG : m.weight gradeWeight = min q (capLinShift24 q shift) := by exact_mod_cast hm.1.1
        have hmO : m.weight oldWeight ≤ Jj := by exact_mod_cast hm.1.2
        have hm3 : m 3 ≤ Tt := by exact_mod_cast hm.2
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift24 q shift) := by rw [← hmG, hsumG]; omega
        have hfG : (fill q m).weight gradeWeight = q := by
          rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
        have hfO : (fill q m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [fill, hmk1, hmk2, hmk3]
        have hf3 : (fill q m) 3 = m 3 := hmk3 _ _ _ _
        have hfD : (fill q m) 1 + (fill q m) 2 + (fill q m) 3 = m 1 + m 2 + m 3 := by
          simp only [fill, hmk1, hmk2, hmk3]
        rw [Set.Finite.mem_toFinset]
        dsimp only
        exact ⟨by omega, by omega, by omega, by rw [hfG, hfD]; exact hdiff.trans (min_le_right _ _)⟩
      · intro m _
        ext i; fin_cases i
        · change (fill (m.weight gradeWeight) (trim (m.weight gradeWeight) m)) 0 = m 0
          simp only [fill, trim, hmk0, hmk1, hmk2, hmk3]; rw [hsumG]; omega
        · exact hmk1 _ _ _ _
        · exact hmk2 _ _ _ _
        · exact hmk3 _ _ _ _
      · rintro ⟨q, m⟩ hu
        have hm := (Finset.mem_sigma.mp hu).2
        rw [mem_cappedColumns, mem_cumulativeColumns] at hm
        have hmG : m.weight gradeWeight = min q (capLinShift24 q shift) := by exact_mod_cast hm.1.1
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift24 q shift) := by rw [← hmG, hsumG]; omega
        have hfG : (fill q m).weight gradeWeight = q := by
          rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
        refine Sigma.ext hfG ?_
        apply heq_of_eq; rw [hfG]
        ext i; fin_cases i
        · change (trim q (fill q m)) 0 = m 0
          simp only [trim, fill, hmk0, hmk1, hmk2, hmk3]; rw [hsumG] at hmG; omega
        · exact hmk1 _ _ _ _
        · exact hmk2 _ _ _ _
        · exact hmk3 _ _ _ _
    change (S.card : ℤ) = _
    rw [hbij, Finset.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ => by
      simpa only [Nat.cast_min] using capped_card K1_13_2_2_2.proof (min q (capLinShift24 q shift)) Jj Tt
  unfold ambCount24000_ub_shift
  dsimp only
  split_ifs with hcond
  · have hsub : (jetExponentsShift24_finite rb rj rt shift).toFinset.card ≤ ambCount24000 Bb Jj Tt := by
      have hsub_set : (jetExponentsShift24_finite rb rj rt shift).toFinset ⊆
          jetColumns24000.filter (fun m => fitsBox24000 Bb Jj Tt m) := by
        intro m hm
        rw [Set.Finite.mem_toFinset] at hm
        rcases hm with ⟨hmB, hmJ, hmT, hmC⟩
        rw [Finset.mem_filter, jetColumns24000, Set.Finite.mem_toFinset]
        refine ⟨⟨hmB.trans hB, hmJ.trans hJ, hmT.trans hT, ?_⟩, ?_⟩
        · rcases Bool.or_eq_true_iff.mp hcond with hlt | hs1309
          · have hq28800 : m.weight gradeWeight < 28800 := by
              have : Bb < 28800 := of_decide_eq_true hlt; omega
            unfold cap24000; rw [ite_eq_left hq28800]
            have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
            omega
          · have hs : 1309 ≤ shift := of_decide_eq_true hs1309
            by_cases hq28800 : m.weight gradeWeight < 28800
            · unfold cap24000; rw [ite_eq_left hq28800]
              have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
                simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
              omega
            · rwa [capLinShift24_eq_cap24000_of_ge1309 (by omega) hs] at hmC
        · simp only [fitsBox24000, decide_eq_true_eq]; exact ⟨hmB, hmJ, hmT⟩
      exact Finset.card_le_card hsub_set
    exact hsub.trans (ambCount24000_ub_ge Bb Jj Tt)
  · have h28799B : 28799 ≤ Bb := by
      have : ¬ (Bb < 28800) := fun h => hcond (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
      omega
    have hflat : exact4dO1_8000 28799 Jj Tt = ambCount24000 28799 Jj Tt :=
      exact4dO1Raw_eq_ambCount24000 28799 Jj Tt (by omega) hJ hT (by omega) (fun q hq => by
        unfold cap24000; rw [ite_eq_left (by omega)]; exact hJ)
    rw [hflat]
    have hsum2 := ambCount24000_eq_sum 28799 Jj Tt (by omega) hJ hT
    have hsplit : Finset.range (Bb + 1) = Finset.range (28799 + 1) ∪ Finset.Ioc 28799 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (28799 + 1)) (Finset.Ioc 28799 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    have hle_sum : (jetExponentsShift24_finite rb rj rt shift).toFinset.card ≤
        ambCount24000 28799 Jj Tt +
          ∑ q ∈ Finset.Ioc 28799 Bb, (cappedCount (capLinShift24 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((jetExponentsShift24_finite rb rj rt shift).toFinset.card : ℤ) ≤
          (ambCount24000 28799 Jj Tt : ℤ) +
            ((∑ q ∈ Finset.Ioc 28799 Bb, (cappedCount (capLinShift24 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hcard_eq, hsplit, Finset.sum_union hdisj, hsum2, Nat.cast_sum]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun q hq => ?_
          have hq28800 : q < 28800 := by have := Finset.mem_range.mp hq; omega
          have hc1 : cap24000 q = 13920 := by unfold cap24000; rw [ite_eq_left hq28800]
          have hc2 : capLinShift24 q shift = 13920 := by
            unfold capLinShift24; rw [hc1]; omega
          rw [hc1, hc2, ← Nat.cast_min]
        · refine Finset.sum_le_sum fun q hq => ?_
          have hqgt : 28799 < q := (Finset.mem_Ioc.mp hq).1
          have hle_c : capLinShift24 q shift ≤ q := by
            unfold capLinShift24 cap24000; rw [ite_eq_right (by omega)]; omega
          rw [← Nat.cast_min, min_eq_right hle_c, Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact_mod_cast h1
    have hanti : Antitone (fun q => (cappedCount (capLinShift24 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) :=
      fun a b hab => Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast capLinShift24_antitone shift hab))
    simpa only [cappedNatPure_eq] using
      hle_sum.trans (Nat.add_le_add_left (riemann_blocks_sum_antitone _ hanti 28799 Bb 8 (by decide) h28799B) _)


noncomputable def jetSubmodule24000 (k : Type*) [Field k] : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k jetExponents24000

/-- Box-restricted ambient submodule `B₂ = restrictSupport k (jetExponents24000 ∩ Box4Support B J T)`. -/
noncomputable def jetBoxSubmodule24 (k : Type*) [Field k] (B J T : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponents24000 ∩ Box4Support B J T)

/-- Shifted convex-hull ambient submodule `restrictSupport k (jetExponentsShift24 B J T shift)`. -/
noncomputable def jetSubmoduleShift24 (k : Type*) [Field k] (B J T shift : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (jetExponentsShift24 B J T shift)

section
variable {k : Type*} [Field k]

theorem jetSubmodule24000_finite : Module.Finite k (jetSubmodule24000 k) :=
  MvPolynomial.restrictSupport_finite jetExponents24000_finite

theorem jetSubmodule24000_finrank : Module.finrank k (jetSubmodule24000 k) = S4_24000 := by
  have heq : jetExponents24000 = (jetColumns24000 : Set JetExp) := by
    ext m; simp [jetColumns24000]
  unfold jetSubmodule24000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card]

theorem jetBoxSubmodule24_finite (B J T : ℕ) : Module.Finite k (jetBoxSubmodule24 k B J T) :=
  MvPolynomial.restrictSupport_finite (jetExponents24000_finite.subset Set.inter_subset_left)

theorem jetBoxSubmodule24_le_jetSubmodule24000 (B J T : ℕ) :
    jetBoxSubmodule24 k B J T ≤ jetSubmodule24000 k := by
  intro f hf
  rw [jetSubmodule24000, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_left

theorem jetBoxSubmodule24_le_box4 (B J T : ℕ) :
    jetBoxSubmodule24 k B J T ≤ Box4Submodule k B J T := by
  intro f hf
  rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24, MvPolynomial.mem_restrictSupport_iff] at hf
  exact hf.trans Set.inter_subset_right

theorem jetBoxSubmodule24_finrank (B J T : ℕ) :
    Module.finrank k (jetBoxSubmodule24 k B J T) = ambCount24000 B J T := by
  let S : Finset JetExp := jetColumns24000.filter (fun m => fitsBox24000 B J T m)
  have heq : jetExponents24000 ∩ Box4Support B J T = (S : Set JetExp) := by
    ext m
    simp only [Set.mem_inter_iff, Finset.mem_coe, S, Finset.mem_filter, jetColumns24000,
      Set.Finite.mem_toFinset, fitsBox24000, decide_eq_true_eq, Box4Support, Set.mem_ofPred_eq]
    have hg : (m.sum fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    rw [hg, ho]
  unfold jetBoxSubmodule24 ambCount24000
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]

theorem jetSubmoduleShift24_finite (B J T shift : ℕ) :
    Module.Finite k (jetSubmoduleShift24 k B J T shift) :=
  MvPolynomial.restrictSupport_finite (jetExponentsShift24_finite B J T shift)

theorem jetSubmoduleShift24_finrank_le (B J T shift : ℕ) :
    Module.finrank k (jetSubmoduleShift24 k B J T shift) ≤ ambCount24000_ub_shift B J T shift := by
  have heq : jetExponentsShift24 B J T shift = ((jetExponentsShift24_finite B J T shift).toFinset : Set JetExp) := by
    ext m; simp
  unfold jetSubmoduleShift24
  rw [heq, MvPolynomial.finrank_restrictSupport_finset]
  exact ambCount24000_ub_shift_ge B J T shift

theorem jetBoxSubmodule24_le_jetSubmoduleShift24 {bs js ts rb rj rt shift : ℕ}
    (hb : bs ≤ rb) (hj : js ≤ rj) (ht : ts ≤ rt) :
    jetBoxSubmodule24 k bs js ts ≤ jetSubmoduleShift24 k rb rj rt shift := by
  intro f hf
  rw [jetSubmoduleShift24, MvPolynomial.mem_restrictSupport_iff]
  rw [jetBoxSubmodule24, MvPolynomial.mem_restrictSupport_iff] at hf
  intro m hm
  obtain ⟨⟨h1, h2, h3, hcap⟩, ⟨hb', hj', ht'⟩⟩ := hf hm
  have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
  have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  rw [hg] at hb'; rw [ho] at hj'
  exact ⟨le_min (hb'.trans hb) h1, le_min (hj'.trans hj) h2, le_min (ht'.trans ht) h3,
    hcap.trans (le_max_right _ _)⟩

/-- **Convex-Hull Quotient Box-Shift Lemma:**
If `W₂ ≤ jetSubmodule24000 k ⊓ Box4Submodule k B2b B2j B2t` and `h ≠ 0` satisfies
`hb_lo ≤ (shape4 h).b`, `hj_lo ≤ (shape4 h).j`, `ht_lo ≤ (shape4 h).t`, then
`quotientSubmodule W₂ h ≤ jetSubmoduleShift24 k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`! -/
theorem quotientSubmodule_le_jetSubmoduleShift24 {B2b B2j B2t hb_lo hj_lo ht_lo : ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin 4) k)}
    (hW₂_jet : W₂ ≤ jetSubmodule24000 k)
    (hW₂_box : W₂ ≤ Box4Submodule k B2b B2j B2t)
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0)
    (hb : hb_lo ≤ (shape4 h).b) (hj : hj_lo ≤ (shape4 h).j) (ht : ht_lo ≤ (shape4 h).t) :
    quotientSubmodule W₂ h ≤
      jetSubmoduleShift24 k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  let wHull : Fin 1 → Fin 4 → ℕ := fun _ => ![5723, 9084, 9084, 9084]
  let CHull : Fin 1 → ℕ := fun _ => 211603814
  have hW₂_lin : W₂ ≤ LinearBoxSubmodule k wHull CHull := by
    intro f hf
    rw [mem_linearBoxSubmodule_iff]
    intro r
    have hfj := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf)
    simp only [MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hl := jetExponents24000_linear_hull (hfj hm)
    have hweq : Finsupp.weight (wHull r) m = 5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) := by
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
      omega
    rw [hweq]; exact hl
  have hq_lin := quotientSubmodule_le_linearBox_sub hW₂_lin hh
  have hq_box := quotientSubmodule_le_box4_sub hW₂_box hh
  have hq_box0 := quotientSubmodule_le_box4_sub (b₂ := 32160) (j₂ := 13920) (t₂ := 4320) (by
    intro f hf
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    obtain ⟨h1, h2, h3, _⟩ := (MvPolynomial.mem_restrictSupport_iff k).mp (hW₂_jet hf) hm
    have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    exact ⟨hg ▸ h1, ho ▸ h2, h3⟩) hh
  have hh_hull : 5723 * hb_lo ≤ h.weightedTotalDegree (wHull 0) := by
    have hmul_le : ∀ (S : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → ℕ) (N : ℕ),
        (∀ m ∈ S, 5723 * f m ≤ N) → 5723 * S.sup f ≤ N := by
      intro S f N hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sup_insert]
        have ha' := hS a (Finset.mem_insert_self a s)
        have hs' := ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))
        rcases le_total (f a) (s.sup f) with hle | hle
        · rw [sup_eq_right.mpr hle]; exact hs'
        · rw [sup_eq_left.mpr hle]; exact ha'
    have h1 : 5723 * (shape4 h).b ≤ h.weightedTotalDegree (wHull 0) := by
      rw [shape4_b_eq]
      simp only [MvPolynomial.weightedTotalDegree]
      refine hmul_le _ _ _ fun m hm => ?_
      refine le_trans ?_ (Finset.le_sup (f := Finsupp.weight (wHull 0)) hm)
      simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four]
      omega
    omega
  intro q hq
  rw [jetSubmoduleShift24, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have h1 := (mem_box4Submodule_iff.mp (hq_box hq))
  have h0 := (mem_box4Submodule_iff.mp (hq_box0 hq))
  have hl := (mem_linearBoxSubmodule_iff.mp (hq_lin hq)) 0
  have hmb : m.weight gradeWeight ≤ (shape4 q).b := by
    have hg : m.weight gradeWeight = (m.sum fun _ c => c) := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    rw [hg]; simp only [shape4, MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) hm
  have hmj : m.weight oldWeight ≤ (shape4 q).j := by
    have ho : m.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) m := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
    rw [ho]; simp only [shape4, MvPolynomial.weightedTotalDegree]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => Finsupp.weight (fun i : Fin 4 => i.val) s) hm
  have hmt : m 3 ≤ (shape4 q).t := by
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e 3) hm
  have hm_hull : Finsupp.weight (wHull 0) m ≤ 211603814 - 5723 * hb_lo := by
    have hsup : Finsupp.weight (wHull 0) m ≤ q.weightedTotalDegree (wHull 0) := Finset.le_sup hm
    dsimp only [CHull] at hl
    omega
  have hweq : Finsupp.weight (wHull 0) m = 5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) := by
    simp [wHull, Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    omega
  have hu_le : m 1 + m 2 + m 3 ≤ 13920 := by
    have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    omega
  refine ⟨le_min (by omega) (by omega), le_min (by omega) (by omega), le_min (by omega) (by omega), ?_⟩
  unfold capLinShift24
  refine le_trans ?_ (le_max_left _ _)
  exact le_min hu_le (by omega)

end

def wSubPers24 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0,0,0,0),
  (234,85,10,2821950),
  (452,168,23,42134694),
  (688,251,34,208275181),
  (910,335,46,650116672),
  (1145,420,56,1575637852),
  (1372,503,68,3251399784),
  (1589,588,80,6002255320),
  (1821,670,92,10211961839),
  (2056,755,102,16324819974),
  (2273,840,114,24840864180),
  (2500,923,126,36319924704),
  (2740,1007,136,51381309448),
  (2957,1092,148,70704800502),
  (3184,1175,160,95023936810),
  (3411,1258,172,125133033573),
  (3641,1344,182,161890274821),
  (3868,1427,194,206206318977),
  (4095,1510,206,259049616377),
  (4330,1595,216,321450583587),
  (4552,1679,228,394506670638),
  (4779,1762,240,479355635496),
  (4996,1847,252,577204579140),
  (5231,1932,262,689321850426),
  (5453,2016,274,817034297094),
  (5680,2099,286,961717763560),
  (5907,2182,298,1124810555607),
  (6142,2267,308,1307826869391),
  (6364,2351,320,1512316193604),
  (6591,2434,332,1739890752881),
  (6826,2519,342,1992229215714),
  (7053,2602,354,2271082271748),
  (7275,2686,366,2578226824479),
  (7492,2771,378,2915510272227),
  (7727,2856,388,3284859651060),
  (7954,2939,400,3688246655035),
  (8176,3023,412,4127680767634),
  (8403,3106,424,4605251769054),
  (8638,3191,434,5123134007271),
  (8865,3274,446,5683507031732),
  (9087,3358,458,6288629436113),
  (9322,3443,468,6940830863469),
  (9549,3526,480,7642515640632),
  (9766,3611,492,8396090936943),
  (9998,3693,504,9204054553638),
  (10233,3778,514,10068992635662),
  (10450,3863,526,10993511919304),
  (10677,3946,538,11980266559620),
  (10899,4030,550,13031984427435),
  (11134,4115,560,14151518722845),
  (11361,4198,572,15341665666163),
  (11588,4281,584,16605326696261),
  (11818,4367,594,17945497321467),
  (12045,4450,606,19365225649602),
  (12272,4533,618,20867547726354),
  (12489,4618,630,22455613475820),
  (12729,4702,640,24132675872736),
  (12956,4785,652,25901962712714),
  (13173,4870,664,27766781455650),
  (13408,4955,674,29730503041725),
  (13630,5039,686,31796646749280),
  (13857,5122,698,33968635179062),
  (14084,5205,710,36250010222630),
  (14319,5290,720,38644432174800),
  (14541,5374,732,41155590834591),
  (14768,5457,744,43787156858607),
  (14985,5542,756,46542916072989),
  (15230,5625,766,49426815015422),
  (15452,5709,778,52442698068518),
  (15669,5794,790,55594494058722),
  (15904,5879,800,58886253733170),
  (16131,5962,812,62322154509461),
  (16353,6046,824,65906218044914),
  (16580,6129,836,69642657870800),
  (16815,6214,846,73535795685297),
  (17042,6297,858,77589948676236),
  (17264,6381,870,81809431475214),
  (17491,6464,882,86198667445276),
  (17726,6549,892,90762300314669),
  (17943,6634,904,95504758307166),
  (18175,6716,916,100430637609054),
  (18410,6801,926,105544650537086),
  (18627,6886,938,110851612666655),
  (18854,6969,950,116356186753130),
  (19076,7053,962,122063208856574),
  (19311,7138,972,127977705448353),
  (19538,7221,984,134104602976476),
  (19765,7304,996,140448840324112),
  (19987,7388,1008,147015516005398),
  (20222,7473,1018,153809954690864),
  (20449,7556,1030,160837158843732),
  (20666,7641,1042,168102403582688),
  (20906,7725,1052,175611061022459),
  (21123,7810,1064,183368568183710),
  (21350,7893,1076,191380251677879),
  (21577,7976,1088,199651569285990),
  (21807,8062,1098,208188238659417),
  (22034,8145,1110,216995804547090),
  (22261,8228,1122,226079835947293),
  (22496,8313,1132,235446089543084),
  (22718,8397,1144,245100568142222),
  (22945,8480,1156,255048878648652),
  (23162,8565,1168,265296921198950),
  (23397,8650,1178,275850790325420),
  (23629,8732,1190,286716546730866),
  (23846,8817,1202,297900094656620),
  (24073,8900,1214,309407594087370),
  (24308,8985,1224,321245456931405),
  (24530,9069,1236,333419767324845),
  (24757,9152,1248,345936799801222),
  (24992,9237,1258,358802959098146),
  (25219,9320,1270,372024888302535),
  (25441,9404,1282,385608835554111),
  (25668,9487,1294,399561321821112),
  (25903,9572,1304,413889161157678),
  (26120,9657,1316,428598985366538),
  (26352,9739,1328,443697364231723),
  (26569,9824,1340,459191097579432),
  (26804,9909,1350,475087324747590),
  (27031,9992,1362,491392685335546),
  (27253,10076,1374,508114082563984),
  (27488,10161,1384,525258647259191),
  (27715,10244,1396,542833641340002),
  (27942,10327,1408,560845902528306),
  (28164,10411,1420,579302663826249),
  (28399,10496,1430,598211399556957),
  (28626,10579,1442,617579312220499),
  (28843,10664,1454,637413675102561),
  (29083,10748,1464,657721868875942),
  (29300,10833,1476,678511806232104),
  (29527,10916,1488,699790670454550),
  (29754,10999,1500,721565806352948),
  (29966,11085,1512,743842287545926),
  (30173,11172,1524,766620891377931),
  (30370,11261,1536,789898799835264),
  (30539,11352,1550,813670959819321),
  (30693,11446,1564,837932001491275),
  (30832,11543,1578,862676126194118),
  (30961,11642,1592,887897432743274),
  (31072,11741,1608,913590846150259),
  (31168,11843,1624,939751537920335),
  (31249,11948,1640,966375034332870),
  (31340,12051,1656,993457435075649),
  (31413,12154,1674,1020995579208775),
  (31469,12264,1690,1048986317417848),
  (31532,12369,1708,1077427024669426),
  (31580,12477,1726,1106314386960315),
  (31623,12586,1744,1135646893222787),
  (31681,12692,1762,1165422573962752),
  (31714,12803,1780,1195639386339107),
  (31742,12915,1798,1226296301622352),
  (31785,13024,1816,1257391224387700),
  (31813,13136,1834,1288923020479667),
  (31846,13247,1852,1320890215375798),
  (31866,13357,1872,1353291858332205),
  (31894,13469,1890,1386126523780745),
  (31914,13579,1910,1419392772567189),
  (31917,13696,1928,1453089850823914),
  (31965,13804,1946,1487217231737712),
  (31965,13918,1966,1521774122891387),
  (32147,13920,2028,1556017213290421),
  (32150,13920,2111,1588465258423452),
  (32160,13920,2193,1618909426106884),
  (32147,13920,2278,1647350869832580),
  (32159,13920,2360,1674124880175160),
  (32160,13920,2443,1698875033786619),
  (32160,13920,2526,1721818465427780),
  (32160,13920,2609,1743065597678400),
  (32153,13920,2694,1762758073572766),
  (32160,13920,2776,1780925267384000),
  (32160,13920,2859,1797436848799105),
  (32160,13920,2943,1812675580823922),
  (32160,13920,3026,1826343337038435),
  (32159,13920,3110,1838779780333420),
  (32160,13920,3192,1849793911804477),
  (32160,13920,3276,1859818999174810),
  (32159,13920,3360,1868639430732795),
  (32160,13920,3443,1876407314431797),
  (32160,13920,3525,1883054861152959),
  (32159,13920,3610,1888938358366545),
  (32160,13920,3692,1893877697575602),
  (32160,13920,3775,1898035894384834),
  (32159,13920,3860,1901489752687795),
  (32160,13920,3943,1904317397727172),
  (32160,13920,4026,1906503434146435),
  (32160,13920,4109,1908174275605863),
  (32160,13920,4193,1909410834179547),
  (32160,13920,4275,1910245107176709),
  (32160,13920,4320,1910570727471019),
  (32160,13920,4320,1910570727471019),
  (32160,13920,4320,1910570727471019),
  (32160,13920,4320,1910570727471019),
  (32160,13920,4320,1910570727471019)
]

def wSubPers24Get (wi : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (cond (Nat.blt wi 96) (cond (Nat.blt wi 48) (cond (Nat.blt wi 24) (cond (Nat.blt wi 12) (cond (Nat.blt wi 6) (cond (Nat.blt wi 3) (cond (Nat.blt wi 1) (0,0,0,0) (cond (Nat.blt wi 2) (234,85,10,2821950) (452,168,23,42134694))) (cond (Nat.blt wi 4) (688,251,34,208275181) (cond (Nat.blt wi 5) (910,335,46,650116672) (1145,420,56,1575637852)))) (cond (Nat.blt wi 9) (cond (Nat.blt wi 7) (1372,503,68,3251399784) (cond (Nat.blt wi 8) (1589,588,80,6002255320) (1821,670,92,10211961839))) (cond (Nat.blt wi 10) (2056,755,102,16324819974) (cond (Nat.blt wi 11) (2273,840,114,24840864180) (2500,923,126,36319924704))))) (cond (Nat.blt wi 18) (cond (Nat.blt wi 15) (cond (Nat.blt wi 13) (2740,1007,136,51381309448) (cond (Nat.blt wi 14) (2957,1092,148,70704800502) (3184,1175,160,95023936810))) (cond (Nat.blt wi 16) (3411,1258,172,125133033573) (cond (Nat.blt wi 17) (3641,1344,182,161890274821) (3868,1427,194,206206318977)))) (cond (Nat.blt wi 21) (cond (Nat.blt wi 19) (4095,1510,206,259049616377) (cond (Nat.blt wi 20) (4330,1595,216,321450583587) (4552,1679,228,394506670638))) (cond (Nat.blt wi 22) (4779,1762,240,479355635496) (cond (Nat.blt wi 23) (4996,1847,252,577204579140) (5231,1932,262,689321850426)))))) (cond (Nat.blt wi 36) (cond (Nat.blt wi 30) (cond (Nat.blt wi 27) (cond (Nat.blt wi 25) (5453,2016,274,817034297094) (cond (Nat.blt wi 26) (5680,2099,286,961717763560) (5907,2182,298,1124810555607))) (cond (Nat.blt wi 28) (6142,2267,308,1307826869391) (cond (Nat.blt wi 29) (6364,2351,320,1512316193604) (6591,2434,332,1739890752881)))) (cond (Nat.blt wi 33) (cond (Nat.blt wi 31) (6826,2519,342,1992229215714) (cond (Nat.blt wi 32) (7053,2602,354,2271082271748) (7275,2686,366,2578226824479))) (cond (Nat.blt wi 34) (7492,2771,378,2915510272227) (cond (Nat.blt wi 35) (7727,2856,388,3284859651060) (7954,2939,400,3688246655035))))) (cond (Nat.blt wi 42) (cond (Nat.blt wi 39) (cond (Nat.blt wi 37) (8176,3023,412,4127680767634) (cond (Nat.blt wi 38) (8403,3106,424,4605251769054) (8638,3191,434,5123134007271))) (cond (Nat.blt wi 40) (8865,3274,446,5683507031732) (cond (Nat.blt wi 41) (9087,3358,458,6288629436113) (9322,3443,468,6940830863469)))) (cond (Nat.blt wi 45) (cond (Nat.blt wi 43) (9549,3526,480,7642515640632) (cond (Nat.blt wi 44) (9766,3611,492,8396090936943) (9998,3693,504,9204054553638))) (cond (Nat.blt wi 46) (10233,3778,514,10068992635662) (cond (Nat.blt wi 47) (10450,3863,526,10993511919304) (10677,3946,538,11980266559620))))))) (cond (Nat.blt wi 72) (cond (Nat.blt wi 60) (cond (Nat.blt wi 54) (cond (Nat.blt wi 51) (cond (Nat.blt wi 49) (10899,4030,550,13031984427435) (cond (Nat.blt wi 50) (11134,4115,560,14151518722845) (11361,4198,572,15341665666163))) (cond (Nat.blt wi 52) (11588,4281,584,16605326696261) (cond (Nat.blt wi 53) (11818,4367,594,17945497321467) (12045,4450,606,19365225649602)))) (cond (Nat.blt wi 57) (cond (Nat.blt wi 55) (12272,4533,618,20867547726354) (cond (Nat.blt wi 56) (12489,4618,630,22455613475820) (12729,4702,640,24132675872736))) (cond (Nat.blt wi 58) (12956,4785,652,25901962712714) (cond (Nat.blt wi 59) (13173,4870,664,27766781455650) (13408,4955,674,29730503041725))))) (cond (Nat.blt wi 66) (cond (Nat.blt wi 63) (cond (Nat.blt wi 61) (13630,5039,686,31796646749280) (cond (Nat.blt wi 62) (13857,5122,698,33968635179062) (14084,5205,710,36250010222630))) (cond (Nat.blt wi 64) (14319,5290,720,38644432174800) (cond (Nat.blt wi 65) (14541,5374,732,41155590834591) (14768,5457,744,43787156858607)))) (cond (Nat.blt wi 69) (cond (Nat.blt wi 67) (14985,5542,756,46542916072989) (cond (Nat.blt wi 68) (15230,5625,766,49426815015422) (15452,5709,778,52442698068518))) (cond (Nat.blt wi 70) (15669,5794,790,55594494058722) (cond (Nat.blt wi 71) (15904,5879,800,58886253733170) (16131,5962,812,62322154509461)))))) (cond (Nat.blt wi 84) (cond (Nat.blt wi 78) (cond (Nat.blt wi 75) (cond (Nat.blt wi 73) (16353,6046,824,65906218044914) (cond (Nat.blt wi 74) (16580,6129,836,69642657870800) (16815,6214,846,73535795685297))) (cond (Nat.blt wi 76) (17042,6297,858,77589948676236) (cond (Nat.blt wi 77) (17264,6381,870,81809431475214) (17491,6464,882,86198667445276)))) (cond (Nat.blt wi 81) (cond (Nat.blt wi 79) (17726,6549,892,90762300314669) (cond (Nat.blt wi 80) (17943,6634,904,95504758307166) (18175,6716,916,100430637609054))) (cond (Nat.blt wi 82) (18410,6801,926,105544650537086) (cond (Nat.blt wi 83) (18627,6886,938,110851612666655) (18854,6969,950,116356186753130))))) (cond (Nat.blt wi 90) (cond (Nat.blt wi 87) (cond (Nat.blt wi 85) (19076,7053,962,122063208856574) (cond (Nat.blt wi 86) (19311,7138,972,127977705448353) (19538,7221,984,134104602976476))) (cond (Nat.blt wi 88) (19765,7304,996,140448840324112) (cond (Nat.blt wi 89) (19987,7388,1008,147015516005398) (20222,7473,1018,153809954690864)))) (cond (Nat.blt wi 93) (cond (Nat.blt wi 91) (20449,7556,1030,160837158843732) (cond (Nat.blt wi 92) (20666,7641,1042,168102403582688) (20906,7725,1052,175611061022459))) (cond (Nat.blt wi 94) (21123,7810,1064,183368568183710) (cond (Nat.blt wi 95) (21350,7893,1076,191380251677879) (21577,7976,1088,199651569285990)))))))) (cond (Nat.blt wi 144) (cond (Nat.blt wi 120) (cond (Nat.blt wi 108) (cond (Nat.blt wi 102) (cond (Nat.blt wi 99) (cond (Nat.blt wi 97) (21807,8062,1098,208188238659417) (cond (Nat.blt wi 98) (22034,8145,1110,216995804547090) (22261,8228,1122,226079835947293))) (cond (Nat.blt wi 100) (22496,8313,1132,235446089543084) (cond (Nat.blt wi 101) (22718,8397,1144,245100568142222) (22945,8480,1156,255048878648652)))) (cond (Nat.blt wi 105) (cond (Nat.blt wi 103) (23162,8565,1168,265296921198950) (cond (Nat.blt wi 104) (23397,8650,1178,275850790325420) (23629,8732,1190,286716546730866))) (cond (Nat.blt wi 106) (23846,8817,1202,297900094656620) (cond (Nat.blt wi 107) (24073,8900,1214,309407594087370) (24308,8985,1224,321245456931405))))) (cond (Nat.blt wi 114) (cond (Nat.blt wi 111) (cond (Nat.blt wi 109) (24530,9069,1236,333419767324845) (cond (Nat.blt wi 110) (24757,9152,1248,345936799801222) (24992,9237,1258,358802959098146))) (cond (Nat.blt wi 112) (25219,9320,1270,372024888302535) (cond (Nat.blt wi 113) (25441,9404,1282,385608835554111) (25668,9487,1294,399561321821112)))) (cond (Nat.blt wi 117) (cond (Nat.blt wi 115) (25903,9572,1304,413889161157678) (cond (Nat.blt wi 116) (26120,9657,1316,428598985366538) (26352,9739,1328,443697364231723))) (cond (Nat.blt wi 118) (26569,9824,1340,459191097579432) (cond (Nat.blt wi 119) (26804,9909,1350,475087324747590) (27031,9992,1362,491392685335546)))))) (cond (Nat.blt wi 132) (cond (Nat.blt wi 126) (cond (Nat.blt wi 123) (cond (Nat.blt wi 121) (27253,10076,1374,508114082563984) (cond (Nat.blt wi 122) (27488,10161,1384,525258647259191) (27715,10244,1396,542833641340002))) (cond (Nat.blt wi 124) (27942,10327,1408,560845902528306) (cond (Nat.blt wi 125) (28164,10411,1420,579302663826249) (28399,10496,1430,598211399556957)))) (cond (Nat.blt wi 129) (cond (Nat.blt wi 127) (28626,10579,1442,617579312220499) (cond (Nat.blt wi 128) (28843,10664,1454,637413675102561) (29083,10748,1464,657721868875942))) (cond (Nat.blt wi 130) (29300,10833,1476,678511806232104) (cond (Nat.blt wi 131) (29527,10916,1488,699790670454550) (29754,10999,1500,721565806352948))))) (cond (Nat.blt wi 138) (cond (Nat.blt wi 135) (cond (Nat.blt wi 133) (29966,11085,1512,743842287545926) (cond (Nat.blt wi 134) (30173,11172,1524,766620891377931) (30370,11261,1536,789898799835264))) (cond (Nat.blt wi 136) (30539,11352,1550,813670959819321) (cond (Nat.blt wi 137) (30693,11446,1564,837932001491275) (30832,11543,1578,862676126194118)))) (cond (Nat.blt wi 141) (cond (Nat.blt wi 139) (30961,11642,1592,887897432743274) (cond (Nat.blt wi 140) (31072,11741,1608,913590846150259) (31168,11843,1624,939751537920335))) (cond (Nat.blt wi 142) (31249,11948,1640,966375034332870) (cond (Nat.blt wi 143) (31340,12051,1656,993457435075649) (31413,12154,1674,1020995579208775))))))) (cond (Nat.blt wi 168) (cond (Nat.blt wi 156) (cond (Nat.blt wi 150) (cond (Nat.blt wi 147) (cond (Nat.blt wi 145) (31469,12264,1690,1048986317417848) (cond (Nat.blt wi 146) (31532,12369,1708,1077427024669426) (31580,12477,1726,1106314386960315))) (cond (Nat.blt wi 148) (31623,12586,1744,1135646893222787) (cond (Nat.blt wi 149) (31681,12692,1762,1165422573962752) (31714,12803,1780,1195639386339107)))) (cond (Nat.blt wi 153) (cond (Nat.blt wi 151) (31742,12915,1798,1226296301622352) (cond (Nat.blt wi 152) (31785,13024,1816,1257391224387700) (31813,13136,1834,1288923020479667))) (cond (Nat.blt wi 154) (31846,13247,1852,1320890215375798) (cond (Nat.blt wi 155) (31866,13357,1872,1353291858332205) (31894,13469,1890,1386126523780745))))) (cond (Nat.blt wi 162) (cond (Nat.blt wi 159) (cond (Nat.blt wi 157) (31914,13579,1910,1419392772567189) (cond (Nat.blt wi 158) (31917,13696,1928,1453089850823914) (31965,13804,1946,1487217231737712))) (cond (Nat.blt wi 160) (31965,13918,1966,1521774122891387) (cond (Nat.blt wi 161) (32147,13920,2028,1556017213290421) (32150,13920,2111,1588465258423452)))) (cond (Nat.blt wi 165) (cond (Nat.blt wi 163) (32160,13920,2193,1618909426106884) (cond (Nat.blt wi 164) (32147,13920,2278,1647350869832580) (32159,13920,2360,1674124880175160))) (cond (Nat.blt wi 166) (32160,13920,2443,1698875033786619) (cond (Nat.blt wi 167) (32160,13920,2526,1721818465427780) (32160,13920,2609,1743065597678400)))))) (cond (Nat.blt wi 180) (cond (Nat.blt wi 174) (cond (Nat.blt wi 171) (cond (Nat.blt wi 169) (32153,13920,2694,1762758073572766) (cond (Nat.blt wi 170) (32160,13920,2776,1780925267384000) (32160,13920,2859,1797436848799105))) (cond (Nat.blt wi 172) (32160,13920,2943,1812675580823922) (cond (Nat.blt wi 173) (32160,13920,3026,1826343337038435) (32159,13920,3110,1838779780333420)))) (cond (Nat.blt wi 177) (cond (Nat.blt wi 175) (32160,13920,3192,1849793911804477) (cond (Nat.blt wi 176) (32160,13920,3276,1859818999174810) (32159,13920,3360,1868639430732795))) (cond (Nat.blt wi 178) (32160,13920,3443,1876407314431797) (cond (Nat.blt wi 179) (32160,13920,3525,1883054861152959) (32159,13920,3610,1888938358366545))))) (cond (Nat.blt wi 186) (cond (Nat.blt wi 183) (cond (Nat.blt wi 181) (32160,13920,3692,1893877697575602) (cond (Nat.blt wi 182) (32160,13920,3775,1898035894384834) (32159,13920,3860,1901489752687795))) (cond (Nat.blt wi 184) (32160,13920,3943,1904317397727172) (cond (Nat.blt wi 185) (32160,13920,4026,1906503434146435) (32160,13920,4109,1908174275605863)))) (cond (Nat.blt wi 189) (cond (Nat.blt wi 187) (32160,13920,4193,1909410834179547) (cond (Nat.blt wi 188) (32160,13920,4275,1910245107176709) (32160,13920,4320,1910570727471019))) (cond (Nat.blt wi 191) (cond (Nat.blt wi 190) (32160,13920,4320,1910570727471019) (32160,13920,4320,1910570727471019)) (cond (Nat.blt wi 192) (32160,13920,4320,1910570727471019) (32160,13920,4320,1910570727471019)))))))))

def checkWSubPers24 : Bool :=
  (wSubPers24.size == PERS24_NW) &&
  (List.range PERS24_NW).all fun wi =>
    let e := wSubPers24[wi]!
    let (b, j, t, c) := e
    let Lw := wi * PERS24_WSTEP
    (wSubPers24Get wi == e) &&
    (c <= ambCount24000_lb32 b j t) &&
    (c == 0 || (b + 5 * j + 9 * t < Lw))

theorem wSubPers24_chk : checkWSubPers24 = true := by decide +kernel

def ambCount24000_lbFlat (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min (min J 13920) Bb
  let Tt := min T 4320
  let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
  let q2 := min Bb qFlat
  exact4dO1_8000 q2 Jj Tt

theorem ambCount24000_lbFlat_le (B J T : ℕ) : ambCount24000_lbFlat B J T ≤ ambCount24000_lb B J T := by
  unfold ambCount24000_lbFlat ambCount24000_lb; exact Nat.le_add_right _ _

def subMaxLB24 (B J T : ℕ) : ℕ :=
  max (ambCount24000_lbFlat B J T) (max (ambCount24000_lb B J T) (ambCount24000_lb32 B J T))

theorem subMaxLB24_le (B J T : ℕ) : subMaxLB24 B J T ≤ ambCount24000 B J T :=
  max_le ((ambCount24000_lbFlat_le B J T).trans (ambCount24000_lb_le B J T))
    (max_le (ambCount24000_lb_le B J T) (ambCount24000_lb32_le B J T))

def checkBoxRowFn24 (rowFn : ℕ → ℕ) (rb rj rt sc : ℕ) (wi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (wsb, wsj, wst, wsc) :: ws =>
    let rval := rowFn wi
    let ok : Bool :=
      if Nat.ble sc rval then true
      else if wi == 0 then false
      else if Nat.blt (rb + 5 * rj + 9 * rt) (wi * PERS24_WSTEP) then true
      else if wsc == 0 then false
      else
        let mb := min wsb rb; let mj := min wsj rj; let mt := min wst rt
        if mb == wsb && mj == wsj && mt == wst then Nat.ble (sc - wsc) rval
        else if Nat.ble (sc - ambCount24000_lbFlat mb mj mt) rval then true
        else if Nat.ble (sc - ambCount24000_lb mb mj mt) rval then true
        else Nat.ble (sc - ambCount24000_lb32 mb mj mt) rval
    ok && checkBoxRowFn24 rowFn rb rj rt sc (wi + 1) ws

theorem checkBoxRowFn24_sound (rowFn : ℕ → ℕ) (rb rj rt sc : ℕ) :
    ∀ (wi : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)),
      checkBoxRowFn24 rowFn rb rj rt sc wi ws = true →
      ∀ (k : ℕ) (hk : k < ws.length),
        let (wsb, wsj, wst, wsc) := ws[k]
        let c : ℕ :=
          if wi + k == 0 then sc
          else if (wi + k) * PERS24_WSTEP > rb + 5 * rj + 9 * rt then 0
          else if wsc == 0 then sc
          else
            let mb := min wsb rb; let mj := min wsj rj; let mt := min wst rt
            let sub := if mb == wsb && mj == wsj && mt == wst then wsc else subMaxLB24 mb mj mt
            sc - sub
        c ≤ rowFn (wi + k) := by
  intro wi ws
  induction ws generalizing wi with
  | nil => intro _ k hk; simp at hk
  | cons w ws ih =>
    intro hchk k hk
    rcases w with ⟨wsb, wsj, wst, wsc⟩
    unfold checkBoxRowFn24 at hchk
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      dsimp only at h1 ⊢
      by_cases hsc : Nat.ble sc (rowFn wi) = true
      · have hle : sc ≤ rowFn wi := Nat.le_of_ble_eq_true hsc
        split_ifs <;> omega
      · rw [ite_eq_right (fun h => absurd h hsc)] at h1
        by_cases hwi0 : (wi == 0) = true
        · simp only [hwi0, ite_true] at h1; cases h1
        · rw [ite_eq_right (fun h => absurd h hwi0)] at h1 ⊢
          by_cases hgt : wi * PERS24_WSTEP > rb + 5 * rj + 9 * rt
          · simp only [hgt, ↓reduceIte]; exact Nat.zero_le _
          · have hblt : (rb + 5 * rj + 9 * rt).blt (wi * PERS24_WSTEP) = false := by
              cases h : (rb + 5 * rj + 9 * rt).blt (wi * PERS24_WSTEP)
              · rfl
              · exfalso; rw [Nat.blt_eq] at h; omega
            simp only [hblt, Bool.false_eq_true, ite_false] at h1
            rw [ite_eq_right (fun h => absurd h hgt)]
            by_cases hwsc0 : (wsc == 0) = true
            · simp only [hwsc0, ite_true] at h1; cases h1
            · rw [ite_eq_right (fun h => absurd h hwsc0)] at h1 ⊢
              by_cases hhit : (min wsb rb == wsb && min wsj rj == wsj && min wst rt == wst) = true
              · simp only [hhit, ↓reduceIte] at h1 ⊢; exact Nat.le_of_ble_eq_true h1
              · rw [ite_eq_right (fun h => absurd h hhit)] at h1 ⊢
                set mb := min wsb rb; set mj := min wsj rj; set mt := min wst rt
                by_cases hfl : Nat.ble (sc - ambCount24000_lbFlat mb mj mt) (rowFn wi) = true
                · have h1' := Nat.le_of_ble_eq_true hfl
                  have h2' : ambCount24000_lbFlat mb mj mt ≤ subMaxLB24 mb mj mt := le_max_left _ _
                  omega
                · rw [ite_eq_right (fun h => absurd h hfl)] at h1
                  by_cases hlb : Nat.ble (sc - ambCount24000_lb mb mj mt) (rowFn wi) = true
                  · have h1' := Nat.le_of_ble_eq_true hlb
                    have h2' : ambCount24000_lb mb mj mt ≤ subMaxLB24 mb mj mt :=
                      (le_max_left _ _).trans (le_max_right _ _)
                    omega
                  · rw [ite_eq_right (fun h => absurd h hlb)] at h1
                    have h1' := Nat.le_of_ble_eq_true h1
                    have h2' : ambCount24000_lb32 mb mj mt ≤ subMaxLB24 mb mj mt :=
                      (le_max_right _ _).trans (le_max_right _ _)
                    omega
    | succ k' =>
      have h := ih (wi + 1) h2 k' (by simpa using hk)
      simpa only [show wi + 1 + k' = wi + (k' + 1) by omega, List.getElem_cons_succ] using h

def checkBoxMaxRowWith24 (rowFn : ℕ → ℕ) (v : ℕ) : Bool :=
  let v_thresh := v * PERS24_VSTEP
  let NB := B_MAX24000 / PERS24_SB + 1
  let NJ := J_MAX24000 / PERS24_SJ + 1
  let ij_max := if v_thresh <= PERS24_PAD then 0 else (v_thresh - PERS24_PAD + 5 * PERS24_SJ - 1) / (5 * PERS24_SJ)
  let nj_lim := min NJ (ij_max + 1)
  (List.range nj_lim).all fun ij =>
    let lhs := PERS24_PAD + 5 * ij * PERS24_SJ
    let ib := if v_thresh <= lhs then 0 else (v_thresh - lhs + PERS24_SB - 1) / PERS24_SB
    if NB <= ib then true
    else
      let rb := B_MAX24000 - ib * PERS24_SB
      let rj := J_MAX24000 - ij * PERS24_SJ
      let rt := min T_MAX24000 (rj / 3)
      let sc := ambCount24000_ub_shift rb rj rt (ib * PERS24_SB)
      checkBoxRowFn24 rowFn rb rj rt sc 0 wSubPers24.toList


end Koala6978.Jet4.Subcase2bPers24Base
