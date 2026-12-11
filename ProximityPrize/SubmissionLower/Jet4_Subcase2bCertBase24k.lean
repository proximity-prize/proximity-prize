import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Pure-`ℕ`/`ℤ` Certificate Base for `m = 24000`, `s = 2`, `h ≤ 2370` `Subcase 2b` (`Jet4_Subcase2bCertBase24k`)

Imports `Jet4_PrimaryRow4_24000` (`B_MAX = 32160, J_MAX = 13920, T_MAX = 4320`, `Q0 = 28800`,
`symCount24000 = 1911342284634230`, `layerNeed24000 = 699449443392357312`) and frozen
`Jet4_Subcase2bCertBase` (`capW8000`, `capInv8000`, `B_A`, `checkCopos3`, `canFitN`, `TileCert`, etc.).

Provides:
1. `ambCount24000` + `ambCount24000_lb32` (for `wSub24k`) + zero-`denomO1` `exact4dUltra_lb` / `polyJUltra_lb` / `ambLbFast24k`.
2. `capLinShift24000` + `jetExponents24000_linear_hull` + `ambCount24000_ub4_shift`.
3. `greedySq4M_blk` + `greedySq4M_blk_le` (5-block O(1) greedy LP lower bound).
4. `decodeStr91` compact printable-ASCII certificate stream decoder.
5. `wCapCountN24k`, `checkHStream24k`, `checkTypeAN24k`, `checkTypeBN24k`, `checkTileCert24k`, `checkBranch1Kill24k`
   (all summing `r ≥ 3` against `NEED_EFF_2370 = 691804074253820392`, ZERO `tag 36`!).
-/

namespace Koala6978.Jet4.Subcase2bCertBase24k

open Finset
open K1_13 (Shape InBox)
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp gradeWeight oldWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns capped_card mem_cappedColumns)
open Koala6978.Jet4.Row4Bank24000 (cap24000 cap24000_antitone jetExponents24000 jetExponents24000_finite
  jetColumns24000 jetColumns24000_card symCount24000 layerNeed24000 maxOrder24000)
open Koala6978.Jet4.Subcase2bCertBase
open scoped BigOperators

/-! ## Section 1: Locked `m = 24000, s = 2, h ≤ 2370` Constants -/

abbrev S4_24000 : ℕ := 1911342284634230
abbrev NEED_24000_2370 : ℕ := 699449443392357312
abbrev NEED_SHIFT2_2370 : ℕ := 695626758823088852
abbrev NEED_EFF_2370 : ℕ := 691804074253820392
abbrev B_MAX24000 : ℕ := 32160
abbrev J_MAX24000 : ℕ := 13920
abbrev T_MAX24000 : ℕ := 4320
abbrev Q0_24000 : ℕ := 28800
abbrev WSUB_STEP24000 : ℕ := 12
abbrev W_KILL_2370 : ℕ := 555

theorem need_eff_2370_eq : NEED_EFF_2370 + 2 * S4_24000 = NEED_SHIFT2_2370 := by decide
theorem need_shift2_2370_eq : NEED_SHIFT2_2370 + 2 * S4_24000 = NEED_24000_2370 := by decide

/-! ## Section 2: `m = 24000` Ambient Counting & Exact O(1) Formulas -/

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

/-- Pure `O(1)` exact 4D monomial count for flat untapered box `Box₄(b, j, t)` (`j ≤ b`). -/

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


theorem cappedCount_mono_u {d u₁ u₂ cap : ℤ} (h12 : u₁ ≤ u₂) :
    cappedCount d u₁ cap ≤ cappedCount d u₂ cap := by
  rw [← capped_card K1_13_2_2_2.proof, ← capped_card K1_13_2_2_2.proof]
  norm_cast
  apply Finset.card_le_card
  intro e he
  rw [mem_cappedColumns, mem_cumulativeColumns] at he ⊢
  exact ⟨⟨he.1.1, he.1.2.trans h12⟩, he.2⟩

theorem qFlat24000_cap_ge (J q : ℕ) (hJ : J ≤ 13920)
    (hq : q ≤ max 28799 ((1041100 - 25 * J) / 26)) : J ≤ cap24000 q := by
  unfold cap24000
  split_ifs with hlt
  · exact hJ
  · have hq' : q ≤ (1041100 - 25 * J) / 26 := by omega
    omega

private theorem cappedCount_nonneg (d u cap : ℕ) :
    0 ≤ cappedCount (d : ℤ) (u : ℤ) (cap : ℤ) := by
  rw [← capped_card K1_13_2_2_2.proof]; exact Nat.cast_nonneg _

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

/-- Pure `O(1)` 32-block Riemann LOWER bound on `ambCount24000 B J T` (matches C `ambCount_lb32`, used for `wSub24k`). -/
def taperSumLB32_24k (B J T : ℕ) : ℕ :=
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
  else exact4dO1_8000 28799 Jj Tt + taperSumLB32_24k Bb Jj Tt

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
    have hge_tail : taperSumLB32_24k Bb Jj Tt ≤ ambCount24000 Bb Jj Tt - ambCount24000 28799 Jj Tt := by
      rw [htail_nat]; unfold taperSumLB32_24k
      simp only [cappedNatPure_eq]
      exact riemann_blocks_sum_antitone_lb _ hanti 28799 Bb 32 (by decide) h28799B
    have hle : ambCount24000 28799 Jj Tt ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono h28799B le_rfl le_rfl
    change ambCount24000 28799 Jj Tt + taperSumLB32_24k Bb Jj Tt ≤ ambCount24000 Bb Jj Tt
    omega

/-! ### Section 2b: Zero-`denomO1` Pure-`ℕ` `exact4dUltra_lb`, `polyJUltra_lb`, and `ambLbFast24k` -/

/-- Zero-division-inside-polynomial lower bound on `exact4dO1_8000 b j t` (matches C `exact4dUltra_lb` bit-for-bit!). -/
def exact4dUltra_lb (b j t : ℕ) : ℕ :=
  let K := min (min t b) (j / 3)
  let n := K + 1
  let d1_2 := n * K
  let d2_6 := d1_2 * (2 * K + 1)
  let d3_4 := d1_2 * d1_2
  let C := j + 2
  let C2 := C * C
  let bb2 := 2 * b + 2
  let pos12 := 12 * bb2 * C2 * n + 6 * (C2 + 6 * j * C) * d1_2 + 18 * bb2 * d2_6 + 27 * d3_4
  let neg12 := 12 * j * C2 * n + 36 * bb2 * C * d1_2 + 2 * (9 * j + 6 * C) * d2_6 + 12 * n * (bb2 - j + n)
  (pos12 - neg12) / 96

theorem exact4dUltra_lb_le (b j t : ℕ) : exact4dUltra_lb b j t ≤ exact4dO1_8000 b j t := by
  unfold exact4dUltra_lb exact4dO1_8000
  set K0 := min (min t b) (j / 3)
  dsimp only
  have hsub1 : K0 + 1 - 1 = K0 := Nat.add_sub_cancel K0 1
  have hsub2 : 2 * (K0 + 1) - 1 = 2 * K0 + 1 := by omega
  rw [hsub1, hsub2]
  have hd1 : 2 * ((K0 + 1) * K0 / 2) = (K0 + 1) * K0 := by
    have hev : 2 ∣ (K0 + 1) * K0 := by
      rcases Nat.even_or_odd K0 with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(K0 + 1) * m, by rw [hm]; ring⟩
      · exact ⟨(m + 1) * K0, by rw [hm]; ring⟩
    exact Nat.mul_div_cancel' hev
  have hd2 : 6 * ((K0 + 1) * K0 * (2 * K0 + 1) / 6) = (K0 + 1) * K0 * (2 * K0 + 1) := by
    have hd2_2 : 2 ∣ (K0 + 1) * K0 * (2 * K0 + 1) :=
      dvd_mul_of_dvd_left ⟨(K0 + 1) * K0 / 2, hd1.symm⟩ _
    have hd2_3 : 3 ∣ (K0 + 1) * K0 * (2 * K0 + 1) := by
      have hmod : K0 % 3 = 0 ∨ K0 % 3 = 1 ∨ K0 % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · refine ⟨(K0 + 1) * (K0 / 3) * (2 * K0 + 1), ?_⟩
        have hk : K0 = 3 * (K0 / 3) := by omega
        calc (K0 + 1) * K0 * (2 * K0 + 1) = (K0 + 1) * (3 * (K0 / 3)) * (2 * K0 + 1) := by nth_rw 2 [hk]
          _ = 3 * ((K0 + 1) * (K0 / 3) * (2 * K0 + 1)) := by ring
      · refine ⟨(K0 + 1) * K0 * ((2 * K0 + 1) / 3), ?_⟩
        have hk : 2 * K0 + 1 = 3 * ((2 * K0 + 1) / 3) := by omega
        calc (K0 + 1) * K0 * (2 * K0 + 1) = (K0 + 1) * K0 * (3 * ((2 * K0 + 1) / 3)) := by rw [← hk]
          _ = 3 * ((K0 + 1) * K0 * ((2 * K0 + 1) / 3)) := by ring
      · refine ⟨((K0 + 1) / 3) * K0 * (2 * K0 + 1), ?_⟩
        have hk : K0 + 1 = 3 * ((K0 + 1) / 3) := by omega
        calc (K0 + 1) * K0 * (2 * K0 + 1) = (3 * ((K0 + 1) / 3)) * K0 * (2 * K0 + 1) := by rw [← hk]
          _ = 3 * (((K0 + 1) / 3) * K0 * (2 * K0 + 1)) := by ring
    exact Nat.mul_div_cancel' ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2_2 hd2_3)
  set d1 := (K0 + 1) * K0 / 2
  set d2 := (K0 + 1) * K0 * (2 * K0 + 1) / 6
  set C := j + 2
  set C2 := C * C
  set bb2 := 2 * b + 2
  have hd3 : 4 * (d1 * d1) = ((K0 + 1) * K0) * ((K0 + 1) * K0) := by
    calc 4 * (d1 * d1) = (2 * d1) * (2 * d1) := by ring
      _ = ((K0 + 1) * K0) * ((K0 + 1) * K0) := by rw [hd1]
  have hpos : 12 * (bb2 * C2 * (K0 + 1) + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * (d1 * d1)) =
      12 * bb2 * C2 * (K0 + 1) + 6 * (C2 + 6 * j * C) * ((K0 + 1) * K0) +
        18 * bb2 * ((K0 + 1) * K0 * (2 * K0 + 1)) + 27 * (((K0 + 1) * K0) * ((K0 + 1) * K0)) := by
    calc 12 * (bb2 * C2 * (K0 + 1) + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * (d1 * d1))
        = 12 * bb2 * C2 * (K0 + 1) + 6 * (C2 + 6 * j * C) * (2 * d1) +
            18 * bb2 * (6 * d2) + 27 * (4 * (d1 * d1)) := by ring
      _ = _ := by rw [hd1, hd2, hd3]
  have hneg : 12 * (j * C2 * (K0 + 1) + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2) =
      12 * j * C2 * (K0 + 1) + 36 * bb2 * C * ((K0 + 1) * K0) +
        2 * (9 * j + 6 * C) * ((K0 + 1) * K0 * (2 * K0 + 1)) := by
    calc 12 * (j * C2 * (K0 + 1) + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2)
        = 12 * j * C2 * (K0 + 1) + 36 * bb2 * C * (2 * d1) + 2 * (9 * j + 6 * C) * (6 * d2) := by ring
      _ = _ := by rw [hd1, hd2]
  have hcnt : (K0 + 1 + j % 2) / 2 ≤ K0 + 1 := by omega
  have hsumK : (K0 + 1 + j % 2) / 2 * (1 - j % 2 + (K0 + 1 + j % 2) / 2 - 1) ≤ (K0 + 1) * (K0 + 1) :=
    Nat.mul_le_mul hcnt (by omega)
  have hodd : (bb2 - j) * ((K0 + 1 + j % 2) / 2) +
      (K0 + 1 + j % 2) / 2 * (1 - j % 2 + (K0 + 1 + j % 2) / 2 - 1) ≤ (K0 + 1) * (bb2 - j + (K0 + 1)) := by
    have h1 : (bb2 - j) * ((K0 + 1 + j % 2) / 2) ≤ (bb2 - j) * (K0 + 1) := Nat.mul_le_mul_left _ hcnt
    have h2 : (bb2 - j) * (K0 + 1) + (K0 + 1) * (K0 + 1) = (K0 + 1) * (bb2 - j + (K0 + 1)) := by ring
    omega
  rw [← hpos, ← hneg]
  set P := bb2 * C2 * (K0 + 1) + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * (d1 * d1)
  set N0 := j * C2 * (K0 + 1) + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2
  set O0 := (bb2 - j) * ((K0 + 1 + j % 2) / 2) +
      (K0 + 1 + j % 2) / 2 * (1 - j % 2 + (K0 + 1 + j % 2) / 2 - 1)
  have h12 : 12 * (K0 + 1) * (bb2 - j + (K0 + 1)) = 12 * ((K0 + 1) * (bb2 - j + (K0 + 1))) := by ring
  rw [h12]
  have hsub : 12 * P - (12 * N0 + 12 * ((K0 + 1) * (bb2 - j + (K0 + 1)))) ≤ 12 * (P - N0 - O0) := by omega
  have hdiv : (12 * P - (12 * N0 + 12 * ((K0 + 1) * (bb2 - j + (K0 + 1))))) / 96 ≤ (12 * (P - N0 - O0)) / 96 :=
    Nat.div_le_div_right hsub
  omega

/-- Zero-`denomO1` lower bound on `cappedCount u u T` (`∑_{k=0}^{min(T, u/3)} pairs(u - 3k)`). -/
def polyJUltra_lb (u T : ℕ) : ℕ :=
  let K := min T (u / 3)
  let n := K + 1
  let d1_2 := n * K
  let d2_6 := d1_2 * (2 * K + 1)
  let C := u + 2
  let pos := 6 * C * C * n + 9 * d2_6
  let neg := 18 * C * d1_2 + 6 * n
  (pos - neg) / 24

theorem polyJUltra_lb_le_cappedCount (u T : ℕ) :
    polyJUltra_lb u T ≤ (cappedCount (u : ℤ) (u : ℤ) (T : ℤ)).toNat := by
  have hcard_eq : (cappedCount (u : ℤ) (u : ℤ) (T : ℤ)).toNat = (cappedColumns (u : ℤ) (u : ℤ) (T : ℤ)).card := by
    have h := capped_card K1_13_2_2_2.proof (u : ℤ) (u : ℤ) (T : ℤ)
    omega
  rw [hcard_eq]
  set K := min T (u / 3)
  set n := K + 1
  let fib (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range ((u - 3 * k) / 2 + 1)).sigma fun m2 => Finset.range (u - 3 * k - 2 * m2 + 1)
  let dom : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range n).sigma fib
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  have hdom_le : dom.card ≤ (cappedColumns (u : ℤ) (u : ℤ) (T : ℤ)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => Finsupp.equivFunOnFinite.symm ![u - (x.2.2 + x.2.1 + x.1), x.2.2, x.2.1, x.1]) ?_ ?_
    · rintro ⟨k, ⟨m2, m1⟩⟩ hx
      rw [Finset.mem_coe] at hx ⊢
      simp only [dom, fib, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hk, hm2, hm1⟩ := hx
      rw [mem_cappedColumns, mem_cumulativeColumns]
      set m : JetExp := Finsupp.equivFunOnFinite.symm ![u - (m1 + m2 + k), m1, m2, k]
      have h0 : m 0 = u - (m1 + m2 + k) := rfl
      have h1 : m 1 = m1 := rfl
      have h2 : m 2 = m2 := rfl
      have h3 : m 3 = k := rfl
      have hle_u : m1 + m2 + k ≤ u := by omega
      have hG : m.weight gradeWeight = u := by rw [hsumG, h0, h1, h2, h3]; omega
      have hO : m.weight oldWeight ≤ u := by rw [hsumO, h1, h2, h3]; omega
      exact ⟨⟨by exact_mod_cast hG, by exact_mod_cast hO⟩, by rw [h3]; exact_mod_cast (by omega : k ≤ T)⟩
    · rintro ⟨k1, ⟨m21, m11⟩⟩ _ ⟨k2, ⟨m22, m12⟩⟩ _ heq
      have h1 : m11 = m12 := congrArg (fun f : JetExp => f 1) heq
      have h2 : m21 = m22 := congrArg (fun f : JetExp => f 2) heq
      have h3 : k1 = k2 := congrArg (fun f : JetExp => f 3) heq
      subst h1; subst h2; subst h3; rfl
  -- Lower bound each fiber: 4 * (fib k).card >= (u - 3k + 2)^2 - 1
  have hfib : ∀ k ∈ Finset.range n,
      (((u + 2 : ℤ) - 3 * (k : ℤ)) ^ 2 - 1) ≤ 4 * ((fib k).card : ℤ) := by
    intro k hk
    have hk' : 3 * k ≤ u := by have := Finset.mem_range.mp hk; omega
    set r := u - 3 * k
    have hr_cast : (r : ℤ) = (u : ℤ) - 3 * (k : ℤ) := by omega
    have hcard_f : (fib k).card = ∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) := by
      simp [fib, Finset.card_sigma, Finset.card_range, r]
    rw [hcard_f]
    have hsum_r : ∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) = (r / 2 + 1) * (r + 1 - r / 2) := by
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
    rw [hsum_r]
    have hmodZ : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + ((r % 2 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod r 2).symm
    have hrem : ((r % 2 : ℕ) : ℤ) = 0 ∨ ((r % 2 : ℕ) : ℤ) = 1 := by omega
    have hle : r / 2 ≤ r + 1 := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    rcases hrem with h0 | h1 <;> nlinarith
  have hsum_all : (∑ k ∈ Finset.range n, (((u + 2 : ℤ) - 3 * (k : ℤ)) ^ 2 - 1)) ≤ 4 * (dom.card : ℤ) := by
    have hcd : (dom.card : ℤ) = ∑ k ∈ Finset.range n, ((fib k).card : ℤ) := by
      simp [dom, Finset.card_sigma, Nat.cast_sum]
    rw [hcd, Finset.mul_sum]
    exact Finset.sum_le_sum hfib
  -- Evaluate 6 * sum_{k=0}^{n-1} ((u+2 - 3k)^2 - 1) = 6*(u+2)^2*n - 18*(u+2)*d1_2 + 9*d2_6 - 6*n
  have hs1 : 2 * (∑ k ∈ Finset.range n, (k : ℤ)) = (n : ℤ) * (K : ℤ) := by
    have h0 := Finset.sum_range_id n
    have h2 : 2 * (n * K / 2) = n * K := by
      rcases Nat.even_or_odd K with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Nat.mul_div_cancel' ⟨n * q, by dsimp only [n]; rw [hq]; ring⟩
      · exact Nat.mul_div_cancel' ⟨(q + 1) * K, by dsimp only [n]; rw [hq]; ring⟩
    have hz : ((∑ x ∈ Finset.range n, x : ℕ) : ℤ) = ((n * K / 2 : ℕ) : ℤ) := by
      rw [Nat.add_sub_cancel] at h0; exact_mod_cast h0
    rw [Nat.cast_sum] at hz
    have h2z : 2 * ((n * K / 2 : ℕ) : ℤ) = (n : ℤ) * (K : ℤ) := by exact_mod_cast h2
    linarith
  have hs2 : 6 * (∑ k ∈ Finset.range n, (k : ℤ) ^ 2) = (n : ℤ) * (K : ℤ) * (2 * (K : ℤ) + 1) := by
    have hgen : ∀ m : ℕ, 6 * (∑ k ∈ Finset.range (m + 1), (k : ℤ) ^ 2) =
        ((m + 1 : ℕ) : ℤ) * (m : ℤ) * (2 * (m : ℤ) + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    exact hgen K
  have hpoly : 6 * (∑ k ∈ Finset.range n, (((u + 2 : ℤ) - 3 * (k : ℤ)) ^ 2 - 1)) =
      6 * ((u + 2 : ℤ) ^ 2) * (n : ℤ) + 9 * ((n : ℤ) * (K : ℤ) * (2 * (K : ℤ) + 1)) -
        18 * (u + 2 : ℤ) * ((n : ℤ) * (K : ℤ)) - 6 * (n : ℤ) := by
    have hexp : ∀ k ∈ Finset.range n,
        6 * (((u + 2 : ℤ) - 3 * (k : ℤ)) ^ 2 - 1) =
          (6 * (u + 2 : ℤ) ^ 2 - 6) - 36 * (u + 2 : ℤ) * (k : ℤ) + 54 * (k : ℤ) ^ 2 := fun k _ => by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination -18 * (u + 2 : ℤ) * hs1 + 9 * hs2
  have h24 : (6 * (u + 2) * (u + 2) * n + 9 * (n * K * (2 * K + 1)) : ℕ) -
      (18 * (u + 2) * (n * K) + 6 * n) ≤ 24 * dom.card := by
    apply Nat.sub_le_of_le_add
    have h6 : 6 * (∑ k ∈ Finset.range n, (((u + 2 : ℤ) - 3 * (k : ℤ)) ^ 2 - 1)) ≤ 24 * (dom.card : ℤ) := by
      linarith
    rw [hpoly] at h6
    have hz : ((6 * (u + 2) * (u + 2) * n + 9 * (n * K * (2 * K + 1)) : ℕ) : ℤ) ≤
        ((24 * dom.card + (18 * (u + 2) * (n * K) + 6 * n) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hz
  unfold polyJUltra_lb
  dsimp only
  have hdiv : ((6 * (u + 2) * (u + 2) * n + 9 * (n * K * (2 * K + 1))) -
      (18 * (u + 2) * (n * K) + 6 * n)) / 24 ≤ dom.card := by omega
  exact hdiv.trans hdom_le

/-- Zero-`denomO1` fast lower bound on `ambCount24000 B J T` (matches C `ambLbFast` bit-for-bit!). -/
def ambLbFast24k (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min J 13920
  let Tt := min T 4320
  if Bb < Jj then exact4dUltra_lb Bb Bb Tt
  else
    let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
    let q2 := min Bb qFlat
    let base := exact4dUltra_lb q2 Jj Tt
    if Bb ≤ q2 then base
    else
      let qm := (q2 + Bb) / 2
      let cM := cap24000 qm
      let cB := cap24000 Bb
      base + (qm - q2) * polyJUltra_lb (min cM Jj) Tt + (Bb - qm) * polyJUltra_lb (min cB Jj) Tt

theorem ambLbFast24k_le (B J T : ℕ) : ambLbFast24k B J T ≤ ambCount24000 B J T := by
  rw [ambCount24000_clamp]
  unfold ambLbFast24k
  set Bb := min B 32160
  set Jj := min J 13920
  set Tt := min T 4320
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  change (if Bb < Jj then exact4dUltra_lb Bb Bb Tt
    else
      let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
      let q2 := min Bb qFlat
      if Bb ≤ q2 then exact4dUltra_lb q2 Jj Tt
      else
        let qm := (q2 + Bb) / 2
        exact4dUltra_lb q2 Jj Tt + (qm - q2) * polyJUltra_lb (min (cap24000 qm) Jj) Tt +
          (Bb - qm) * polyJUltra_lb (min (cap24000 Bb) Jj) Tt) ≤ ambCount24000 Bb Jj Tt
  by_cases hlt : Bb < Jj
  · rw [ite_eq_left hlt]
    have hBbJ : Bb ≤ 13920 := by omega
    have hcap : ∀ q ≤ Bb, Bb ≤ cap24000 q := fun q hq => by
      unfold cap24000; rw [ite_eq_left (by omega)]; exact hBbJ
    calc exact4dUltra_lb Bb Bb Tt
        ≤ exact4dO1_8000 Bb Bb Tt := exact4dUltra_lb_le Bb Bb Tt
      _ = ambCount24000 Bb Bb Tt := exact4dO1Raw_eq_ambCount24000 Bb Bb Tt hB hBbJ hT le_rfl hcap
      _ ≤ ambCount24000 Bb Jj Tt := ambCount24000_mono le_rfl (by omega) le_rfl
  · rw [ite_eq_right hlt]
    set qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
    set q2 := min Bb qFlat
    change (if Bb ≤ q2 then exact4dUltra_lb q2 Jj Tt
      else
        let qm := (q2 + Bb) / 2
        exact4dUltra_lb q2 Jj Tt + (qm - q2) * polyJUltra_lb (min (cap24000 qm) Jj) Tt +
          (Bb - qm) * polyJUltra_lb (min (cap24000 Bb) Jj) Tt) ≤ ambCount24000 Bb Jj Tt
    have hq2B : q2 ≤ Bb := min_le_left _ _
    have hJq2 : Jj ≤ q2 := by dsimp only [q2, qFlat]; omega
    have hbase : exact4dUltra_lb q2 Jj Tt ≤ ambCount24000 q2 Jj Tt := by
      calc exact4dUltra_lb q2 Jj Tt
          ≤ exact4dO1_8000 q2 Jj Tt := exact4dUltra_lb_le q2 Jj Tt
        _ = ambCount24000 q2 Jj Tt := exact4dO1Raw_eq_ambCount24000 q2 Jj Tt (hq2B.trans hB) hJ hT hJq2
              (fun q hq => qFlat24000_cap_ge Jj q hJ (hq.trans (min_le_right _ _)))
    by_cases hBq2 : Bb ≤ q2
    · rw [ite_eq_left hBq2]
      exact hbase.trans (ambCount24000_mono hq2B le_rfl le_rfl)
    · rw [ite_eq_right hBq2]
      have hsumB := ambCount24000_eq_sum Bb Jj Tt hB hJ hT
      have hsum2 := ambCount24000_eq_sum q2 Jj Tt (hq2B.trans hB) hJ hT
      set qm := (q2 + Bb) / 2
      have hq2m : q2 ≤ qm := by omega
      have hqmB : qm ≤ Bb := by omega
      have hsplit : Finset.range (Bb + 1) = (Finset.range (q2 + 1) ∪ Finset.Ioc q2 qm) ∪ Finset.Ioc qm Bb := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd1 : Disjoint (Finset.range (q2 + 1)) (Finset.Ioc q2 qm) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
      have hd2 : Disjoint (Finset.range (q2 + 1) ∪ Finset.Ioc q2 qm) (Finset.Ioc qm Bb) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, ← hsum2] at hsumB
      have hslice_lb : ∀ (q_hi q : ℕ), q2 < q → q ≤ q_hi → q_hi ≤ Bb →
          (polyJUltra_lb (min (cap24000 q_hi) Jj) Tt : ℤ) ≤
            cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
        intro q_hi q hqgt hqle hhiB
        have hq28800 : 28800 ≤ q := by dsimp only [q2, qFlat] at hqgt; omega
        have hcap_le_q : cap24000 q ≤ q := by unfold cap24000; rw [ite_eq_right (by omega)]; omega
        rw [min_eq_right hcap_le_q]
        set u := min (cap24000 q_hi) Jj
        have hu_cap : u ≤ cap24000 q := (min_le_left _ _).trans (cap24000_antitone hqle)
        have hu_J : u ≤ Jj := min_le_right _ _
        have h1 : (polyJUltra_lb u Tt : ℤ) ≤ cappedCount (u : ℤ) (u : ℤ) (Tt : ℤ) := by
          have h0 := polyJUltra_lb_le_cappedCount u Tt
          have hnn := cappedCount_nonneg u u Tt
          omega
        exact h1.trans ((cappedCount_mono_d (Int.natCast_nonneg u) (by exact_mod_cast hu_cap)).trans
          (cappedCount_mono_u (by exact_mod_cast hu_J)))
      have hseg1 : ((qm - q2) * polyJUltra_lb (min (cap24000 qm) Jj) Tt : ℤ) ≤
          ∑ q ∈ Finset.Ioc q2 qm, cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
        calc ((qm - q2) * polyJUltra_lb (min (cap24000 qm) Jj) Tt : ℤ)
            = ∑ _ ∈ Finset.Ioc q2 qm, (polyJUltra_lb (min (cap24000 qm) Jj) Tt : ℤ) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hq2m]
          _ ≤ _ := Finset.sum_le_sum fun q hq => hslice_lb qm q (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hqmB
      have hseg2 : ((Bb - qm) * polyJUltra_lb (min (cap24000 Bb) Jj) Tt : ℤ) ≤
          ∑ q ∈ Finset.Ioc qm Bb, cappedCount ((min q (cap24000 q) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
        calc ((Bb - qm) * polyJUltra_lb (min (cap24000 Bb) Jj) Tt : ℤ)
            = ∑ _ ∈ Finset.Ioc qm Bb, (polyJUltra_lb (min (cap24000 Bb) Jj) Tt : ℤ) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hqmB]
          _ ≤ _ := Finset.sum_le_sum fun q hq => hslice_lb Bb q (lt_of_le_of_lt hq2m (Finset.mem_Ioc.mp hq).1)
              (Finset.mem_Ioc.mp hq).2 le_rfl
      dsimp only
      have hbaseZ : (exact4dUltra_lb q2 Jj Tt : ℤ) ≤ (ambCount24000 q2 Jj Tt : ℤ) := by exact_mod_cast hbase
      have hz : ((exact4dUltra_lb q2 Jj Tt + (qm - q2) * polyJUltra_lb (min (cap24000 qm) Jj) Tt +
          (Bb - qm) * polyJUltra_lb (min (cap24000 Bb) Jj) Tt : ℕ) : ℤ) ≤ (ambCount24000 Bb Jj Tt : ℤ) := by
        push_cast [Nat.cast_sub hq2m, Nat.cast_sub hqmB]
        linarith
      exact_mod_cast hz

/-! ### Section 2c: `m = 24000` Shifted Convex-Hull Upper Bound `ambCount24000_ub4_shift` -/

/-- Exact convex-hull linear cap `5723 * q + 3361 * u ≤ 211601797 - 5723 * shift` merged with `cap24000`. -/
def capLinShift24000 (q shift : ℕ) : ℕ :=
  max (min 13920 ((211601797 - 5723 * shift - 5723 * q) / 3361)) (cap24000 q)

theorem capLinShift24000_antitone (shift : ℕ) : Antitone (fun q => capLinShift24000 q shift) := by
  intro a b hab
  unfold capLinShift24000
  exact max_le_max (min_le_min_left 13920 (Nat.div_le_div_right (by omega))) (cap24000_antitone hab)

theorem jetExponents24000_linear_hull {m : JetExp} (hm : m ∈ jetExponents24000) :
    5723 * m.weight gradeWeight + 3361 * (m 1 + m 2 + m 3) ≤ 211601797 := by
  rcases hm with ⟨hq, hj, ht, hcap⟩
  have hsumO : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  have hu : m 1 + m 2 + m 3 ≤ 13920 := by omega
  unfold cap24000 at hcap
  split_ifs at hcap with hlt
  · omega
  · have hq28800 : 28800 ≤ m.weight gradeWeight := by omega
    have hmul : 25 * (m 1 + m 2 + m 3) ≤ 1041100 - 26 * m.weight gradeWeight := by omega
    have hlin : ∀ q ∈ Finset.Icc 28800 32160, 5723 * q + 3361 * ((1041100 - 26 * q) / 25) ≤ 211601797 := by
      decide
    have hqmem := hlin (m.weight gradeWeight) (Finset.mem_Icc.mpr ⟨hq28800, hq⟩)
    omega

def jetExponentsShift24000 (B J T shift : ℕ) : Set JetExp :=
  { m | m.weight gradeWeight ≤ min B 32160 ∧ m.weight oldWeight ≤ min J 13920 ∧ m 3 ≤ min T 4320 ∧
        m 1 + m 2 + m 3 ≤ capLinShift24000 (m.weight gradeWeight) shift }

theorem jetExponentsShift24000_finite (B J T shift : ℕ) : (jetExponentsShift24000 B J T shift).Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) (min B 32160)).subset
    (fun _ h => h.1)

def flatSmallUB4 (B J T : ℕ) : ℕ :=
  let base := cappedNatPure 0 J T
  if B == 0 then base
  else
    let nblk := min B 4
    let tail := (List.range nblk).foldl (fun acc k =>
      let prev := (B * k) / nblk
      let cur  := (B * (k + 1)) / nblk
      acc + (cur - prev) * cappedNatPure cur J T) 0
    base + tail

/-- Pure `O(1)` 4-block Riemann UPPER bound on `|(jetExponentsShift24000 rb rj rt shift).toFinset|`
(matches C `ambCount_ub_shift` bit-for-bit!). -/
def ambCount24000_ub4_shift (rb rj rt shift : ℕ) : ℕ :=
  let Bb := min rb 32160
  let Jj := min rj 13920
  let Tt := min rt 4320
  if Bb < 28800 then
    if Bb < Jj then min (flatSmallUB4 Bb Jj Tt) S4_24000
    else exact4dO1_8000 Bb Jj Tt
  else
    let rem := Bb - 28799
    let tail := (List.range 4).foldl (fun acc k =>
      let prev := 28799 + (rem * k) / 4
      let cur  := 28799 + (rem * (k + 1)) / 4
      acc + (cur - prev) * cappedNatPure (capLinShift24000 (prev + 1) shift) Jj Tt) 0
    exact4dO1_8000 28799 Jj Tt + tail

theorem ambCount24000_ub4_shift_ge (rb rj rt shift : ℕ) :
    (jetExponentsShift24000_finite rb rj rt shift).toFinset.card ≤ ambCount24000_ub4_shift rb rj rt shift := by
  set Bb := min rb 32160
  set Jj := min rj 13920
  set Tt := min rt 4320
  have hB : Bb ≤ 32160 := min_le_right _ _
  have hJ : Jj ≤ 13920 := min_le_right _ _
  have hT : Tt ≤ 4320 := min_le_right _ _
  have hsumG (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
  have hsumO (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
  have hcard_eq : ((jetExponentsShift24000_finite rb rj rt shift).toFinset.card : ℤ) =
      ∑ q ∈ Finset.range (Bb + 1),
        cappedCount ((min q (capLinShift24000 q shift) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ) := by
    let S := (jetExponentsShift24000_finite rb rj rt shift).toFinset
    let Tset := (Finset.range (Bb + 1)).sigma fun q =>
      cappedColumns ((min q (capLinShift24000 q shift) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ)
    let mk4 (a0 a1 a2 a3 : ℕ) : JetExp := Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
    have hmk0 (a0 a1 a2 a3 : ℕ) : mk4 a0 a1 a2 a3 0 = a0 := rfl
    have hmk1 (a0 a1 a2 a3 : ℕ) : mk4 a0 a1 a2 a3 1 = a1 := rfl
    have hmk2 (a0 a1 a2 a3 : ℕ) : mk4 a0 a1 a2 a3 2 = a2 := rfl
    have hmk3 (a0 a1 a2 a3 : ℕ) : mk4 a0 a1 a2 a3 3 = a3 := rfl
    let trim (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (min q (capLinShift24000 q shift) - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    let fill (q : ℕ) (m : JetExp) : JetExp :=
      mk4 (q - (m 1 + m 2 + m 3)) (m 1) (m 2) (m 3)
    have hbij : S.card = Tset.card := by
      refine Finset.card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
        (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Set.Finite.mem_toFinset] at hm
        rcases hm with ⟨hmB, hmJ, hmT, hmC⟩
        have hq : m.weight gradeWeight < Bb + 1 := Nat.lt_succ_of_le hmB
        have hdiff : m 1 + m 2 + m 3 ≤ min (m.weight gradeWeight) (capLinShift24000 (m.weight gradeWeight) shift) :=
          le_min (by rw [hsumG]; omega) hmC
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
        rw [mem_cappedColumns, mem_cumulativeColumns]
        have htG : (trim (m.weight gradeWeight) m).weight gradeWeight =
            min (m.weight gradeWeight) (capLinShift24000 (m.weight gradeWeight) shift) := by
          rw [hsumG]; simp only [trim, hmk0, hmk1, hmk2, hmk3]; omega
        have htO : (trim (m.weight gradeWeight) m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [trim, hmk1, hmk2, hmk3]
        exact ⟨⟨by exact_mod_cast htG, by rw [htO]; exact_mod_cast hmJ⟩, by exact_mod_cast hmT⟩
      · rintro ⟨q, m⟩ hu
        have hq : q < Bb + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hu).1
        have hm := (Finset.mem_sigma.mp hu).2
        rw [mem_cappedColumns, mem_cumulativeColumns] at hm
        have hmG : m.weight gradeWeight = min q (capLinShift24000 q shift) := by exact_mod_cast hm.1.1
        have hmO : m.weight oldWeight ≤ Jj := by exact_mod_cast hm.1.2
        have hm3 : m 3 ≤ Tt := by exact_mod_cast hm.2
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift24000 q shift) := by rw [← hmG, hsumG]; omega
        have hfG : (fill q m).weight gradeWeight = q := by
          rw [hsumG]; simp only [fill, hmk0, hmk1, hmk2, hmk3]; omega
        have hfO : (fill q m).weight oldWeight = m.weight oldWeight := by
          rw [hsumO, hsumO]; simp only [fill, hmk1, hmk2, hmk3]
        have hfD : (fill q m) 1 + (fill q m) 2 + (fill q m) 3 = m 1 + m 2 + m 3 := by
          simp only [fill, hmk1, hmk2, hmk3]
        rw [Set.Finite.mem_toFinset]; dsimp only
        exact ⟨by omega, by omega, by exact hm3, by rw [hfG, hfD]; exact hdiff.trans (min_le_right _ _)⟩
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
        have hmG : m.weight gradeWeight = min q (capLinShift24000 q shift) := by exact_mod_cast hm.1.1
        have hdiff : m 1 + m 2 + m 3 ≤ min q (capLinShift24000 q shift) := by rw [← hmG, hsumG]; omega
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
    exact Finset.sum_congr rfl fun q _ => capped_card K1_13_2_2_2.proof _ _ _
  unfold ambCount24000_ub4_shift
  change (jetExponentsShift24000_finite rb rj rt shift).toFinset.card ≤
    if Bb < 28800 then
      if Bb < Jj then min (flatSmallUB4 Bb Jj Tt) S4_24000
      else exact4dO1_8000 Bb Jj Tt
    else
      exact4dO1_8000 28799 Jj Tt + (List.range 4).foldl (fun acc k =>
        let prev := 28799 + ((Bb - 28799) * k) / 4
        let cur  := 28799 + ((Bb - 28799) * (k + 1)) / 4
        acc + (cur - prev) * cappedNatPure (capLinShift24000 (prev + 1) shift) Jj Tt) 0
  split_ifs with hlt28800 hBJ
  · -- Bb < 28800 and Bb < Jj: subset of ambCount24000 Bb Jj Tt <= min(flatSmallUB4, S4)
    have hsub : (jetExponentsShift24000_finite rb rj rt shift).toFinset.card ≤ ambCount24000 Bb Jj Tt := by
      unfold ambCount24000
      apply Finset.card_le_card
      intro m hm
      rw [Set.Finite.mem_toFinset] at hm
      rcases hm with ⟨hmB, hmJ, hmT, _⟩
      rw [Finset.mem_filter, jetColumns24000, Set.Finite.mem_toFinset]
      refine ⟨⟨hmB.trans hB, hmJ.trans hJ, hmT.trans hT, ?_⟩, ?_⟩
      · unfold cap24000; rw [ite_eq_left (by omega)]
        have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by rw [hsumO]; omega
        omega
      · simp only [fitsBox24000, decide_eq_true_eq]; exact ⟨hmB, hmJ, hmT⟩
    refine le_min ?_ (hsub.trans (ambCount24000_le_S4 Bb Jj Tt))
    have hsum_le : (jetExponentsShift24000_finite rb rj rt shift).toFinset.card ≤
        ∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat := by
      have h1 : ((jetExponentsShift24000_finite rb rj rt shift).toFinset.card : ℤ) ≤
          ((∑ q ∈ Finset.range (Bb + 1), (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hcard_eq, Nat.cast_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [Int.toNat_of_nonneg (cappedCount_nonneg q Jj Tt)]
        exact cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast min_le_left q _)
      exact_mod_cast h1
    refine hsum_le.trans ?_
    unfold flatSmallUB4
    by_cases hB0 : Bb = 0
    · rw [hB0]; simp [cappedNatPure_eq]
    · have hbeq : (Bb == 0) = false := beq_false_of_ne hB0
      rw [hbeq]; dsimp only
      have hsplit0 : Finset.range (Bb + 1) = {0} ∪ Finset.Ioc 0 Bb := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]; omega
      have hd0 : Disjoint ({0} : Finset ℕ) (Finset.Ioc 0 Bb) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit0, Finset.sum_union hd0, Finset.sum_singleton]
      have hmono : Monotone (fun q : ℕ => (cappedCount (q : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) := fun a b hab =>
        Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast hab))
      have htail := riemann_blocks_sum_monotone_ub _ hmono Bb (min Bb 4) (by omega)
      simp only [cappedNatPure_eq, Bool.false_eq_true, ↓reduceIte] at htail ⊢
      omega
  · -- Bb < 28800 and Jj <= Bb: exact4dO1_8000 Bb Jj Tt = ambCount24000 Bb Jj Tt
    have hsub : (jetExponentsShift24000_finite rb rj rt shift).toFinset.card ≤ ambCount24000 Bb Jj Tt := by
      unfold ambCount24000
      apply Finset.card_le_card
      intro m hm
      rw [Set.Finite.mem_toFinset] at hm
      rcases hm with ⟨hmB, hmJ, hmT, _⟩
      rw [Finset.mem_filter, jetColumns24000, Set.Finite.mem_toFinset]
      refine ⟨⟨hmB.trans hB, hmJ.trans hJ, hmT.trans hT, ?_⟩, ?_⟩
      · unfold cap24000; rw [ite_eq_left (by omega)]
        have : m 1 + m 2 + m 3 ≤ m.weight oldWeight := by rw [hsumO]; omega
        omega
      · simp only [fitsBox24000, decide_eq_true_eq]; exact ⟨hmB, hmJ, hmT⟩
    rw [exact4dO1Raw_eq_ambCount24000 Bb Jj Tt hB hJ hT (by omega) (fun q hq => by
      unfold cap24000; rw [ite_eq_left (by omega)]; exact hJ)]
    exact hsub
  · -- 28800 <= Bb: split at 28799!
    have h28799B : 28799 ≤ Bb := by omega
    have hflat : exact4dO1_8000 28799 Jj Tt = ambCount24000 28799 Jj Tt :=
      exact4dO1Raw_eq_ambCount24000 28799 Jj Tt (by omega) hJ hT (by omega) (fun q hq => by
        unfold cap24000; rw [ite_eq_left (by omega)]; exact hJ)
    rw [hflat]
    have hsplit : Finset.range (Bb + 1) = Finset.range (28799 + 1) ∪ Finset.Ioc 28799 Bb := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (28799 + 1)) (Finset.Ioc 28799 Bb) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hcard_eq
    have hlow : (∑ q ∈ Finset.range (28799 + 1),
        cappedCount ((min q (capLinShift24000 q shift) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ)) ≤
        (ambCount24000 28799 Jj Tt : ℤ) := by
      rw [ambCount24000_eq_sum 28799 Jj Tt (by omega) hJ hT]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq' : q < 28800 := Finset.mem_range.mp hq
      have hcap24 : cap24000 q = 13920 := by unfold cap24000; exact ite_eq_left hq'
      have hcapL : capLinShift24000 q shift = 13920 := by
        unfold capLinShift24000; rw [hcap24]; omega
      rw [hcap24, hcapL]
    have htail_le : (∑ q ∈ Finset.Ioc 28799 Bb,
        cappedCount ((min q (capLinShift24000 q shift) : ℕ) : ℤ) (Jj : ℤ) (Tt : ℤ)) ≤
        ∑ q ∈ Finset.Ioc 28799 Bb,
          ((cappedCount (capLinShift24000 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℤ) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Int.toNat_of_nonneg (cappedCount_nonneg _ Jj Tt)]
      exact cappedCount_mono_d (Int.natCast_nonneg _) (by exact_mod_cast min_le_right q _)
    have hanti : Antitone (fun q => (cappedCount (capLinShift24000 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat) :=
      fun a b hab => Int.toNat_le_toNat (cappedCount_mono_d (Int.natCast_nonneg _)
        (by exact_mod_cast capLinShift24000_antitone shift hab))
    have hriem := riemann_blocks_sum_antitone _ hanti 28799 Bb 4 (by decide) h28799B
    have hriem2 : ∑ q ∈ Finset.Ioc 28799 Bb, (cappedCount (capLinShift24000 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat ≤ (List.range 4).foldl (fun acc k => let prev := 28799 + ((Bb - 28799) * k) / 4; let cur := 28799 + ((Bb - 28799) * (k + 1)) / 4; acc + (cur - prev) * cappedNatPure (capLinShift24000 (prev + 1) shift) Jj Tt) 0 := by simpa only [cappedNatPure_eq] using hriem
    have hcast : ((∑ q ∈ Finset.Ioc 28799 Bb,
        (cappedCount (capLinShift24000 q shift : ℤ) (Jj : ℤ) (Tt : ℤ)).toNat : ℕ) : ℤ) ≤
        (((List.range 4).foldl (fun acc k =>
          let prev := 28799 + ((Bb - 28799) * k) / 4
          let cur := 28799 + ((Bb - 28799) * (k + 1)) / 4
          acc + (cur - prev) * cappedNatPure (capLinShift24000 (prev + 1) shift) Jj Tt) 0 : ℕ) : ℤ) := by
      exact_mod_cast hriem2
    rw [Nat.cast_sum] at hcast
    omega

/-! ## Section 3: 5-Block O(1) Greedy LP Lower Bound (`greedySq4M_blk` + `greedySq4M_blk_le`) -/

def greedyBlockStep (r a b cap4 rem lin : ℕ) : ℕ × ℕ :=
  if rem == 0 || b ≤ a || cap4 == 0 then (rem, lin)
  else
    let len := b - a
    let totCap := len * cap4
    let use := min rem totCap
    let q := use / cap4
    let remStep := use % cap4
    let fullSum := cap4 * q * (2 * (r - a) - q)
    let partSum := if remStep == 0 then 0 else remStep * (2 * (r - a - q - 1) + 1)
    (rem - use, lin + fullSum + partSum)

def greedySq4M_blk (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let L := min (2 * J) r
  let W_h := B + 5 * J + 9 * T
  let j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
  let rem0 := s_hi * MA_u
  let (rem1, lin1) := greedyBlockStep r 0 j_flat (4 * MA_u) rem0 0
  if rem1 == 0 || L ≤ j_flat then 4 * r * r * MA_u - lin1
  else
    let span := L - j_flat
    let b1 := j_flat + span / 4
    let b2 := j_flat + (2 * span) / 4
    let b3 := j_flat + (3 * span) / 4
    let (rem2, lin2) := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) rem1 lin1
    let (rem3, lin3) := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) rem2 lin2
    let (rem4, lin4) := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) rem3 lin3
    let (_, lin5)    := greedyBlockStep r b3 L  (4 * tailCapU MA_u B J T (b3 + 1)) rem4 lin4
    4 * r * r * MA_u - lin5

/-! ## Section 3b: `tag 37` 3-Disjoint-Strip Linearization + Pure-`ℕ` 3D Farkas Verifier -/

/-- Pure-`ℕ` lower bound on `∑_{k=0}^{min(T, u/3)} ((u - 3*k)/2 + 1)`. -/
def puNatUltra_lb (u T : ℕ) : ℕ :=
  let K := min T (u / 3)
  let n := K + 1
  (2 * (u + 2) * n - (3 * n * K + 2 * n)) / 4

theorem puNatUltra_lb_le (u T : ℕ) :
    puNatUltra_lb u T ≤ ∑ k ∈ Finset.range (min T (u / 3) + 1), ((u - 3 * k) / 2 + 1) := by
  set K := min T (u / 3)
  set n := K + 1
  have h1 : ∀ k ∈ Finset.range n, (u : ℤ) + 1 - 3 * (k : ℤ) ≤ 2 * (((u - 3 * k) / 2 + 1 : ℕ) : ℤ) := by
    intro k hk
    have hk' : 3 * k ≤ u := by have := Finset.mem_range.mp hk; omega
    have hmod : u - 3 * k = 2 * ((u - 3 * k) / 2) + (u - 3 * k) % 2 := (Nat.div_add_mod _ 2).symm
    have hrem : (u - 3 * k) % 2 ≤ 1 := by omega
    omega
  have hsum : ∑ k ∈ Finset.range n, ((u : ℤ) + 1 - 3 * (k : ℤ)) ≤
      2 * ((∑ k ∈ Finset.range n, ((u - 3 * k) / 2 + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum h1
  have hs1 : 2 * (∑ k ∈ Finset.range n, (k : ℤ)) = (n : ℤ) * (K : ℤ) := by
    have h0 := Finset.sum_range_id n
    have h2 : 2 * (n * K / 2) = n * K := by
      rcases Nat.even_or_odd K with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Nat.mul_div_cancel' ⟨n * q, by dsimp only [n]; rw [hq]; ring⟩
      · exact Nat.mul_div_cancel' ⟨(q + 1) * K, by dsimp only [n]; rw [hq]; ring⟩
    have hz : ((∑ x ∈ Finset.range n, x : ℕ) : ℤ) = ((n * K / 2 : ℕ) : ℤ) := by
      rw [Nat.add_sub_cancel] at h0; exact_mod_cast h0
    rw [Nat.cast_sum] at hz
    have h2z : 2 * ((n * K / 2 : ℕ) : ℤ) = (n : ℤ) * (K : ℤ) := by exact_mod_cast h2
    linarith
  have heval : 2 * ∑ k ∈ Finset.range n, ((u : ℤ) + 1 - 3 * (k : ℤ)) =
      2 * ((u + 2 : ℕ) : ℤ) * (n : ℤ) - (3 * (n : ℤ) * (K : ℤ) + 2 * (n : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; linarith
  have h4 : 2 * (u + 2) * n - (3 * n * K + 2 * n) ≤
      4 * ∑ k ∈ Finset.range n, ((u - 3 * k) / 2 + 1) := by
    apply Nat.sub_le_of_le_add
    have hz : ((2 * (u + 2) * n : ℕ) : ℤ) ≤
        ((4 * ∑ k ∈ Finset.range n, ((u - 3 * k) / 2 + 1) + (3 * n * K + 2 * n) : ℕ) : ℤ) := by
      have hL : ((2 * (u + 2) * n : ℕ) : ℤ) = 2 * ((u + 2 : ℕ) : ℤ) * (n : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hR : ((4 * ∑ k ∈ Finset.range n, ((u - 3 * k) / 2 + 1) + (3 * n * K + 2 * n) : ℕ) : ℤ) =
          4 * ((∑ k ∈ Finset.range n, ((u - 3 * k) / 2 + 1) : ℕ) : ℤ) + (3 * (n : ℤ) * (K : ℤ) + 2 * (n : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
      rw [hL, hR]; linarith
    exact_mod_cast hz
  unfold puNatUltra_lb
  dsimp only
  exact Nat.div_le_of_le_mul (by linarith [h4])

/-- Pure-`ℕ` 3-disjoint-strip lower slopes `(mb, mj, mt)` on `H = [hb_lo..hb_hi] × [hj_lo..hj_hi] × [ht_lo..ht_hi]`. -/
def cutSlopes24k (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
  let B1 := B2b - hb_hi; let J1 := B2j - hj_hi; let T1 := B2t - ht_hi
  let cap_b := cap24000 B2b
  let u_b := min (min (B1 + 1) cap_b) J1
  let mb := polyJUltra_lb u_b T1
  let mj :=
    if J0 ≤ 13920 then
      let qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
      if hb_lo + J0 ≤ qf_J0 && J0 ≤ B1 then
        (min B1 (qf_J0 - hb_lo) - J0 + 1) * puNatUltra_lb (J1 + 1) T1
      else 0
    else 0
  let mt :=
    if 3 * T0 ≤ J1 && J1 ≤ 13920 then
      let qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      if hb_lo + J1 ≤ qf_J1 && J1 ≤ B1 then
        let r := J1 - 3 * T0
        let h2 := r / 2
        (min B1 (qf_J1 - hb_lo) - J1 + 1) * (h2 + 1) * (r + 1 - h2)
      else 0
    else 0
  (mb, mj, mt)

private theorem cap24000_ge_of_le_qf {q u : ℕ} (hu : u ≤ 13920)
    (hq : q ≤ min 32160 ((1041100 - 25 * u) / 26)) : u ≤ cap24000 q := by
  unfold cap24000
  split_ifs with hlt
  · exact hu
  · have hq2 : q ≤ (1041100 - 25 * u) / 26 := hq.trans (min_le_right _ _)
    omega

private theorem sum_range_odd_pairs (r : ℕ) :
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

/-- **3-Disjoint-Strip Cardinality Bound:**
For any `(hb, hj, ht) ∈ [hb_lo..hb_hi] × [hj_lo..hj_hi] × [ht_lo..ht_hi]` inside `(B2b, B2j, B2t)`,
the 3 disjoint strips `(StripB, StripJ, StripT)` inside `jetExponentsShift24000(B0, J0, T0, hb_lo)`
yield `#(S_h) + mb*(hb - hb_lo) + mj*(hj - hj_lo) + mt*(ht - ht_lo) ≤ ambCount24000_ub4_shift B0 J0 T0 hb_lo`! -/
theorem card_jetExponentsShift24000_sub_strips_le
    {B2b B2j B2t hb_lo hb hb_hi hj_lo hj hj_hi ht_lo ht ht_hi : ℕ}
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    (hhb1 : hb_lo ≤ hb) (hhb2 : hb ≤ hb_hi) (hhb3 : hb_hi ≤ B2b)
    (hhj1 : hj_lo ≤ hj) (hhj2 : hj ≤ hj_hi) (hhj3 : hj_hi ≤ B2j)
    (hht1 : ht_lo ≤ ht) (hht2 : ht ≤ ht_hi) (hht3 : ht_hi ≤ B2t) :
    let sl := cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
    (jetExponentsShift24000_finite (B2b - hb) (B2j - hj) (B2t - ht) hb).toFinset.card +
      sl.1 * (hb - hb_lo) + sl.2.1 * (hj - hj_lo) + sl.2.2 * (ht - ht_lo) ≤
      ambCount24000_ub4_shift (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo := by
  set B0 := B2b - hb_lo; set J0 := B2j - hj_lo; set T0 := B2t - ht_lo
  set B1 := B2b - hb_hi; set J1 := B2j - hj_hi; set T1 := B2t - ht_hi
  set db := hb - hb_lo; set dj := hj - hj_lo; set dt := ht - ht_lo
  set S0 := (jetExponentsShift24000_finite B0 J0 T0 hb_lo).toFinset
  set Sh := (jetExponentsShift24000_finite (B2b - hb) (B2j - hj) (B2t - ht) hb).toFinset
  have hsumG : ∀ m : JetExp, m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := fun m => by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
  have hsumO : ∀ m : JetExp, m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := fun m => by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
  have hB0_eq : B2b - hb = B0 - db := by omega
  have hJ0_eq : B2j - hj = J0 - dj := by omega
  have hT0_eq : B2t - ht = T0 - dt := by omega
  have hB0_le : B0 ≤ 32160 := by have : B_MAX24000 = 32160 := rfl; omega
  have hJ0_le : J0 ≤ 13920 := by have : J_MAX24000 = 13920 := rfl; omega
  have hT0_le : T0 ≤ 4320 := by have : T_MAX24000 = 4320 := rfl; omega
  -- Helper: construct `JetExp` from `(m0, m1, m2, m3)`
  let mkE : ℕ → ℕ → ℕ → ℕ → JetExp := fun m0 m1 m2 m3 =>
    Finsupp.equivFunOnFinite.symm ![m0, m1, m2, m3]
  have hmkE : ∀ a b c d, mkE a b c d 0 = a ∧ mkE a b c d 1 = b ∧ mkE a b c d 2 = c ∧ mkE a b c d 3 = d := by
    intro a b c d; refine ⟨rfl, rfl, rfl, rfl⟩
  -- 0. `Sh ⊆ S0`
  have hSh_sub : Sh ⊆ S0 := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm ⊢
    rcases hm with ⟨h1, h2, h3, h4⟩
    refine ⟨h1.trans (by omega), h2.trans (by omega), h3.trans (by omega), h4.trans ?_⟩
    unfold capLinShift24000
    exact max_le_max (min_le_min_left 13920 (Nat.div_le_div_right (by omega))) le_rfl
  -- 1. Strip B: `q ∈ Ioc (B0 - db) B0`, `m ∈ cappedColumns u_b u_b T1`
  set u_b := min (min (B1 + 1) (cap24000 B2b)) J1
  let stripB : Finset JetExp := S0.filter fun m => B0 - db < m.weight gradeWeight
  have hB_card : polyJUltra_lb u_b T1 * db ≤ stripB.card := by
    let domB : Finset (ℕ × JetExp) := (Finset.Ioc (B0 - db) B0) ×ˢ cappedColumns (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)
    let fB : ℕ × JetExp → JetExp := fun p => mkE (p.1 - (p.2 1 + p.2 2 + p.2 3)) (p.2 1) (p.2 2) (p.2 3)
    have hfB_mem : ∀ p ∈ domB, fB p ∈ stripB := by
      intro ⟨q, m⟩ hp
      simp only [domB, Finset.mem_product, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨hq1, hq2⟩, hm_cap⟩
      rw [mem_cappedColumns, mem_cumulativeColumns] at hm_cap
      have hmG : m.weight gradeWeight = u_b := by exact_mod_cast hm_cap.1.1
      have hmO : m.weight oldWeight ≤ u_b := by exact_mod_cast hm_cap.1.2
      have hm3 : m 3 ≤ T1 := by exact_mod_cast hm_cap.2
      have hcapB : cap24000 B2b ≤ cap24000 q := cap24000_antitone (by omega)
      have hle_u : m 1 + m 2 + m 3 ≤ u_b := by rw [hsumO] at hmO; omega
      have hle_q : m 1 + m 2 + m 3 ≤ q := by omega
      have hG : (fB (q, m)).weight gradeWeight = q := by
        rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
      have hO : (fB (q, m)).weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
        rw [hsumO]; simp only [fB, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨by rw [hG]; omega, by rw [hO]; rw [hsumO] at hmO; omega, by simp [fB, hmkE]; omega, ?_⟩, by rw [hG]; omega⟩
      rw [hG]; simp only [fB, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
      exact (hle_u.trans (by omega : u_b ≤ cap24000 q)).trans (le_max_right _ _)
    have hfB_inj : Set.InjOn fB (domB : Set (ℕ × JetExp)) := by
      intro ⟨q1, m1⟩ h1 ⟨q2, m2⟩ h2 heq
      simp only [Finset.mem_coe, domB, Finset.mem_product, Finset.mem_Ioc] at h1 h2
      have hm1 := h1.2; rw [mem_cappedColumns, mem_cumulativeColumns] at hm1
      have hm2 := h2.2; rw [mem_cappedColumns, mem_cumulativeColumns] at hm2
      have hm1G : m1.weight gradeWeight = u_b := by exact_mod_cast hm1.1.1
      have hm2G : m2.weight gradeWeight = u_b := by exact_mod_cast hm2.1.1
      have hm1O : m1.weight oldWeight ≤ u_b := by exact_mod_cast hm1.1.2
      have hm2O : m2.weight oldWeight ≤ u_b := by exact_mod_cast hm2.1.2
      have hle1 : m1 1 + m1 2 + m1 3 ≤ q1 := by rw [hsumO] at hm1O; omega
      have hle2 : m2 1 + m2 2 + m2 3 ≤ q2 := by rw [hsumO] at hm2O; omega
      have hG1 : (fB (q1, m1)).weight gradeWeight = q1 := by
        rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
      have hG2 : (fB (q2, m2)).weight gradeWeight = q2 := by
        rw [hsumG]; simp only [fB, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
      have hq : q1 = q2 := by rw [← hG1, ← hG2, heq]
      have h1_eq : m1 1 = m2 1 := by have := congrArg (fun e : JetExp => e 1) heq; simpa [fB, hmkE] using this
      have h2_eq : m1 2 = m2 2 := by have := congrArg (fun e : JetExp => e 2) heq; simpa [fB, hmkE] using this
      have h3_eq : m1 3 = m2 3 := by have := congrArg (fun e : JetExp => e 3) heq; simpa [fB, hmkE] using this
      have hm : m1 = m2 := by
        ext i; fin_cases i
        · change m1 0 = m2 0; rw [hsumG] at hm1G hm2G; omega
        · exact h1_eq
        · exact h2_eq
        · exact h3_eq
      exact Prod.ext hq hm
    have hcard := Finset.card_le_card_of_injOn fB (fun p hp => hfB_mem p hp) hfB_inj
    rw [Finset.card_product, Nat.card_Ioc] at hcard
    have hsub_db : B0 - (B0 - db) = db := by omega
    rw [hsub_db, mul_comm] at hcard
    have hcc : (cappedCount (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)).toNat = (cappedColumns (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)).card := by
      have h := capped_card K1_13_2_2_2.proof (u_b : ℤ) (u_b : ℤ) (T1 : ℤ)
      omega
    rw [← hcc] at hcard
    exact (Nat.mul_le_mul_right db (polyJUltra_lb_le_cappedCount u_b T1)).trans hcard
  -- 2. Strip J: `q ≤ B1`, `u ∈ Ioc (J0 - dj) J0`, `m 3 ≤ T1`
  let stripJ : Finset JetExp := S0.filter fun m =>
    m.weight gradeWeight ≤ B1 ∧ J0 - dj < m.weight oldWeight ∧ m 3 ≤ T1
  set mj := (cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi).2.1
  have hJ_card : mj * dj ≤ stripJ.card := by
    dsimp only [mj, cutSlopes24k]
    rw [ite_eq_left hJ0_le]
    set qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
    by_cases hcond : (hb_lo + J0 ≤ qf_J0 && J0 ≤ B1) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set q_hi_j := min B1 (qf_J0 - hb_lo)
      set K := min T1 ((J1 + 1) / 3)
      let fibJ : Finset ((_ : ℕ) × ℕ) := (Finset.range (K + 1)).sigma fun k => Finset.range ((J1 + 1 - 3 * k) / 2 + 1)
      let domJ := ((Finset.Icc J0 q_hi_j) ×ˢ (Finset.Ioc (J0 - dj) J0)) ×ˢ fibJ
      let fJ : (ℕ × ℕ) × ((_ : ℕ) × ℕ) → JetExp := fun p =>
        let q := p.1.1; let u := p.1.2; let k := p.2.1; let m2 := p.2.2
        mkE (q - (u - m2 - 2 * k)) (u - 3 * k - 2 * m2) m2 k
      have hfJ_mem : ∀ p ∈ domJ, fJ p ∈ stripJ := by
        intro ⟨⟨q, u⟩, ⟨k, m2⟩⟩ hp
        simp only [domJ, fibJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
          Finset.mem_sigma, Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hu1, hu2⟩⟩, ⟨hk, hm2⟩⟩
        have hcapJ : J0 ≤ cap24000 q := cap24000_ge_of_le_qf hJ0_le (by omega)
        have hG : (fJ ((q, u), ⟨k, m2⟩)).weight gradeWeight = q := by
          rw [hsumG]; simp only [fJ, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        have hO : (fJ ((q, u), ⟨k, m2⟩)).weight oldWeight = u := by
          rw [hsumO]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨by rw [hG]; omega, by rw [hO]; omega, by simp [fJ, hmkE]; omega, ?_⟩,
          by rw [hG]; omega, by rw [hO]; omega, by simp [fJ, hmkE]; omega⟩
        rw [hG]; simp only [fJ, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
        exact (by omega : u - 3 * k - 2 * m2 + m2 + k ≤ cap24000 q).trans (le_max_right _ _)
      have hfJ_inj : Set.InjOn fJ (domJ : Set ((ℕ × ℕ) × ((_ : ℕ) × ℕ))) := by
        intro ⟨⟨q1, u1⟩, ⟨k1, m21⟩⟩ h1 ⟨⟨q2, u2⟩, ⟨k2, m22⟩⟩ h2 heq
        simp only [Finset.mem_coe, domJ, fibJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
          Finset.mem_sigma, Finset.mem_range] at h1 h2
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
      calc (q_hi_j - J0 + 1) * puNatUltra_lb (J1 + 1) T1 * dj
          = (q_hi_j + 1 - J0) * dj * puNatUltra_lb (J1 + 1) T1 := by
            have : q_hi_j - J0 + 1 = q_hi_j + 1 - J0 := by omega
            rw [this]; ring
        _ ≤ (q_hi_j + 1 - J0) * dj * ∑ k ∈ Finset.range (K + 1), ((J1 + 1 - 3 * k) / 2 + 1) :=
            Nat.mul_le_mul_left _ hpu
        _ ≤ stripJ.card := hcard
    · rw [ite_eq_right hcond, zero_mul]; exact Nat.zero_le _
  -- 3. Strip T: `q ≤ B1`, `T0 - dt < m 3`
  let stripT : Finset JetExp := S0.filter fun m =>
    m.weight gradeWeight ≤ B1 ∧ T0 - dt < m 3
  set mt := (cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi).2.2
  have hT_card : mt * dt ≤ stripT.card := by
    dsimp only [mt, cutSlopes24k]
    by_cases h1 : (3 * T0 ≤ J1 && J1 ≤ 13920) = true
    · rw [ite_eq_left h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      set qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      by_cases h2 : (hb_lo + J1 ≤ qf_J1 && J1 ≤ B1) = true
      · rw [ite_eq_left h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        set q_hi_t := min B1 (qf_J1 - hb_lo)
        set r := J1 - 3 * T0
        let fibT : Finset ((_ : ℕ) × ℕ) := (Finset.range (r / 2 + 1)).sigma fun m2 => Finset.range (r - 2 * m2 + 1)
        let domT := ((Finset.Icc J1 q_hi_t) ×ˢ (Finset.Ioc (T0 - dt) T0)) ×ˢ fibT
        let fT : (ℕ × ℕ) × ((_ : ℕ) × ℕ) → JetExp := fun p =>
          let q := p.1.1; let k := p.1.2; let m2 := p.2.1; let m1 := p.2.2
          mkE (q - (m1 + m2 + k)) m1 m2 k
        have hfT_mem : ∀ p ∈ domT, fT p ∈ stripT := by
          intro ⟨⟨q, k⟩, ⟨m2, m1⟩⟩ hp
          simp only [domT, fibT, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
            Finset.mem_sigma, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hk1, hk2⟩⟩, ⟨hm2, hm1⟩⟩
          have hcapT : J1 ≤ cap24000 q := cap24000_ge_of_le_qf h1.2 (by omega)
          have hG : (fT ((q, k), ⟨m2, m1⟩)).weight gradeWeight = q := by
            rw [hsumG]; simp only [fT, (hmkE _ _ _ _).1, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]; omega
          have hO : (fT ((q, k), ⟨m2, m1⟩)).weight oldWeight = m1 + 2 * m2 + 3 * k := by
            rw [hsumO]; simp only [fT, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨⟨by rw [hG]; omega, by rw [hO]; omega, by simp [fT, hmkE]; omega, ?_⟩,
            by rw [hG]; omega, by simp [fT, hmkE]; omega⟩
          rw [hG]; simp only [fT, (hmkE _ _ _ _).2.1, (hmkE _ _ _ _).2.2.1, (hmkE _ _ _ _).2.2.2]
          exact (by omega : m1 + m2 + k ≤ cap24000 q).trans (le_max_right _ _)
        have hfT_inj : Set.InjOn fT (domT : Set ((ℕ × ℕ) × ((_ : ℕ) × ℕ))) := by
          intro ⟨⟨q1, k1⟩, ⟨m21, m11⟩⟩ h1' ⟨⟨q2, k2⟩, ⟨m22, m12⟩⟩ h2' heq
          simp only [Finset.mem_coe, domT, fibT, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc,
            Finset.mem_sigma, Finset.mem_range] at h1' h2'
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
          exact sum_range_odd_pairs r
        rw [hfib_card, show T0 - (T0 - dt) = dt by omega] at hcard
        have hqeq : q_hi_t - J1 + 1 = q_hi_t + 1 - J1 := by omega
        calc (q_hi_t - J1 + 1) * (r / 2 + 1) * (r + 1 - r / 2) * dt
            = (q_hi_t + 1 - J1) * dt * ((r / 2 + 1) * (r + 1 - r / 2)) := by rw [hqeq]; ring
          _ ≤ stripT.card := hcard
      · rw [ite_eq_right h2, zero_mul]; exact Nat.zero_le _
    · rw [ite_eq_right h1, zero_mul]; exact Nat.zero_le _
  -- 4. Pairwise disjointness of `Sh, stripB, stripJ, stripT` inside `S0`!
  have hd_hB : Disjoint Sh stripB := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Set.Finite.mem_toFinset] at hm1
    have := (Finset.mem_filter.mp hm2).2
    have := hm1.1; omega
  have hd_hJ : Disjoint Sh stripJ := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Set.Finite.mem_toFinset] at hm1
    have := (Finset.mem_filter.mp hm2).2.2.1
    have := hm1.2.1; omega
  have hd_hT : Disjoint Sh stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Set.Finite.mem_toFinset] at hm1
    have := (Finset.mem_filter.mp hm2).2.2
    have := hm1.2.2.1; omega
  have hd_BJ : Disjoint stripB stripJ := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have := (Finset.mem_filter.mp hm1).2
    have := (Finset.mem_filter.mp hm2).2.1; omega
  have hd_BT : Disjoint stripB stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have := (Finset.mem_filter.mp hm1).2
    have := (Finset.mem_filter.mp hm2).2.1; omega
  have hd_JT : Disjoint stripJ stripT := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have := (Finset.mem_filter.mp hm1).2.2.2
    have := (Finset.mem_filter.mp hm2).2.2; omega
  have hunion_sub : Sh ∪ stripB ∪ stripJ ∪ stripT ⊆ S0 :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hSh_sub (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hcard_union : (Sh ∪ stripB ∪ stripJ ∪ stripT).card = Sh.card + stripB.card + stripJ.card + stripT.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd_hB]
    · exact Finset.disjoint_union_left.mpr ⟨hd_hJ, hd_BJ⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_hT, hd_BT⟩, hd_JT⟩
  have hle_S0 : Sh.card + stripB.card + stripJ.card + stripT.card ≤ S0.card := by
    rw [← hcard_union]; exact Finset.card_le_card hunion_sub
  have hS0_ub : S0.card ≤ ambCount24000_ub4_shift B0 J0 T0 hb_lo := ambCount24000_ub4_shift_ge B0 J0 T0 hb_lo
  change Sh.card + polyJUltra_lb u_b T1 * db + mj * dj + mt * dt ≤ ambCount24000_ub4_shift B0 J0 T0 hb_lo
  omega

/-- Pure-`ℕ` 3D linear Farkas witness verifier: proves `ab*db + aj*dj + at_*dt > need`
for all `0 ≤ db ≤ Db, 0 ≤ dj ≤ Dj, 0 ≤ dt ≤ Dt` satisfying `lb*db + lj*dj + lt*dt ≥ Ln`! -/
def farkas3VerifyOne (ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ) : Bool :=
  let (num, den) := match fk with
    | 0 => (ab, lb)
    | 1 => (aj, lj)
    | _ => (at_, lt)
  if fk < 3 && 0 < den && 0 < num then
    let cb := num * lb - den * ab
    let cj := num * lj - den * aj
    let ct := num * lt - den * at_
    let exc := cb * Db + cj * Dj + ct * Dt
    decide (den * need + exc < num * Ln)
  else false

theorem farkas3VerifyOne_sound {ab aj at_ lb lj lt Ln need Db Dj Dt fk db dj dt : ℕ}
    (hdb : db ≤ Db) (hdj : dj ≤ Dj) (hdt : dt ≤ Dt)
    (hlin : Ln ≤ lb * db + lj * dj + lt * dt)
    (hchk : farkas3VerifyOne ab aj at_ lb lj lt Ln need Db Dj Dt fk = true) :
    need < ab * db + aj * dj + at_ * dt := by
  unfold farkas3VerifyOne at hchk
  rcases hp : (match fk with | 0 => (ab, lb) | 1 => (aj, lj) | _ => (at_, lt)) with ⟨num, den⟩
  rw [hp] at hchk
  dsimp only at hchk
  have hok : (fk < 3 && 0 < den && 0 < num) = true := by
    by_contra h; rw [ite_eq_right h] at hchk; simp at hchk
  rw [ite_eq_left hok] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok hchk
  have hden_pos : 0 < den := hok.1.2
  have hcb : num * lb ≤ den * ab + (num * lb - den * ab) := by omega
  have hcj : num * lj ≤ den * aj + (num * lj - den * aj) := by omega
  have hct : num * lt ≤ den * at_ + (num * lt - den * at_) := by omega
  have hmul : num * Ln ≤ den * (ab * db + aj * dj + at_ * dt) +
      ((num * lb - den * ab) * Db + (num * lj - den * aj) * Dj + (num * lt - den * at_) * Dt) := by
    calc num * Ln ≤ num * (lb * db + lj * dj + lt * dt) := Nat.mul_le_mul_left _ hlin
      _ = (num * lb) * db + (num * lj) * dj + (num * lt) * dt := by ring
      _ ≤ (den * ab + (num * lb - den * ab)) * db +
          (den * aj + (num * lj - den * aj)) * dj +
          (den * at_ + (num * lt - den * at_)) * dt :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hcb) (Nat.mul_le_mul_right _ hcj))
            (Nat.mul_le_mul_right _ hct)
      _ = den * (ab * db + aj * dj + at_ * dt) +
          ((num * lb - den * ab) * db + (num * lj - den * aj) * dj + (num * lt - den * at_) * dt) := by ring
      _ ≤ den * (ab * db + aj * dj + at_ * dt) +
          ((num * lb - den * ab) * Db + (num * lj - den * aj) * Dj + (num * lt - den * at_) * Dt) :=
          Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left _ hdb) (Nat.mul_le_mul_left _ hdj)) (Nat.mul_le_mul_left _ hdt)) _
  have hstrict : den * need < den * (ab * db + aj * dj + at_ * dt) := by omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Pure-`ℕ` `tag 37` (`lb_id = 0`, `wG0`) 3-strip + Farkas box-kill verifier. -/
def checkTag37_24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ)
    (dim2 B2b B2j B2t s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 fk : ℕ) : Bool :=
  if c0 < dim2 then true
  else
    let (mb, mj, mt) := cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
    let Db := hb_hi - hb_lo; let Dj := hj_hi - hj_lo; let Dt := ht_hi - ht_lo
    let E4 := 4 * (EX_DEN + ex_num)
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    let Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
    let baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
    let need := c0 - dim2
    let okA := (E4 * baseA < s_lo * Cs) &&
      farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2) (s_lo * Cs - E4 * baseA) need Db Dj Dt fk
    if !okA then false
    else if hb_lo < hj_hi then
      let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
      (E4 * baseB < s_lo * Cs) &&
        farkas3VerifyOne mb mj mt 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2) (s_lo * Cs - E4 * baseB) need Db Dj Dt fk
    else true


/-! ## Section 4: Compact Zero-Bignum Base-64 Bitstream Decoder `decodeB64` -/

/-- Map printable ASCII `'0'..'['` (`48..91`) → `0..43`, `']'..'p'` (`93..112`) → `44..63` (skips `\`). -/
def b64Val (b : UInt8) : ℕ :=
  let v := b.toNat
  if 93 ≤ v then v - 49 else v - 48

def fillB64 (b nb : ℕ) : List UInt8 → ℕ × ℕ × List UInt8
  | [] => (b, nb, [])
  | c :: cs =>
    if 55 ≤ nb then (b, nb, c :: cs)
    else fillB64 (b ||| (b64Val c <<< nb)) (nb + 6) cs

def decodeB64Loop : ℕ → ℕ → ℕ → List UInt8 → List ℕ → List ℕ
  | 0, _, _, _, acc => acc.reverse
  | n + 1, buf, nbits, bs, acc =>
    let (b, nb, bs') := fillB64 buf nbits bs
    if (b &&& 1) == 0 then
      let code := (b >>> 1) &&& 7
      let w := match code with
        | 0 => 40 | 1 => 41 | 2 => 42 | 3 => 43
        | 4 => 10 | 5 => 11 | 6 => 12 | _ => 0
      decodeB64Loop n (b >>> 4) (nb - 4) bs' (w :: acc)
    else if (b &&& 3) == 1 then
      let v := (b >>> 2) &&& 15
      decodeB64Loop n (b >>> 6) (nb - 6) bs' ((13 + v) :: acc)
    else if (b &&& 7) == 3 then
      let v := (b >>> 3) &&& 511
      let w :=
        if v < 257 then 33 + (v <<< 6)
        else if v < 400 then 34 + ((v - 257) <<< 6)
        else if v < 424 then
          let t37 := v - 400
          37 + ((t37 / 3) <<< 6) + ((t37 % 3) <<< 11)
        else (v - 423) <<< 6
      decodeB64Loop n (b >>> 12) (nb - 12) bs' (w :: acc)
    else if (b &&& 15) == 7 then
      let tg := (b >>> 4) &&& 3
      let val := (b >>> 6) &&& 32767
      decodeB64Loop n (b >>> 21) (nb - 21) bs' ((tg + (val <<< 6)) :: acc)
    else if (b &&& 31) == 15 then
      let tg := 30 + ((b >>> 5) &&& 1)
      let ts := (b >>> 6) &&& 8191
      let js := (b >>> 19) &&& 16383
      let bs_v := (b >>> 33) &&& 32767
      let w := tg + (ts <<< 6) + (js <<< 19) + (bs_v <<< 33)
      decodeB64Loop n (b >>> 48) (nb - 48) bs' (w :: acc)
    else
      let ts := (b >>> 5) &&& 8191
      let js := (b >>> 18) &&& 16383
      let bs_v := (b >>> 32) &&& 32767
      let m := (b >>> 47) &&& 255
      let w := 32 + (ts <<< 6) + (js <<< 19) + (bs_v <<< 33) + (m <<< 48)
      decodeB64Loop n (b >>> 55) (nb - 55) bs' (w :: acc)

def decodeB64 (n : ℕ) (s : String) : List ℕ :=
  decodeB64Loop n 0 0 s.toByteArray.data.toList []

def decodeB64Chunks (chunks : List (ℕ × String)) : List ℕ :=
  chunks.foldr (fun p acc => decodeB64 p.1 p.2 ++ acc) []

/-! ## Section 5: Pure-`ℕ` `m = 24000, s = 2` Certificate Verifier (`r ≥ 3`, ZERO `tag 36`!) -/

/-- Pure-`ℕ` `W`-cap upper bound `wCapCountN24k wSub r W_lo` (`step = 12`, `r ≥ 3`). -/
def wCapCountN24k (wSub : WSubTable) (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L then 0
  else
    let idx := min (L / WSUB_STEP24000) 11720
    let entry := wSubGet wSub idx
    if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then S4_24000 - entry.2.2.2 else S4_24000

/-- Pure-`ℕ` explicit-witness `H`-tree verifier for `m = 24000` (tags `0..3`, midpoint `40..43`,
kills `10..13, 14..27`, 56-bit `30..32`, and compact radial/grid `33/34` — ZERO `tag 36`!). -/
def checkHStream24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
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
          match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 0 B2b 0 B2j 0 B2t fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi fuel rest1
        else if s_lo == 0 && 1 < s_hi then
          match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
        else none
      else if s_lo < sm && sm < s_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 1 || tag == 41 then
      let bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
      if hb_lo ≤ bm && bm < hb_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 2 || tag == 42 then
      let jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
      if hj_lo ≤ jm && jm < hj_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 3 || tag == 43 then
      let tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
      if ht_lo ≤ tm && tm < ht_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi fuel rest1
      else none
    else if tag == 10 then
      if hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then
        some rest
      else none
    else if tag == 11 then
      if 0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r) then
        some rest
      else none
    else
      let rb := B2b - hb_lo
      let rj := B2j - hj_lo
      let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      if tag == 12 then
        if rc < dim2 then some rest else none
      else if tag == 37 then
        if 0 < s_lo && hb_lo ≤ hb_hi && hj_lo ≤ hj_hi && ht_lo ≤ ht_hi &&
           hb_hi ≤ B2b && hj_hi ≤ B2j && ht_hi ≤ B2t &&
           checkTag37_24k b_lo j_lo t_lo MA_u ex_num wG0 dim2 B2b B2j B2t s_lo
             hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc ((w >>> 11) &&& 3)
        then some rest else none
      else
        let rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
        if tag == 13 then
          let MA1920 := 1920 * MA_u * CAP_UNIT
          if 0 < rem_s && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * MA1920) then some rest else none
        else if 14 ≤ tag && tag < 28 then
          let k := tag - 14
          if 0 < rem_s && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A then some rest else none
        else
          let sq4M := if s_lo == 0 && hj_lo == 0 then
                        ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                      else
                        greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
          let limBez := sq4M * 480 * CAP_UNIT
          let wB2 := baLinWeights G rb rj rt
          let (bs, js, ts) :=
            if tag == 33 then
              let shi := w >>> 6
              ((rb * shi) / 256, (rj * shi) / 256, (rt * shi) / 256)
            else if tag == 34 then
              let idx := w >>> 6
              let ti := idx / 13
              let ji := idx % 13
              let t := (rt * ti) / 10
              let jmin := 3 * t
              let j := jmin + ((rj - jmin) * ji) / 12
              let jtCost := wB2.2.1 * j + wB2.2.2 * t
              let b :=
                if jtCost < limBez then
                  if 0 < wB2.1 then min rb ((limBez - jtCost - 1) / wB2.1) else rb
                else 0
              (b, j, t)
            else
              ((w >>> 33) &&& 32767, (w >>> 19) &&& 16383, (w >>> 6) &&& 8191)
          let m := (w >>> 48) &&& 255
          if rb < bs || rj < js || rt < ts then none
          else if rc < dim2 then some rest
          else
            let need := rc - dim2 + 1
            if ambLbFast24k bs js ts < need then none
            else if tag == 30 || tag == 33 || tag == 34 then
              if evalBALin wB2 bs js ts < limBez then some rest else none
            else if tag == 31 then
              if 0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r) then some rest else none
            else if tag == 32 then
              let Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
              let Wf1 :=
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
              if bs + 5 * js + 9 * ts < Wf1 then some rest else none
            else none

/-- Type A `e₀` finder for `m = 24000` (exact clone of `typeAE0Find` with `B_MAX24000/J_MAX24000/T_MAX24000`). -/
def typeAE0Find24k (b_lo j_lo t_lo MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, e0 =>
    if B_MAX24000 < e0 * b_lo || J_MAX24000 < e0 * j_lo || T_MAX24000 < e0 * t_lo then none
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
        if ok then some e0 else typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel (e0 + 1)

/-- Type A summation loop over `r ≥ 3` against `NEED_EFF_2370`. -/
def typeALoop24k (wSub : WSubTable) (tile : TileCert) (W_lo MA1920 : ℕ) (wG0 : ℕ × ℕ × ℕ) :
    ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN24k wSub r W_lo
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
        else typeALoop24k wSub tile W_lo MA1920 wG0 fuel (r + 1) (tot + c)

def checkTypeAN24k (wSub : WSubTable) (tile : TileCert)
    (W_lo MA_u : ℕ) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let MA1920 := 1920 * MA_u * CAP_UNIT
  let (tot, stopped) := typeALoop24k wSub tile W_lo MA1920 wG0 4800 3 0
  stopped && (tot < NEED_EFF_2370)

/-- Tail-recursive Type B summation loop over `r = r0, r0+1, ...` (`r0 = 3`) until `wc == 0` or `cur == 0`. -/
def typeBLoop24k (wSub : WSubTable) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (W_lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, cur, tot => (tot, cur == 0)
  | fuel + 1, r, cur, tot =>
    let wc := wCapCountN24k wSub r W_lo
    let cur' := bpsMinAt r bps cur
    let c := min cur' wc
    if c == 0 then (tot, true)
    else typeBLoop24k wSub bps W_lo fuel (r + 1) cur' (tot + c)

def checkTypeBN24k (wSub : WSubTable) (b2Tab : Array (ℕ × ℕ × ℕ × ℕ))
    (tile : TileCert) (W_lo MA_u : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) : Bool :=
  let bpsOk := tile.bps.toList.all fun bp =>
    let r := bp.1
    let Nr := bp.2.1
    let b2i := bp.2.2.1
    let subi := bp.2.2.2.1
    let ws := bp.2.2.2.2
    (3 ≤ r) &&
    if 0 ≤ b2i then
      let box := b2Tab[b2i.toNat]!
      let dim2 := box.2.2.2 + Nr - S4_24000
      let W_r_need := (r * W_lo + 1) / 2
      (b2i.toNat < b2Tab.size) &&
      (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
      match checkHStream24k tile.b_lo tile.j_lo tile.t_lo W_lo MA_u tile.ex_num G wG0 tile.alpha_N
        r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
        0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
      | some [] => true
      | _ => false
    else if 0 ≤ subi then
      let box := b2Tab[subi.toNat]!
      (subi.toNat < b2Tab.size) &&
      (S4_24000 - box.2.2.2 ≤ Nr) &&
      !(canFitN tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG0 tile.alpha_N
        box.1 box.2.1 box.2.2.1 (4 * r) r)
    else if Nr == 0 then
      !(canFitN tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG0 tile.alpha_N
        B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
    else
      wCapCountN24k wSub r W_lo ≤ Nr
  if !bpsOk then false
  else
    let (tot, stopped) := typeBLoop24k wSub tile.bps.toList W_lo 1500 3 S4_24000 0
    stopped && (tot < NEED_EFF_2370)

def checkTileCert24k (wSub : WSubTable) (b2Tab : Array (ℕ × ℕ × ℕ × ℕ))
    (gOwnRow : Array ℕ) (tile : TileCert) : Bool :=
  if tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
     tile.t_lo == 0 || tile.t_hi > 22 then
    false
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
      (if tile.isTypeA then checkTypeAN24k wSub tile W_lo MA_u wG0
       else checkTypeBN24k wSub b2Tab tile W_lo MA_u G wG0)

/-- Branch 1 tail loop over `r ≥ 3` against `NEED_EFF_2370`. -/
def checkBranch1Kill24kLoop (wSub : WSubTable) (CW_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, tot => (tot, false)
  | fuel + 1, r, tot =>
    let wc := wCapCountN24k wSub r CW_kill
    if wc == 0 then (tot, true)
    else checkBranch1Kill24kLoop wSub CW_kill fuel (r + 1) (tot + wc)

def checkBranch1Kill24k (wSub : WSubTable) (CW_kill : ℕ) : Bool :=
  let (tot, stopped) := checkBranch1Kill24kLoop wSub CW_kill 1500 3 0
  stopped && (tot < NEED_EFF_2370)

end Koala6978.Jet4.Subcase2bCertBase24k
