import ProximityPrize.SubmissionLower.Numbers99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open K1 K1_13 K1_13_4
open Koala6993.HeightFactors
open MvPolynomial
open Low6993FatQuotient (top_axes)

theorem sizes99 {i : ℕ} (hi : i ≤ 5) {R : GenericRow}
    (h : Sized99 (main99 i) false R) :
    jetTotal R ≤ fixedB99 i ∧ jetIndex R ≤ fixedJ99 i := by
  have p := Koala6993.BankTaxChecks2411.tax99_sizes_2411 ⟨i, by omega⟩
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.j.trans_lt p.2))⟩

theorem plain99 {R : GenericRow} (h : Sized99 (main99 0) true R) :
    jetTotal R ≤ 10 ∧ jetIndex R ≤ 2 ∧ seedDegree R ≤ 26 := by
  have p := Koala6993.BankTaxChecks2411.tax99_plain_2411
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.j.trans_lt p.2.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.u.trans_lt p.2.2))⟩

theorem maxB99 {i : ℕ} (hi : i ≤ 5) {R : GenericRow} (h : Sized99 (main99 i) true R) :
    jetTotal R ≤ 17 ∧ seedDegree R ≤ 45 := by
  have p := Koala6993.BankTaxChecks2411.tax99_maxB_2411 ⟨i, by omega⟩
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.u.trans_lt p.2))⟩

theorem maxSeed99 {i : ℕ} (hi : i ≤ 5) {R : GenericRow} (h : Sized99 (main99 i) true R)
    (hb : 1 ≤ jetTotal R) (hj : 2 ≤ jetIndex R) : seedDegree R ≤ maxU99 i (jetTotal R) := by
  have lim : jetTotal R ≤ 17 := (maxB99 hi h).1
  by_contra! hbad
  have hn := h.mix rfl (jetTotal R - 1) 2 (maxU99 i (jetTotal R) + 1)
    (by omega) le_rfl (by omega) hj hbad
  rw [fast_eq99] at hn
  change req99 i < _ at hn
  have hle : fast99 (jetTotal R - 1) 2 (maxU99 i (jetTotal R) + 1) ≤ req99 i := by
    unfold fast99 maxU99 req99
    let k : Fin 17 := ⟨jetTotal R - 1, by omega⟩
    have hk : k.val + 1 = jetTotal R := by dsimp [k]; omega
    interval_cases i
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_0 k
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_1 k
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_2 k
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_3 k
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_4 k
    · simpa only [hk] using Koala6993.BankTaxChecks2411.stop99_2411_5 k
  exact (not_lt_of_ge hle) hn

theorem primary99 {R : GenericRow} (h : Sized99 (main99 0) true R)
    (hR : R ≠ 0) (ht : 0 < R.degreeOf (some 2)) (ha : 0 < seedDegree R) :
    jetIndex R = 2 ∧ Ticket99 (jetTotal R) (seedDegree R) := by
  obtain ⟨hb, hj⟩ := top_axes hR ht
  obtain ⟨lb, lj, _⟩ := plain99 h
  refine ⟨by omega, ?_⟩
  have lim := maxSeed99 (by decide) h hb hj
  have hb5 : jetTotal R ≤ 5 := by
    by_contra! hgt
    have hzero : maxU99 0 (jetTotal R) = 0 := by
      have : jetTotal R = 6 ∨ jetTotal R = 7 ∨ jetTotal R = 8 ∨ jetTotal R = 9 ∨ jetTotal R = 10 := by omega
      rcases this with he | he | he | he | he <;> simp [he, maxU99, Koala6993.BankTaxChecks2411.maxU99]
    omega
  exact Koala6993.BankTaxChecks2411.all_primary_tickets_2411 (jetTotal R) (seedDegree R) hb hb5 ha lim

theorem tax99 {i a u r n c t B J U : ℕ} (ha : 0 < a) (hu : 0 < u)
    (ht : conditions99 a u i r n c t)
    (hbt : ∀ B : ℕ, 1 ≤ B → B ≤ 17 → fixedB99 i + 2 * (B - a) * (maxU99 i B - u) ≤ 342)
    {R : GenericRow} (h : Sized99 (main99 i) true R)
    (hb : jetTotal R = a + B) (hj : jetIndex R = 2 + J) (hs : seedDegree R = u + U)
    (head : 0 < J → 0 < B ∧ 0 < U) :
    B ≤ 17 ∧ J ≤ 1 ∧ fixedB99 i + 2 * B * U ≤ smallMax97 i ∧
      fixedJ99 i + (2 * J + 1) * U ≤ smallIdx97 i := by
  obtain ⟨il, ih, _, _, _, _, _, _, _, pair, one⟩ := ht
  obtain ⟨lim, um⟩ := maxB99 ih h
  have jp : J ≤ 1 := by
    by_contra! h2
    have := head (by omega)
    have hh := h.mix rfl (a - 1) 4 (u + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [fast_eq99] at hh
    exact (not_lt_of_ge pair) hh
  have hc := maxSeed99 ih h (by omega) (by omega)
  have he : smallMax97 i = 342 ∧ smallIdx97 i = 88 ∧ fixedJ99 i ≤ 32 := by
    interval_cases i <;> decide
  rw [he.1, he.2.1]
  refine ⟨by omega, jp, ?_, ?_⟩
  · have hd := hbt (jetTotal R) (by omega) lim
    rw [hb, Nat.add_sub_cancel_left] at hd
    rw [hb] at hc
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * B) (by omega :
      U ≤ maxU99 i (a + B) - u)) _).trans hd
  · interval_cases J
    · have hJ := he.2.2
      omega
    · by_contra! hbig
      obtain ⟨lp, lu⟩ := head (by decide)
      have hh := h.mix rfl (a - 1) 3 (u + 1 + (88 - fixedJ99 i) / 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [fast_eq99] at hh
      exact (not_lt_of_ge one) hh

end Koala6980.Height2415
end
