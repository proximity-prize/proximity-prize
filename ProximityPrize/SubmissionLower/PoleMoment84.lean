import ProximityPrize.SubmissionLower.Order2PeelBridge

/-! Read unshifted Taylor coefficients below the jet order. The degree
surcharge is paid only on the remaining Taylor indices. The order
partition follows card_jetExp_grade of Order2BankCore. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Koala6980.Numbers
open Koala6971.Order2
open Finset

private theorem remaining (n d c : ℕ) :
    (∑ i : Fin n, if i.val < d then 0 else c) = (n-d)*c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < d then 0 else c)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < d
    · rw [if_pos h, Nat.sub_eq_zero_of_le (by omega : n+1 ≤ d),
        Nat.sub_eq_zero_of_le h.le, add_zero]
    · rw [if_neg h, show n+1-d = n-d+1 by omega, Nat.add_mul, one_mul]

private theorem byJetOrder (B J q : ℕ) (hq : q ≤ B) :
    (∑ e ∈ gradeExpFinset2 B J q, (B+J-q-jetOrder2 e)*(B-q)) =
      ∑ r ∈ range (min J (2*q)+1), slotCount2 q r * ((B+J-q-r)*(B-q)) := by
  have hpart : gradeExpFinset2 B J q =
      (range (min J (2*q)+1)).biUnion
        (fun r => (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r)) := by
    ext e
    simp only [gradeExpFinset2, mem_filter, mem_jetExpFinset, mem_biUnion, mem_range]
    constructor
    · rintro ⟨⟨_, hr⟩, hqe⟩
      refine ⟨jetOrder2 e, ?_, ⟨le_of_eq hqe, le_rfl⟩, hqe, rfl⟩
      have h2q : jetOrder2 e ≤ 2*q := by unfold grade2 at hqe; unfold jetOrder2; omega
      omega
    · rintro ⟨r, hr, _, hqe, hre⟩
      exact ⟨⟨hqe ▸ hq, hre ▸ (by omega)⟩, hqe⟩
  rw [hpart, sum_biUnion]
  · apply sum_congr rfl
    intro r _
    have common (e : Fin 3 →₀ ℕ)
        (he : e ∈ (jetExpFinset q r).filter (fun x => grade2 x = q ∧ jetOrder2 x = r)) :
        (B+J-q-jetOrder2 e)*(B-q) = (B+J-q-r)*(B-q) := by
      rw [(mem_filter.mp he).2.2]
    rw [sum_congr rfl common, sum_const, card_jetExp_grade_order, smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro e h1 h2
    exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)

private def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate f n + f n

private theorem accumulate_eq (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate, ih, sum_range_succ]

def trimmedValue2 (B J : ℕ) :=
  accumulate (fun q => accumulate
    (fun r => slotCount2 q r * ((B+J-q-r)*(B-q))) (min J (2*q)+1)) (B+1)

theorem trimmedMoment2_eq (B J : ℕ) : trimmedMoment2 B J = trimmedValue2 B J := by
  unfold trimmedMoment2 trimmedValue2
  rw [Fintype.sum_sigma, accumulate_eq]
  let f (q : ℕ) := accumulate
    (fun r => slotCount2 q r * ((B+J-q-r)*(B-q))) (min J (2*q)+1)
  rw [← Fin.sum_univ_eq_sum_range f]
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type, sum_comm]
  change (∑ e : ↥(gradeExpFinset2 B J q.val), ∑ i : Fin (B+J-q.val),
    if i.val < jetOrder2 e.val then 0 else B-q.val) = f q.val
  simp only [remaining]
  unfold f
  rw [accumulate_eq, ← byJetOrder B J q.val (Nat.le_of_lt_succ q.isLt)]
  exact Finset.sum_attach (gradeExpFinset2 B J q.val)
    (fun e => (B+J-q.val-jetOrder2 e)*(B-q.val))

theorem trimmedMoment2_67_19 : trimmedMoment2 67 19 = 8596896 := by
  rw [trimmedMoment2_eq]
  decide +kernel

theorem trimmedMoment2_60_17 : trimmedMoment2 60 17 = 5071956 := by
  rw [trimmedMoment2_eq]
  decide +kernel

theorem trimmedMoment2_72_21 : trimmedMoment2 72 21 = 12675135 := by
  rw [trimmedMoment2_eq]
  decide +kernel

theorem trimmedMoment2_56_15 : trimmedMoment2 56 15 = 3356598 := by
  rw [trimmedMoment2_eq]
  decide +kernel

#print axioms trimmedMoment2_eq
#print axioms Koala6974.Order2Peel.evaluated2_sum_ge_peel_trimmed

end Koala6980.Numbers
