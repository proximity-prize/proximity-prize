import ProximityPrize.SubmissionLower.Order2OctLocal87

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2
noncomputable section
open K1_14_1 (seedWeight)
open K1_14_1_7 (Seed SeedWindow)
open K1_13_4_2_3_1 (probe)
open scoped Polynomial BigOperators
/- Ported from gunjoh001 e02d44a6 and 8991a39f (Apache-2.0).
   The sum over jet order serves both the promotion cost and the remaining moment. -/
private theorem sumByOrder91 {B J q : ℕ} (bound : q ≤ B) (v : ℕ → ℕ) :
    (∑ e : gradeExpFinset2 B J q, v (jetOrder2 e.val)) =
    ∑ w ∈ Finset.range (min J (2*q)+1), slotCount2 q w * v w := by
  classical
  rw [Finset.sum_coe_sort (gradeExpFinset2 B J q) (fun e => v (jetOrder2 e))]
  unfold gradeExpFinset2
  have hpart : (jetExpFinset B J).filter (fun e => grade2 e = q) =
      (Finset.range (min J (2 * q) + 1)).biUnion
        (fun r => (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r)) := by
    ext e
    simp only [Finset.mem_filter, mem_jetExpFinset, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hr⟩, hqe⟩
      refine ⟨jetOrder2 e, ?_, ⟨le_of_eq hqe, le_rfl⟩, hqe, rfl⟩
      have h2q : jetOrder2 e ≤ 2 * q := by
        unfold grade2 at hqe; unfold jetOrder2; omega
      omega
    · rintro ⟨r, hr, _, hqe, hre⟩
      exact ⟨⟨hqe ▸ bound, hre ▸ (by omega)⟩, hqe⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    rw [← card_jetExp_grade_order q r, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro e he
    rw [(Finset.mem_filter.mp he).2.2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)

abbrev ExtraRows91 (B J : ℕ) :=
  Σ q : Fin (B+1), Σ e : gradeExpFinset2 B J q.val,
    Fin (jetOrder2 e.val + 7 - (B+J-q.val))

abbrev LocalRows91 (B J : ℕ) := LocalPoleIndex2 B J ⊕ ExtraRows91 B J

def extra91 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B+1), ∑ w ∈ Finset.range (min J (2*q)+1),
    slotCount2 q w * (w+7-(B+J-q))

theorem card_localRows91 (B J : ℕ) :
    Fintype.card (LocalRows91 B J) = poleRows2 B J + extra91 B J := by
  rw [Fintype.card_sum, card_localPoleIndex2]
  congr 1
  simp only [ExtraRows91,Fintype.card_sigma,Fintype.card_fin]
  let g (q : ℕ) := ∑ e : gradeExpFinset2 B J q, (jetOrder2 e.val + 7 - (B+J-q))
  change ∑ q : Fin (B+1), g q.val = _
  rw [Fin.sum_univ_eq_sum_range g]
  unfold extra91
  apply Finset.sum_congr rfl
  intro q hq
  exact sumByOrder91 (B:=B) (J:=J) (q:=q)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) (fun w => w+7-(B+J-q))

/-- Include the jets on seven further diagonals in the unshifted part.
The extra unshifted coefficients have no seed cost beyond the input support. -/
def probeDegree89 {B J : ℕ} (r : LocalPoleIndex2 B J) : ℕ :=
  if r.2.1.val < jetOrder2 r.2.2.val + 7 then 0 else B - r.1.val

def moment89 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B+1), ∑ w ∈ Finset.range (min J (2*q)+1),
    slotCount2 q w * ((B+J-q-(w+7)) * (B-q))

theorem sum_probeDegree89 (B J : ℕ) :
    ∑ r : LocalPoleIndex2 B J, probeDegree89 r = moment89 B J := by
  classical
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,probeDegree89]
  let g (q : ℕ) :=
    ∑ i : Fin (B+J-q), ∑ e : gradeExpFinset2 B J q,
      if i.val < jetOrder2 e.val + 7 then 0 else B - q
  change ∑ q : Fin (B+1), g q.val = _
  rw [Fin.sum_univ_eq_sum_range g]
  unfold moment89
  apply Finset.sum_congr rfl
  intro q hq
  have hqb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  unfold g
  rw [Finset.sum_comm]
  let v (e : Fin 3 →₀ ℕ) := (B+J-q-(jetOrder2 e+7)) * (B-q)
  trans ∑ e : gradeExpFinset2 B J q, v e.val
  · apply Finset.sum_congr rfl
    intro e _
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < jetOrder2 e.val + 7 then 0 else B - q)]
    have swap (i : ℕ) : (if i < jetOrder2 e.val + 7 then 0 else B - q) =
        if jetOrder2 e.val + 7 ≤ i then B - q else 0 := by split_ifs <;> omega
    simp_rw [swap]
    rw [← Finset.sum_filter]
    have eq : (Finset.range (B+J-q)).filter (fun i => jetOrder2 e.val + 7 ≤ i) =
        Finset.Ico (jetOrder2 e.val + 7) (B+J-q) := by
      ext k
      simp [and_comm]
    rw [eq,Finset.sum_const,Nat.card_Ico,smul_eq_mul]
  exact sumByOrder91 (B:=B) (J:=J) hqb (fun w => (B+J-q-(w+7))*(B-q))

def probeDegree91 {B J : ℕ} : LocalRows91 B J → ℕ :=
  Sum.elim probeDegree89 (fun _ => 0)

theorem sum_probeDegree91 (B J : ℕ) :
    ∑ r : LocalRows91 B J, probeDegree91 r = moment89 B J := by
  rw [Fintype.sum_sum_type]
  change (∑ r : LocalPoleIndex2 B J, probeDegree89 r) +
    (∑ _ : ExtraRows91 B J, (0:ℕ)) = _
  rw [sum_probeDegree89,Finset.sum_const_zero,Nat.add_zero]

end
end Koala6971.Order2
