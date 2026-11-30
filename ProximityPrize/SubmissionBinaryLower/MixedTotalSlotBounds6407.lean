import ProximityPrize.SubmissionBinaryLower.TotalDegreeCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

theorem mixed_convert_ranges (s J : ℕ) (f : ℕ→ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

/-- A rectangular total-degree block, with the full unrounded spatial
width at each grading index. The correction is 1 for a lower bound
on twice the actual width and 2 for an upper bound. -/
def linearDimension (w W s q T J correction : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
    if k+r≤s ∧ k+r+2*i≤J then
      (W-(k*(w-1)+r*w+2*i*w)+correction)*(T+1-q*(k+r+2*i))
    else 0

theorem linearDimension_bounds (w W s q T J : ℕ) (hw : 0<w) (room : w*J≤W) :
    linearDimension w W s q T J 1 ≤ 2*Fintype.card (TotalSlots w W s q T J) ∧
    2*Fintype.card (TotalSlots w W s q T J) ≤ linearDimension w W s q T J 2 := by
  classical
  have eq : Fintype.card (TotalSlots w W s q T J) =
      ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
        spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)) := by
    rw [Fintype.card_congr (bookEquiv w W s q T J hw)]
    simp only [Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    exact mixed_convert_ranges s J (fun k r i => spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))
  rw [eq]
  simp only [linearDimension,Finset.mul_sum]
  have bounds (k r i : ℕ) :
      (if k+r≤s ∧ k+r+2*i≤J then
        (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0) ≤
          2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ∧
      2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ≤
      (if k+r≤s ∧ k+r+2*i≤J then
        (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0) := by
    by_cases valid : k+r≤s ∧ k+r+2*i≤J
    · have ht := Nat.mul_le_mul_right w valid.2
      have hk := Nat.mul_le_mul_left k (Nat.sub_le w 1)
      have hc : k*(w-1)+r*w+2*i*w≤(k+r+2*i)*w := by
        rw [add_mul,add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
      have weight : k*(w-1)+r*w+2*i*w≤W :=
        hc.trans (ht.trans (by simpa only [Nat.mul_comm] using room))
      have on : k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w≤W :=
        ⟨valid.1,valid.2,weight⟩
      simp only [ite_eq_left valid,spatialWidth,ite_eq_left on,←mul_assoc]
      constructor <;> apply Nat.mul_le_mul_right <;> omega
    · have neg : ¬(k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w≤W) :=
        fun hh => valid ⟨hh.1,hh.2.1⟩
      simp [valid,spatialWidth,neg]
  constructor <;>
    apply Finset.sum_le_sum <;> intro k _ <;>
    apply Finset.sum_le_sum <;> intro r _ <;>
    apply Finset.sum_le_sum <;> intro i _
  · exact (bounds k r i).1
  · exact (bounds k r i).2

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
