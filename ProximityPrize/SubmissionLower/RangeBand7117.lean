import ProximityPrize.SubmissionLower.MultiBand7117
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace Iris71.Certificate.Ribbon.Store
open Finset
namespace MultiBand
variable {M j lo hi u : ℕ} {L : Layers (val M)}

def slice (M j lo hi : ℕ) : MultiBand :=
  ⟨[⟨0,N,M⟩,⟨0,j,lo⟩,⟨j,N,M-hi⟩]⟩

theorem coversSlice :
    (slice M j lo hi).Covers L ↔
      (Band.mk 0 j lo).Covers L ∧ (Band.mk j N (M-hi)).Covers L := by
  constructor
  · intro h
    exact ⟨h _ (by simp [slice]), h _ (by simp [slice])⟩
  rintro ⟨a,b⟩ D hD
  simp only [slice,List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl
  · exact full L
  · exact a
  · exact b

theorem startSlice (L : Layers (val M)) (hj : j ≤ N) :
    (slice M j 0 M).Covers L := by
  have nn : ∀ i, 0 ≤ L.density N i := by
    intro i
    refine le_min (mul_nonneg (Nat.cast_nonneg _) (val_nn M)) ?_
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le
  rw [coversSlice,Nat.sub_self]
  simp only [Band.Covers,segment,show val 0 = 0 by norm_num [val,rat,S],mul_zero,range_zero,sum_empty,sub_zero,sub_nonneg]
  exact ⟨sum_nonneg fun i _ => nn i,
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => nn i)⟩

theorem splitSlice (covered : (slice M j lo hi).Covers L) (hu : u ≤ M) :
    (slice M j lo u).Covers L ∨ (slice M j u hi).Covers L := by
  obtain ⟨a,b⟩ := coversSlice.mp covered
  rcases Band.split (j:=j) L hu with c | d
  · exact .inr (coversSlice.mpr ⟨c,b⟩)
  exact .inl (coversSlice.mpr ⟨a,d⟩)
end MultiBand
end Iris71.Certificate.Ribbon.Store
