import ProximityPrize.SubmissionBinaryLower.RectangularOrdinateCount6407
import ProximityPrize.SubmissionBinaryLower.Moments
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinateGraded

open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem
open B6407RectangularOrdinate B6407RectangularOrdinateCount
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

theorem graded_card (w W s q T d : ℕ) (pos : 0<w) :
    Fintype.card (CappedSlots w W s q T d)=
      ∑ e ∈ rectangle w W s d,(T+1-q*grade e) := by
  classical
  let R := rectangle w W s d
  have mem (e : ℕ×ℕ×ℕ×ℕ) : e∈R ↔ e∈kerDIdxFinset w W s ∧ ordinate e≤d := by
    rcases e with ⟨k,r,b,a⟩
    exact mem_rectangle_iff w W s d k r b a pos
  let E : CappedSlots w W s q T d ≃ (Σ e : (R : Type),Fin (T+1-q*grade e.val)) :=
    { toFun := fun i => ⟨⟨i.1.1.val,(mem _).mpr ⟨i.1.1.property,i.property⟩⟩,i.1.2⟩
      invFun := fun i => ⟨⟨⟨i.1.val,((mem _).mp i.1.property).1⟩,i.2⟩,((mem _).mp i.1.property).2⟩
      left_inv := by
        rintro ⟨⟨i,z⟩,h⟩
        apply Subtype.ext
        rfl
      right_inv := by rintro ⟨i,z⟩; rfl }
  rw [Fintype.card_congr E,Fintype.card_sigma]
  simpa only [Fintype.card_fin] using (Finset.sum_coe_sort R (fun e => T+1-q*grade e))

theorem source_lower (w W s q T d : ℕ) (pos : 0<w) :
    rectCount w W s d*(T+1-q*(d+s))≤Fintype.card (CappedSlots w W s q T d) := by
  rw [graded_card _ _ _ _ _ _ pos,←rect_card]
  calc
    _ = ∑ _e∈rectangle w W s d,(T+1-q*(d+s)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      rintro ⟨k,r,b,a⟩ he
      obtain ⟨hm,hd⟩ := (mem_rectangle_iff w W s d k r b a pos).mp he
      have hk := ((mem_kerDIdxFinset_iff w W s pos k r b a).mp hm).2.1
      have g : grade (k,r,b,a)≤d+s := by unfold grade; dsimp; omega
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left q g) _

theorem source_upper (w W s q T d : ℕ) (pos : 0<w) :
    Fintype.card (CappedSlots w W s q T d)≤rectCount w W s d*(T+1) := by
  rw [graded_card _ _ _ _ _ _ pos,←rect_card]
  calc
    _ ≤ ∑ _e∈rectangle w W s d,(T+1) := Finset.sum_le_sum (fun e _ => Nat.sub_le _ _)
    _ = _ := by simp [nsmul_eq_mul]

theorem seeds_bounds (m s q T : ℕ) :
    rankKerD m s*(T+1-q*(s+2*m))≤Fintype.card (Seeds m s q T) ∧
      Fintype.card (Seeds m s q T)≤rankKerD m s*(T+1) := by
  classical
  simp only [Seeds,Fintype.card_sigma,Fintype.card_fin]
  constructor
  · calc
      _ = ∑ _e : LocalBasisIdx m s,(T+1-q*(s+2*m)) := by
        simp [nsmul_eq_mul,card_localBasisIdx,card_localBasisFinset,Nat.cast_id]
      _ ≤ _ := Finset.sum_le_sum (fun e _ =>
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q (B6402Moments.local_grade_le m s e)) _)
  · calc
      _ ≤ ∑ _e : LocalBasisIdx m s,(T+1) := Finset.sum_le_sum (fun e _ => Nat.sub_le _ _)
      _ = _ := by simp [nsmul_eq_mul,card_localBasisIdx,card_localBasisFinset,Nat.cast_id]

end ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinateGraded
