import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace AstraLog6430

structure EvenReal48 (P i b v kd r e w a G c : ℤ) : Prop
    extends EvenSite47 P i b v kd r e w a G c where
  gnon : 0≤ G
  zsrc : G=0 → i=1 → e=0
  zneg : G=0 → w<0 → -w≤ kd
  zhv : G=0 → v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ kd)
  zgap : G=0 → e=1 → w< r
  gsrc : 0< G → i+v≤ e

variable {P i b v kd r e w a G c : ℤ}

theorem split48 (hp : 0< P) (h : P ∣ 2*(kd-r+w)) :
    kd-r+w=0 ∨ P≤2*(kd-r+w) ∨ 2*(kd-r+w)≤-P := by
  obtain ⟨m,hm⟩:=h
  rcases (show m=0 ∨ 1≤ m ∨ m≤ -1 by omega) with hz|hh|hl
  · left; rw [hz,mul_zero] at hm; omega
  · right; left; linarith only [hm,mul_le_mul_of_nonneg_left hh hp.le]
  right; right; linarith only [hm,mul_le_mul_of_nonneg_left hl hp.le]

theorem splitU48 (hp : 0< P) (h : P ∣ 2*(kd-r+w)) :
    2*(kd-r+w)≤ P ∨ kd-r+w=P ∨ 3*P≤2*(kd-r+w) := by
  obtain ⟨m,hm⟩:=h
  rcases (show m≤1 ∨ m=2 ∨ 3≤ m by omega) with hl|hz|hh
  · left; linarith only [hm,mul_le_mul_of_nonneg_left hl hp.le]
  · right; left; rw [hz] at hm; omega
  right; right; linarith only [hm,mul_le_mul_of_nonneg_left hh hp.le]

end AstraLog6430
