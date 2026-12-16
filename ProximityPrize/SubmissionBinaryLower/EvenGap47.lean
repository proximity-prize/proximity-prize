import ProximityPrize.SubmissionBinaryLower.EvenCore47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem gap47 (hp : 0< P) (h : P ∣ 2*(kd-r+w)) : kd-r+w≤ P ∨ 3*P≤2*(kd-r+w) := by
  obtain ⟨m,hm⟩ := h
  rcases (show m≤2 ∨ 3≤ m by omega) with u|u
  · left; linarith only [hm,mul_le_mul_of_nonneg_left u hp.le]
  right; linarith only [hm,mul_le_mul_of_nonneg_left u hp.le]

end AstraLog6430
