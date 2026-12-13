import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

theorem far_parity6438 {H b K r w L : ℤ} (pos : 16 ≤ H)
    (hb : H*b = 4*(K-r+w)) (hL : b%2=0 → 0≤L) :
    4*(K-r+w)≤H ∨ (4*(K-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(K-r+w) := by
  rcases lt_trichotomy b 2 with l|m|g
  · left
    rw [← hb]
    nlinarith only [pos,show b≤1 by omega]
  · right
    left
    exact ⟨by rw [← hb,m,mul_comm],hL (by omega)⟩
  · right
    right
    rw [← hb]
    nlinarith only [pos,show 3≤b by omega]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
