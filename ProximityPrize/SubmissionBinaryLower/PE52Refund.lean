import ProximityPrize.SubmissionBinaryLower.Sphere51Pay

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open B6407NativePlace
set_option autoImplicit false
set_option Elab.async false

theorem shiftPoint52 (K r w i d Q B C ρ : ℤ)
    (dn:0≤d-d%2) (old:C+4*Q≤B) (qn:0≤ρ)
    (qh:8*K-4*w-34-31*i≤ρ)
    (bo:5*(8*K-4*w-34-31*i)-40*(r-2*d)+boost51 (8*K-4*w-34-31*i) (2*d) ≤ 3*ρ) :
    ∃ σ:ℤ,0≤σ ∧
      (8*K-4*(w-d+d%2)-34-31*i≤σ ∧
        (C+20*Q≤B → 0<8*K-4*(w-d+d%2)-34-31*i →
          5*(8*K-4*(w-d+d%2)-34-31*i)-40*(r-3*d+d%2)+66 ≤ 3*σ)) ∧
      Q*σ+C*(d-d%2)≤Q*ρ+B*(d-d%2) := by
  by_cases strong:C+20*Q≤B
  · refine ⟨ρ+20*(d-d%2),by omega,⟨by omega,?_⟩,?_⟩
    · intro _ rise
      unfold boost51 at bo
      rw [if_pos (by omega)] at bo
      omega
    · linarith only [mul_le_mul_of_nonneg_right strong dn]
  · refine ⟨ρ+4*(d-d%2),by omega,⟨by omega,fun h => (strong h).elim⟩,?_⟩
    linarith only [mul_le_mul_of_nonneg_right old dn]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
