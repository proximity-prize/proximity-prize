import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far36_joint_e (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1) (hm : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c)) (small : H=256)
    (range : Window6436.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : -4*H ≤ V) :
    0 ≤ 96*K+93*r-53*w-53*G-172*e+11*c+6*L+7*X+2*V+8*z-223*v+229*i+113*e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at range
  have m16 : H%16=0 := by clear * - range; omega
  clear range
  rcases hm with h|h|h|h <;> rcases hcase with g|g <;> grind -ring

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
