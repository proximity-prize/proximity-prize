import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far42_z (q : Point6435 K r w e v i a H G c L X)
    (range : H=16 ∨ H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : V=0) :
    0 ≤ 246*K+237*r-94*w-180*G-109*e+44*c+23*L+19*X+2*z-577*v+526*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have maxH : H≤512 := by omega
  clear range
  rcases hcase with h|h <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
