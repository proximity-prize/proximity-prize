import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far49_z (q : Point6435 K r w e v i a H G c L X)
    (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : V=0) :
    0 ≤ 10800*K+13902*r-2624*w-11649*G-7624*e+4815*c+1689*L+505*X-29516*v+64715*i-32356*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases hcase with h|h <;>
    linarith only [h,ha,so,hK,hG,hw,hH,hL,hX,hc,he.2,hi,hv.1,hv.2,bi,b0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
