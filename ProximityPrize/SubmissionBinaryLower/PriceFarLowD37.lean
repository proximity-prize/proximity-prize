import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far37_low_d (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : -2*H ≤ V) :
    0 ≤ Window6436.low.score37 .d K r w G e c L X V z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score37] at range ⊢
  have maxH : H≤256 := by omega
  clear range
  rcases hcase with h|h
  · linarith only [h,hG,hH,hK,so,hi,hv.1,hv.2,he.2,hc,hL,hX,hV,hz,b0,bi]
  have hrG : G ≤ r := by omega
  by_cases rr : H+2 ≤ r
  · linarith only [h,hw,ha,hrG,rr,hG,hH,so,hi,hv.1,hv.2,he.2,hc,hL,hX,hV,hz,b0,bi]
  by_cases i0 : i=0
  · by_cases s : 4*v-3*i+b+1≤2*K-w
    · linarith only [h,ha,hrG,hG,hH,s,hi,hv.1,hv.2,he.2,hc,hL,hX,hV,hz,b0,bi]
    have w0 : w%2=0 := by omega
    by_cases e0 : e=0
    · linarith only [h,ha,hrG,hG,hH,so,hi,hv.1,hv.2,e0,hc,hL,hX,hV,hz,b0,bi]
    have r0 : w+1≤r := by omega
    linarith only [h,ha,r0,hrG,hG,hH,so,hi,hv.1,hv.2,he.2,hc,hL,hX,hV,hz,b0,bi]
  · have ii : 1 ≤ i := by omega
    linarith only [h,ha,hrG,hG,hH,so,ii,hv.1,hv.2,he.2,hc,hL,hX,hV,hz,b0,bi]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
