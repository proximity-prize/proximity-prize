import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6438

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far38_low_d (q : Point6435 K r w e v i a H G c L X)
    (range : Window6438.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (evenH : 16 ∣ H) (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (parity : 4*(K-r+w)≤H ∨ (4*(K-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(K-r+w))
    (hV : -2*H ≤ V) :
    0 ≤ Window6438.low.score38 .d K r w G e c L X V z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6438.bound, Window6438.score38] at range ⊢
  have maxH : H≤128 := by omega
  clear range
  have va : v≤a := by
    by_cases v1 : v=1
    · have := (hv1 v1).1
      omega
    omega
  have residual : e≤2*K-w+4*i-4*v-b+r-w := by
    clear * - hw he so hp hi b0 bi
    by_cases iv : i=0 <;> omega
  have rG : G≤r := by omega
  have re : H+e≤r := by
    obtain ⟨l,hl⟩ := evenH
    omega
  rcases hcase with h|h
  · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hV,hz,b0,bi,maxH]
  · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hV,hz,b0,bi,maxH,pa]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
