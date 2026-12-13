import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.far37_tiny34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1) (hm : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (lo : Window6436.low.bound H) (range : H ≤ 128) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : -2*H ≤ V) :
    0 ≤ 204*K+147*r-95*w-102*G-59*e+12*c+11*L+18*X+2*V+15*z-415*v+577*i-111*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  rcases hm with h|h|h|h <;> rcases hcase with g|g <;> grind -ring

theorem Point6435.far37_large34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1) (hm : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : -2*H ≤ V) :
    0 ≤ 184*K+131*r-84*w-92*G-253*e+10*c+10*L+16*X+2*V+14*z-372*v+344*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  rcases hm with h|h|h|h <;> rcases hcase with g|g <;> grind -ring

theorem Point6435.far37_joint34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1) (hm : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
    (hV : -2*H ≤ V) :
    0 ≤ 356*K+252*r-164*w-177*G-509*e+20*c+19*L+31*X+4*V+27*z-717*v+696*i+397*e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  rcases hm with h|h|h|h <;> rcases hcase with g|g <;> grind -ring


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
