import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.zero37_tiny34_d (q : Point6435 K r w e v i a H 0 c L X)
    (hwe : i=0 → e=1 → w<r)
    (lo : Window6436.low.bound H) (range : H ≤ 128) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.high = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -2*H ≤ V) :
    0 ≤ 204*K+147*r-95*w-102*0-59*e+12*c+11*L+18*X+2*V+15*z-415*v+577*i-111*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  clear hsp
  rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits := 12) -ring

theorem Point6435.zero37_large34_d (q : Point6435 K r w e v i a H 0 c L X)
    (hwe : i=0 → e=1 → w<r)
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.high = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -2*H ≤ V) :
    0 ≤ 184*K+131*r-84*w-92*0-253*e+10*c+10*L+16*X+2*V+14*z-372*v+344*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  clear hsp
  rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits := 12) -ring

theorem Point6435.zero37_joint34_d (q : Point6435 K r w e v i a H 0 c L X)
    (hwe : i=0 → e=1 → w<r)
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.high = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -2*H ≤ V) :
    0 ≤ 356*K+252*r-164*w-177*0-512*e+20*c+19*L+31*X+4*V+27*z-717*v+696*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo
  clear hsp
  rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits := 12) -ring


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
