import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.near37_tiny34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1)
    (lo : Window6436.low.bound H) (range : H ≤ 128) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 2*H ≤ V))))
    (d1 : G=H → 2*H ≤ V)
    (hV : -2*H ≤ V) :
    0 ≤ 204*K+147*r-95*w-102*G-59*e+12*c+11*L+18*X+2*V+15*z-415*v+577*i-111*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo

  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e ≤ r := by omega
  have hir : i ≤ r := by omega
  have hrv : 2*v ≤ r := by omega
  have hrv3 : 3*v ≤ r := by
    by_cases u : v=1
    · have := hvE u
      omega
    omega
  rcases hG with h|h|h
  · have hn := d1 h
    rcases hV1 h with u|u|u|u <;> rcases hM with g|g <;> grind -ring
  · rcases hM with g|g <;> grind -ring
  · rcases hM with g|g <;> grind -ring

theorem Point6435.near37_large34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1)
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 2*H ≤ V))))
    (d1 : G=H → 2*H ≤ V)
    (hV : -2*H ≤ V) :
    0 ≤ 184*K+131*r-84*w-92*G-253*e+10*c+10*L+16*X+2*V+14*z-372*v+344*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo

  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e ≤ r := by omega
  have hir : i ≤ r := by omega
  have hrv : 2*v ≤ r := by omega
  have hrv3 : 3*v ≤ r := by
    by_cases u : v=1
    · have := hvE u
      omega
    omega
  rcases hG with h|h|h
  · have hn := d1 h
    rcases hV1 h with u|u|u|u
    · rcases hM with g|g <;> grind -ring
    · rcases hM with g|g <;> grind -ring
    · rcases hM with g|g <;> grind -ring
    · have core : 253*e+372*v+268*w ≤ 315*r+344*i := by
        clear * - hre hir hrv3 hs3 he hi hv hr
        by_cases h : v=1
        · linarith only [hs3,hrv3,he.2,hi,h]
        have hv0 : v=0 := by omega
        by_cases hr1 : r≤1
        · by_cases hri : r=1 <;> by_cases hii : i=1 <;> omega
        linarith only [hs3,hr1,he.2,hi,hv0]
      linarith only [core,h,u.1,u.2.1,u.2.2,hkw,hc,hz]
  · rcases hM with g|g <;> grind -ring
  · rcases hM with g|g <;> grind -ring

theorem Point6435.near37_joint34_d (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1)
    (lo : Window6436.low.bound H) (range : H = 256) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 2*H ≤ V))))
    (d1 : G=H → 2*H ≤ V)
    (hV : -2*H ≤ V) :
    0 ≤ 356*K+252*r-164*w-177*G-509*e+20*c+19*L+31*X+4*V+27*z-717*v+696*i+397*e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at lo
  have hl : 16 ≤ H := by omega
  have hm0 : H%16 = 0 := by omega
  clear lo

  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e ≤ r := by omega
  have hir : i ≤ r := by omega
  have hrv : 2*v ≤ r := by omega
  have hrv3 : 3*v ≤ r := by
    by_cases u : v=1
    · have := hvE u
      omega
    omega
  rcases hG with h|h|h
  · have hn := d1 h
    rcases hV1 h with u|u|u|u <;> rcases hM with g|g <;> grind -ring
  · rcases hM with g|g <;> grind -ring
  · rcases hM with g|g <;> grind -ring


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
