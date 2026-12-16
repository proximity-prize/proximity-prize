import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.near49_z (q : Point6435 K r w e v i a H G c L X)
    (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 0 ≤ V))))
    (d1 : G=H → 2*H ≤ L ∧ (4*H ≤ L → 6*H ≤ L))
    (hV : V=0) (ve : v=1 → e=1) :
    0 ≤ 10800*K+13902*r-2624*w-11649*G-7624*e+4815*c+1689*L+505*X-29516*v+64715*i-32356*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e+2*v ≤ r := by clear * - hr he hp hv hi hv3; by_cases q : v=1 <;> omega
  have gc : H ≤ G := by clear * - hG hH; omega
  rcases hM with hm|hm
  · linarith only [hm,hML,hMX,ha,hkw,hs3,hc,gc,hH,hi,bi,hv.1,hv.2,hr,he.2]
  rcases hG with h|h|h
  · have hh := d1 h
    by_cases large : 3*H < M
    · have hhh : 4*H ≤ L ∧ 3*H ≤ X := by
        have := hV1 h
        clear * - this large hH
        omega
      have growth := hh.2 hhh.1
      linarith only [hhh.2,growth,ha,hkw,hs3,hc,h,hH,hi,bi,hv.1,hv.2,hr,he.1,hre]
    have rh : 2*r+4*i ≥ H+2*e := by
      clear * - hm h large range hp he hi
      omega
    obtain u|u|u|u := hV1 h
    all_goals first | linarith only [hm,hML,hMX,hkw,hs3,hc,h,hH,hi,bi,hv.1,hv.2,he.1,rh,hh.1,he.2,hre,hr,u,hL0,hX0] | lia
  · linarith only [hm,hML,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,hre]
  · by_cases big : 4*G-H < M
    · have hh := hhi big
      linarith only [hh,hm,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,hre]
    linarith only [big,hm,hML,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,he.2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
