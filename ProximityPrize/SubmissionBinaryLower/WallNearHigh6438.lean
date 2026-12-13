import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.near36_high_e (q : Point6435 K r w e v i a H G c L X)
    (hvE : v=1 → e=1)
    (range : Window6436.high.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 4*H ≤ V))))
    (hV : -4*H ≤ V) :
    0 ≤ 125*K+115*r-68*w-66*G-227*e+11*c+7*L+10*X+2*V+8*z-283*v+302*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at range
  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e ≤ r := by omega
  have hir : i ≤ r := by omega
  have hrv : 2*v ≤ r := by omega
  have hrv3 : 3*v ≤ r := by
    by_cases u : v=1
    · have := hvE u
      omega
    omega
  have core : 193*w+227*e+283*v ≤ 240*r+302*i := by
    clear * - hre hir hrv3 hs3 he hi hv hr hp
    by_cases vo : v=1
    · linarith only [vo,hrv3,hs3,hi,he.2]
    have vz : v=0 := by omega
    by_cases big : 3 ≤ r
    · linarith only [big,vz,hs3,hi,he.2]
    have rr : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases rr with rr|rr|rr <;> subst r <;> by_cases hi0 : i=0 <;> omega
  rcases hG with h|h|h
  · rcases hV1 h with u|u|u|u
    · rcases hM with g|g <;> grind -ring
    · rcases hM with g|g <;> grind -ring
    · rcases hM with g|g <;> grind -ring
    · linarith only [core,u,hkw,h,hz,hc]
  · have qv := hV0 (by omega)
    rcases hM with g|g <;> by_cases big : 4*G-H < M <;> grind -ring
  · have qv := hV0 (by omega)
    rcases hM with g|g <;> by_cases big : 4*G-H < M <;> grind -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
