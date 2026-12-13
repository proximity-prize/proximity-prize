import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.zero36_high_e (q : Point6435 K r w e v i a H 0 c L X)
    (hwe : i=0 → e=1 → w<r)
    (range : Window6436.high.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.high = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -4*H ≤ V) :
    0 ≤ 125*K+115*r-68*w-66*0-227*e+11*c+7*L+10*X+2*V+8*z-283*v+302*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at range
  clear hsp
  have core (eq : K-r+w=0) : 0 ≤ 125*K+115*r-68*w-227*e-283*v+302*i := by
    clear * - eq so hi hv he hr hp b0 hv3
    have sw : 3*w ≤ 2*r+3*i-4*v := by omega
    by_cases vo : v=1
    · have := hv3 vo
      by_cases re : r=2
      · omega
      linarith only [vo,this.1,this.2.1,show 3 ≤ r by omega,eq,hi,he.2]
    have vz : v=0 := by omega
    by_cases big : 3 ≤ r
    · linarith only [big,vz,sw,hi,he.2,eq]
    have rr : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases rr with rr|rr|rr <;> subst r <;> by_cases hi0 : i=0 <;> omega
  rcases cost with h|h|h|h|h|h|h|h
  · linarith only [core h.1,h,hc,hz]
  · linarith only [core h.1,h,hc,hV]
  all_goals first | omega | grind -ring

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
