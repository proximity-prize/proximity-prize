import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.zero37_special_d (q : Point6435 K r w e v i a H 0 c L X)
    (range : Window6436.special.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.special = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -2*H ≤ V) :
    0 ≤ Window6436.special.score37 .d K r w 0 e c L X V z v i b 0 := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score37] at range ⊢
  have z0 := hsp rfl
  clear hsp
  have uv : K-r+w=0 → 0 ≤ 288*K+203*r-134*w-489*e-578*v+423*i := by
    intro kt
    have sw : 3*w ≤ 2*r+3*i-4*v := by omega
    have hrv : 2*v ≤ r := by omega
    have hw1 : r=1 → w ≤ i := by omega
    clear * - kt he hi hv hr sw b0 bi hp hrv hw1
    by_cases sm : r ≤ 1
    · by_cases rr : r=1
      · have := hw1 rr
        omega
      omega
    by_cases odd : e=1
    · have ge : 3≤r := by omega
      linarith only [ge,odd,kt,sw,b0,bi,hi,hv.1,hv.2]
    have even : e=0 := by omega
    linarith only [sm,even,kt,sw,b0,bi,hi,hv.1,hv.2]
  rcases cost with h|h|h|h|h|h|h|h
  · linarith only [uv h.1,h.2.1,h.2.2.1,h.2.2.2,hz,hc]
  · linarith only [uv h.1,h.2.1,h.2.2.1,h.2.2.2,hV,hH,hz,hc]
  all_goals clear uv
  all_goals first | omega | grind (splits := 15) -ring

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
