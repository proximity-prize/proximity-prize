import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.zero48_z (q : Point6435 K r w e v i a H 0 c L X)
    (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6436.low = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤ L ∧ 0≤ X ∧ 0≤ V) ∨ (K-r+w=0 ∧ 0≤ L ∧ 0≤ X ∧ H≤ z) ∨
      (4*(K-r+w)=H ∧ -2*H≤ V) ∨ (4*(K-r+w)=H ∧ H≤ z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤ X) ∨ (4*(K-r+w)= -H ∧ H≤ z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : V=0) :
    0 ≤ 411*K+578*r-145*w-422*0-299*e+169*c+60*L+21*X-1184*v+2591*i-1296*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  clear hsp
  rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits := 12) -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
