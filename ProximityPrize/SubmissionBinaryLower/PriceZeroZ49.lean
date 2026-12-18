import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L X V b z : ℤ}
theorem Point6435.zero49_z (q : Point6435 K r w e v i a H 0 c L X)
  (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
  (src : i=1 → e=0) (hz : 0 ≤ z)
  (hsp : Window6436.low = .special → z=0)
  (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
  (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
  (cost : (K-r+w=0 ∧ 0≤ L ∧ 0≤ X ∧ 0≤ V) ∨ (K-r+w=0 ∧ 0≤ L ∧ 0≤ X ∧ H≤ z) ∨
   (4*(K-r+w)=H ∧ -2*H≤ V) ∨ (4*(K-r+w)=H ∧ H≤ z) ∨ 2*H≤4*(K-r+w) ∨
   (4*(K-r+w)= -H ∧ -H≤ X) ∨ (4*(K-r+w)= -H ∧ H≤ z) ∨ 4*(K-r+w)≤ -2*H)
  (hV : V=0) :
  (H≤32 → 0≤108*K+195*r-14*w-162*0-116*e+81*c+27*L-355*v+369*i) ∧
   (64≤H → 0≤184*K+320*r-16*w-276*0-192*e+138*c+46*L-601*v+630*i) := by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 clear hsp
 constructor <;> intro bound <;> rcases cost with h|h|h|h|h|h|h|h <;>
  first | linarith | omega | grind (splits := 16) -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
