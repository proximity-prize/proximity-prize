import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L X V b z : ℤ}
theorem Point6435.far49_z (q : Point6435 K r w e v i a H G c L X)
  (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
  (src : i=1 → e=1) (hz : 0 ≤ z)
  (hG : H ≤ G) (hw : w ≤ r)
  (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r)
  (hV : V=0) :
  (H≤32 → 0≤108*K+195*r-14*w-162*G-116*e+81*c+27*L-355*v+369*i) ∧
   (64≤H → 0≤184*K+320*r-16*w-276*G-192*e+138*c+46*L-601*v+630*i) := by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 constructor <;> intro bound <;> rcases hcase with h|h <;>
  first | linarith | omega | grind (splits := 16) -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
