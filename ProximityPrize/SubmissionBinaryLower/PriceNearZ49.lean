import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 4800000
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
  (hV : V=0) (ve : v=1 → e=1) (big : 32<H → 64∣H) :
  (H≤32 → 0≤108*K+195*r-14*w-162*G-116*e+81*c+27*L-355*v+369*i) ∧
   (64≤H → 0≤184*K+320*r-16*w-276*G-192*e+138*c+46*L-601*v+630*i) := by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
 have vre : e+2*v≤r := by
  clear * - hr he hp hv hi hv3
  by_cases hx:v=1
  ·have:=hv3 hx
   omega
  omega
 rcases hG with h|h|h
 ·obtain ⟨h1,h2⟩:=d1 h
  have m4: M≤3*H ∨ 6*H≤L := by
   rcases hV1 h with z|z|z|z <;> omega
  clear hV0 hV1 hhi d1 hMX hX hX0 hV
  constructor
  ·intro bound
   rcases m4 with p|p <;> rcases hM with t|t <;>
    first | linarith | omega | grind (splits := 20) -ring
  ·intro bound
   have md:=big (by omega)
   rcases m4 with p|p <;> rcases hM with t|t <;>
    first | linarith | omega | grind (splits := 20) -ring
 all_goals
  clear d1 hV0 hV1 hMX hX hX0 hV
  constructor <;> intro bound <;> rcases hM with t|t <;>
   first | linarith | omega | grind (splits := 20) -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
