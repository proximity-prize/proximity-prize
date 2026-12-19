import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 8800000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L X V b z:ℤ}
theorem Point6435.near49_z (q:Point6435 K r w e v i a H G c L X)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=1) (hz:0≤z)
  (hG:G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c))
  (hkw:K=r-w) (hs3:3*w≤2*r+3*i-4*v) (hv3:v=1 → 2 ≤ r)
  (hL0:0≤L) (hX0 : -H≤X)
  (hN:∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M) ∧
   M-H≤L∧M-2*H≤X∧(4*G-H<M → 4*G≤L)∧(G≠H → -2*H≤V) ∧
   (G=H → ((M≤H ∧ -4*H≤V) ∨
     (M≤2*H∧2*H≤L∧0≤X ∧ -2*H≤V) ∨
     (M≤3*H∧2*H≤L∧H≤X ∧ -2*H≤V) ∨
     (4*H≤L∧3*H≤X∧0≤V))))
  (d1:G=H → 2*H≤L∧(4*H≤L → 6*H≤L))
  (hV:V=0) (ve:v=1 → e=1) (big:32<H → 64∣H) :
  (H≤32 → 0≤44*K+80*r-6*w-66*G-48*e+33*c+11*L-148*v+150*i) ∧
   (H=64 → 0≤89*K+150*r-7*w-132*G-147*e+66*c+22*L-285*v+297*i+97*e) ∧
   (H=64 → 0≤207*K+343*r-25*w-288*G-550*e+144*c+48*L-656*v+662*i) ∧
   (H=128 → 0≤272*K+474*r-25*w-408*G-285*e+204*c+68*L-891*v+911*i) ∧
   (256≤H → 0≤164*K+284*r-14*w-246*G-202*e+123*c+41*L-535*v+547*i):=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩:=hN
 have vre:e+2*v≤r:=by
  clear * - hr he hp hv hi hv3
  by_cases hx:v=1
  ·have:=hv3 hx
   omega
  omega
 rcases hG with h|h|h
 ·obtain ⟨h1,h2⟩:=d1 h
  have m4: M≤3*H∨6*H≤L:=by
   rcases hV1 h with z|z|z|z<;>omega
  clear hV0 hV1 hhi d1 hMX hX hX0 hV
  refine ⟨?_,?_,?_,?_,?_⟩
  ·intro bound
   rcases m4 with p|p<;>rcases hM with t|t <;>
    first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
  ·intro bound
   have md:=big (by omega)
   rcases m4 with p|p<;>rcases hM with t|t <;>
    first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
  ·intro bound
   have md:=big (by omega)
   rcases m4 with p|p<;>rcases hM with t|t <;>
    first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
  ·intro bound
   have md:=big (by omega)
   rcases m4 with p|p<;>rcases hM with t|t <;>
    first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
  ·intro bound
   have md:=big (by omega)
   rcases m4 with p|p<;>rcases hM with t|t <;>
    first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
 all_goals
  clear d1 hV0 hV1 hMX hX hX0 hV
  refine ⟨?_,?_,?_,?_,?_⟩<;>intro bound<;>rcases hM with t|t <;>
   first | linarith | omega | grind (splits:=20) -ring | (by_cases r1:r≤1<;>by_cases vv:v=1<;>by_cases iz:i=1<;>first | omega | linarith | grind (splits:=24) -ring)
