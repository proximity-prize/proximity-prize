import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 8800000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L X V b z:ℤ}
theorem Point6435.zero49_z (q:Point6435 K r w e v i a H 0 c L X)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=0) (hz:0≤z)
  (hsp:Window6436.low = .special → z=0)
  (h16:H%16=0) (hw:w ≤ r+i) (hn:w<0 → -w≤K)
  (hv3:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost:(K-r+w=0∧0≤ L∧0≤ X∧0≤ V)∨(K-r+w=0∧0≤ L∧0≤ X∧H≤ z) ∨
   (4*(K-r+w)=H ∧ -2*H≤ V)∨(4*(K-r+w)=H∧H≤ z)∨2*H≤4*(K-r+w) ∨
   (4*(K-r+w)= -H ∧ -H≤ X)∨(4*(K-r+w)= -H∧H≤ z)∨4*(K-r+w)≤ -2*H)
  (hV:V=0) :
  (H≤32 → 0≤44*K+80*r-6*w-66*0-48*e+33*c+11*L-148*v+150*i) ∧
   (H=64 → 0≤89*K+150*r-7*w-132*0-147*e+66*c+22*L-285*v+297*i) ∧
   (H=64 → 0≤207*K+343*r-25*w-288*0-550*e+144*c+48*L-656*v+662*i) ∧
   (H=128 → 0≤272*K+474*r-25*w-408*0-285*e+204*c+68*L-891*v+911*i) ∧
   (256≤H → 0≤164*K+284*r-14*w-246*0-202*e+123*c+41*L-535*v+547*i):=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 clear hsp
 refine ⟨?_,?_,?_,?_,?_⟩<;>intro bound<;>rcases cost with h|h|h|h|h|h|h|h <;>
  first | linarith | omega | grind (splits:=16) -ring
