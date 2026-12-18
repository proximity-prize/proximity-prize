import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L X V b z : ℤ}
theorem Point6435.main49_z (q : Point6435 K r w e v i a H G c L X)
  (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
  (src : i=1 → e=1) (hz : 0 ≤ z)
  (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*G≤5*c))
  (hw : r< w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
  (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
  (hmt : 2*H≤ G → -2*H ≤ V)
  (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w))
  (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ X) ∨ 17*H≤4*(K-r+w))
  (ht : G=H →
    (4*(K-r+w)=0*H ∧ 2*H≤ L ∧ -H≤ X ∧ 0≤ V) ∨
    (4*(K-r+w)=1*H ∧ 0≤ X ∧ 0≤ V) ∨
    (4*(K-r+w)=2*H ∧ 2*H≤ L ∧ 0≤ V) ∨
    (4*(K-r+w)=3*H ∧ 0≤ V) ∨
    (4*(K-r+w)=4*H ∧ 2*H≤ L ∧ -H≤ X ∧ 0≤ V) ∨
    (4*(K-r+w)=5*H ∧ 0≤ X ∧ 0≤ V) ∨
    (4*(K-r+w)=6*H ∧ 2*H≤ L ∧ 0≤ V) ∨ 7*H≤4*(K-r+w))
  (hV : V=0) :
  (H≤32 → 0≤108*K+195*r-14*w-162*G-116*e+81*c+27*L-355*v+369*i) ∧
   (64≤H → 0≤184*K+320*r-16*w-276*G-192*e+138*c+46*L-601*v+630*i) := by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 let s := 2*K-w+3*i-4*v-b
 let y := 3*r-2*G
 have hs0 : 0 ≤ s := by unfold s; linarith only [so]
 have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
 have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
 have ext : e+b ≤ s+a+i := by
  have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
  clear * - par hs0 ha hi hv he b0 bi
  clear_value s
  omega
 unfold s y at *
 clear hmt hX he1 hs hr hK
 rcases hmc with h|h|h|h
 ·have cut : 4*(K-r+w)≤5*H ∨ 2*H≤L ∨ 7*H≤4*(K-r+w) := by
   rcases ht h with u|u|u|u|u|u|u|u <;> omega
  clear ht hmt2 hmt3
  constructor
  ·intro bound
   rcases cut with u|u|u
   ·have lev:H=16 ∨ H=32:=by omega
    rcases lev with e1|e1 <;> by_cases vv:v=1
    all_goals try have v1:=(hv1 vv).1
    all_goals first | omega | grind (splits := 20) -ring
   ·first | linarith | omega | grind (splits := 20) -ring
   ·first | linarith | omega | grind (splits := 20) -ring
  ·intro bound
   rcases cut with u|u|u <;>
    first | linarith | omega | grind (splits := 20) -ring
 all_goals
  clear ht hmt2 hmt3
  constructor <;> intro bound <;>
   first | linarith | omega | grind (splits := 20) -ring
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
