import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.far65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice65 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((44)*K+(289)*r+(-179)*e+(-198)*G+(256)*i+(-403)*v+(120)*c+(33)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u17,u19,u20,u3,u5,u7,u9]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u4,u7]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(95)*r+(-19)*e+(-66)*G+(16)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-20)*e+(-12)*G+(3)*i+(-42)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((25)*K+(156)*r+(43)*e+(-108)*G+(151)*i+(-220)*v+(66)*c+(18)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u4,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(97)*r+(-108)*e+(-66)*G+(101)*i+(-136)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-60)*e+(-66)*G+(98)*i+(-134)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((52)*K+(342)*r+(-318)*e+(-234)*G+(52)*i+(-477)*v+(142)*c+(39)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-1024 := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((11)*K+(70)*r+(-81)*e+(-48)*G+(11)*i+(-98)*v+(30)*c+(8)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
