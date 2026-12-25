import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.near65 (q:WallPoint6434 K r w e v i a H G)
  (sz:sizes65 H) (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice65 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤16-H ∨ 0≤H-32 ∧ 0≤32-H := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u27 : 0≤G-H-1 ∨ 0≤L-2*H := by clear * - pos l1;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((44)*K+(289)*r+(-179)*e+(-198)*G+(256)*i+(-403)*v+(120)*c+(33)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u17,u18,u23,u24,u25,u28,u5,u9]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·rcases u13 with u13|u13
     ·linarith only[bad,u0,u12,u13,u18,u21,u23,u25,u28,u9]
     ·rcases lt_or_ge K (2) with hh5|hh5
      ·linarith only[hh5,u13,u23]
      ·rcases lt_or_ge v (1) with hh6|hh6
       ·linarith only[bad,hh5,hh6,u0,u12,u13,u21,u28,u9]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh6,hh7,u14,u25,u5]
        ·linarith only[bad,hh7,u0,u14,u18,u21,u23,u24,u28,u3,u9]
   ·linarith only[bad,u0,u11,u17,u18,u23,u28,u29,u3,u5,u9]
   ·rcases u13 with u13|u13
    ·linarith only[bad,u11,u13,u17,u18,u23,u28,u29,u3,u5,u9]
    ·rcases lt_or_ge K (4) with hh3|hh3
     ·linarith only[hh3,u1,u13,u17,u23,u29,u9]
     ·rcases lt_or_ge v (1) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u17,u28,u29,u3,u5,u9]
      ·rcases u27 with u27|u27
       ·linarith only[bad,u0,u11,u18,u23,u27,u28,u29,u3,u5,u9]
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·linarith only[hh4,hh6,u14,u17,u29,u3,u5,u9]
        ·rcases u21 with u21|u21
         ·rcases u16 with u16|u16
          ·linarith only[bad,hh6,u0,u11,u14,u16,u18,u21,u23,u24,u27,u3]
          ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
         ·linarith only[bad,u0,u18,u21,u23,u28,u29,u3,u5,u9]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u18,u21,u23,u25,u29]
     ·linarith only[bad,hh3,u0,u11,u18,u21,u23,u25,u29,u5]
    ·rcases u13 with u13|u13
     ·linarith only[bad,u0,u12,u13,u18,u21,u23,u25,u28,u9]
     ·rcases lt_or_ge K (2) with hh6|hh6
      ·linarith only[hh6,u13,u23]
      ·rcases lt_or_ge v (1) with hh7|hh7
       ·linarith only[bad,hh6,hh7,u0,u12,u13,u21,u28,u9]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
        ·linarith only[hh7,hh8,u14,u25,u5]
        ·linarith only[bad,hh8,u0,u14,u18,u21,u23,u24,u28,u3,u9]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u16,u17,u18,u22,u23,u25,u28]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u10,u16,u21,u22,u23,u24,u25,u28,u6]
   ·linarith only[bad,u11,u16,u17,u18,u22,u23,u24,u28,u29,u3]
   ·linarith only[bad,u11,u16,u17,u18,u22,u23,u24,u28,u29,u3]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u10,u11,u21,u23,u25,u29,u4,u6]
    ·linarith only[bad,u10,u16,u21,u22,u23,u24,u25,u28,u6]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(95)*r+(-19)*e+(-66)*G+(16)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u10,u11,u12,u16,u17,u18,u23,u25,u28,u3]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u12,u16,u18,u21,u22,u23,u25,u28,u3]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u10,u11,u12,u21,u23,u25,u29,u6]
    ·linarith only[bad,u12,u16,u18,u21,u22,u23,u25,u28,u3]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-20)*e+(-12)*G+(3)*i+(-42)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u16,u17,u18,u23,u24,u25,u28,u3,u5]
  ·rcases lt_or_ge L (134) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u23,u24,u28,u3,u5]
   ·rcases u13 with u13|u13
    ·rcases u29 with u29|u29|u29|u29
     ·rcases u21 with u21|u21
      ·linarith only[u21,u29]
      ·linarith only[bad,u13,u16,u18,u21,u23,u25,u28,u3,u5]
     ·linarith only[bad,hh1,u11,u13,u16,u17,u18,u23,u29,u3,u5]
     ·linarith only[bad,hh1,u11,u13,u16,u17,u18,u23,u29,u3,u5]
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge K (1) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,hh5,hh6,u11,u12,u13,u18,u21,u23,u29]
        ·rcases lt_or_ge K (0) with hh7|hh7
         ·linarith only[hh7,u1,u12,u18,u2,u22,u23]
         ·linarith only[bad,hh6,hh7,u11,u12,u13,u21,u29,u5]
       ·linarith only[bad,hh5,u0,u11,u12,u13,u21,u29,u5]
      ·linarith only[bad,u13,u16,u18,u21,u23,u25,u28,u3,u5]
    ·rcases u29 with u29|u29|u29|u29
     ·rcases u21 with u21|u21
      ·linarith only[u21,u29]
      ·linarith only[bad,u16,u18,u21,u23,u24,u25,u28,u3,u5]
     ·linarith only[bad,hh1,u11,u16,u17,u18,u23,u24,u29,u3,u5]
     ·linarith only[bad,hh1,u11,u16,u17,u18,u23,u24,u29,u3,u5]
     ·rcases lt_or_ge K (2) with hh4|hh4
      ·linarith only[hh4,u13,u23]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh4,hh5,u0,u11,u12,u21,u29,u5]
        ·linarith only[bad,hh5,u13,u16,u21,u23,u25,u28,u3,u5]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[hh5,hh6,u14,u25,u5]
        ·rcases u21 with u21|u21
         ·rcases lt_or_ge K (3) with hh8|hh8
          ·linarith only[hh5,hh6,hh8,u13,u14,u23,u24]
          ·linarith only[bad,hh6,hh8,u0,u11,u14,u21,u29,u3,u5]
         ·linarith only[bad,u16,u18,u21,u23,u24,u25,u28,u3,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((25)*K+(156)*r+(43)*e+(-108)*G+(151)*i+(-220)*v+(66)*c+(18)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u10,u11,u16,u17,u18,u23,u24,u25,u28]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u10,u16,u21,u23,u24,u25,u28,u6]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u28,u29,u3]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u10,u11,u21,u23,u25,u29,u4,u6]
    ·linarith only[bad,u0,u10,u16,u21,u23,u24,u25,u28,u6]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(97)*r+(-108)*e+(-66)*G+(101)*i+(-136)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u16,u17,u18,u23,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·rcases lt_or_ge K (1) with hh14|hh14
     ·linarith only[bad,hh14,u12,u16,u18,u21,u23,u28,u3,u5]
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh14,u0,u12,u13,u16,u21,u28,u5]
      ·rcases lt_or_ge K (2) with hh16|hh16
       ·linarith only[hh16,u13,u23]
       ·rcases lt_or_ge v (1) with hh17|hh17
        ·linarith only[bad,hh16,hh17,u0,u12,u16,u21,u28,u5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
         ·linarith only[hh17,hh18,u14,u25,u5]
         ·linarith only[bad,hh18,u0,u14,u16,u18,u21,u23,u28,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u18,u21,u23,u25,u29]
     ·rcases lt_or_ge K (1) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u12,u18,u21,u23,u29,u3]
      ·rcases u13 with u13|u13
       ·linarith only[bad,hh4,u0,u11,u12,u13,u21,u29,u5]
       ·rcases lt_or_ge K (2) with hh6|hh6
        ·linarith only[hh6,u13,u23]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u11,u12,u21,u29,u5]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[hh7,hh8,u14,u25,u5]
          ·linarith only[bad,hh8,u0,u11,u14,u18,u21,u23,u24,u29,u5]
    ·rcases lt_or_ge K (1) with hh14|hh14
     ·linarith only[bad,hh14,u12,u16,u18,u21,u23,u28,u3,u5]
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh14,u0,u12,u13,u16,u21,u28,u5]
      ·rcases lt_or_ge K (2) with hh16|hh16
       ·linarith only[hh16,u13,u23]
       ·rcases lt_or_ge v (1) with hh17|hh17
        ·linarith only[bad,hh16,hh17,u0,u12,u16,u21,u28,u5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh18|hh18
         ·linarith only[hh17,hh18,u14,u25,u5]
         ·linarith only[bad,hh18,u0,u14,u16,u18,u21,u23,u28,u3,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-60)*e+(-66)*G+(98)*i+(-134)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u16,u17,u18,u23,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u18,u21,u23,u25,u29]
     ·linarith only[bad,hh3,u0,u11,u18,u21,u23,u25,u29,u5]
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((52)*K+(342)*r+(-318)*e+(-234)*G+(52)*i+(-477)*v+(142)*c+(39)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u12,u16,u17,u18,u23,u25,u28,u3,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases u13 with u13|u13
     ·linarith only[bad,u11,u12,u13,u18,u21,u23,u25,u29]
     ·rcases lt_or_ge K (2) with hh4|hh4
      ·linarith only[hh4,u13,u23]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·linarith only[bad,hh4,hh5,u0,u11,u12,u13,u21,u29]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[hh5,hh6,u14,u25,u5]
        ·linarith only[bad,hh6,u11,u14,u18,u21,u23,u24,u29,u5]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-1024 := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((11)*K+(70)*r+(-81)*e+(-48)*G+(11)*i+(-98)*v+(30)*c+(8)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u12,u16,u17,u18,u23,u25,u28,u3,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh3,u11,u12,u18,u21,u23,u25,u29]
     ·rcases lt_or_ge K (1) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh3,hh4,hh5,u12,u18,u2,u23]
       ·rcases lt_or_ge K (0) with hh6|hh6
        ·linarith only[hh6,u1,u12,u18,u2,u22,u23]
        ·linarith only[bad,hh5,hh6,u11,u12,u21,u29,u3,u5]
      ·rcases u13 with u13|u13
       ·linarith only[bad,hh4,u0,u11,u12,u13,u21,u29,u5]
       ·rcases lt_or_ge K (2) with hh6|hh6
        ·linarith only[hh6,u13,u23]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u11,u12,u21,u29,u5]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[hh7,hh8,u14,u25,u5]
          ·linarith only[bad,hh8,u11,u14,u18,u21,u23,u24,u29,u5]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
