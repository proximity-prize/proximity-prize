import ProximityPrize.SubmissionBinaryLower.WallZero67
import ProximityPrize.SubmissionBinaryLower.WallFar67
import ProximityPrize.SubmissionBinaryLower.WallNear67
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.main65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (sz:sizes65 H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice65 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤16-H ∨ 0≤H-32 ∧ 0≤32-H := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((44)*K+(289)*r+(-179)*e+(-198)*G+(256)*i+(-403)*v+(120)*c+(33)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u1,u17,u2,u24,u25,u8,u9]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u0,u18,u19,u21,u24,u25,u26,u28,u5,u9]
   ·linarith only[bad,u11,u17,u18,u19,u23,u24,u27,u28,u5,u8,u9]
   ·linarith only[bad,u0,u11,u17,u18,u24,u27,u28,u5,u8,u9]
   ·rcases lt_or_ge w (21) with hh2|hh2
    ·linarith only[bad,hh2,u0,u11,u17,u19,u24,u27,u28,u3,u5,u9]
    ·rcases u16 with u16|u16
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[hh2,hh6,hh7,u14,u16,u18,u2,u21,u27,u5]
        ·rcases lt_or_ge K (10) with hh8|hh8
         ·linarith only[hh0,hh8,u1,u17,u18,u2,u27,u9]
         ·linarith only[bad,hh7,hh8,u11,u16,u19,u21,u24,u27,u28,u3,u5]
       ·linarith only[bad,hh2,hh6,u11,u14,u16,u18,u19,u21,u27,u3,u5]
      ·linarith only[bad,u0,u18,u19,u21,u24,u25,u26,u28,u5,u9]
     ·rcases lt_or_ge r (23) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (11) with hh5|hh5
       ·linarith only[hh5,u1,u14,u16,u17,u18,u2,u24,u27,u5,u8]
       ·linarith only[hh4,hh5,u14,u16,u17,u18,u2,u22,u24,u27,u8]
      ·rcases u13 with u13|u13
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh4,u0,u11,u13,u16,u18,u19,u21,u27,u5]
        ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
       ·rcases lt_or_ge K (23) with hh6|hh6
        ·linarith only[hh6,u13,u16,u17,u24,u27]
        ·rcases lt_or_ge ((r-e)/2) (12) with hh7|hh7
         ·linarith only[hh6,hh7,u13,u14,u16,u17,u24,u27,u5]
         ·rcases u21 with u21|u21
          ·linarith only[bad,hh7,u0,u11,u14,u16,u18,u19,u21,u24,u27,u28,u3]
          ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,hh0,u0,u11,u17,u19,u24,u25,u26,u27,u28,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u10,u16,u18,u19,u21,u22,u24,u25,u4,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u22,u24,u27,u28,u8]
   ·linarith only[bad,hh0,u11,u18,u22,u24,u27,u28]
   ·rcases lt_or_ge K (41) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases lt_or_ge r (45) with hh3|hh3
     ·linarith only[hh2,hh3,u16,u17,u24,u27,u8]
     ·rcases u13 with u13|u13
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge K (42) with hh6|hh6
        ·linarith only[hh3,hh5,hh6,u16,u17,u18,u2,u27]
        ·rcases lt_or_ge ((r-e)/2) (23) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u11,u13,u14,u16,u19,u24,u27,u28,u5]
         ·rcases u21 with u21|u21
          ·linarith only[bad,hh7,u11,u13,u14,u16,u18,u19,u21,u27,u4]
          ·linarith only[bad,u10,u16,u19,u21,u22,u24,u25,u27,u4,u8]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh2,hh3,hh5,u11,u13,u16,u19,u21,u22]
        ·linarith only[bad,u10,u16,u19,u21,u22,u24,u25,u27,u4,u8]
      ·rcases lt_or_ge K (44) with hh5|hh5
       ·linarith only[hh5,u13,u16,u17,u24,u27]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh5,u0,u11,u13,u16,u19,u21,u24,u27,u28,u4]
        ·linarith only[bad,u13,u16,u19,u21,u22,u24,u25,u27,u4]
   ·linarith only[bad,hh0,u11,u16,u19,u22,u24,u25,u27,u4,u8]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(95)*r+(-19)*e+(-66)*G+(16)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·linarith only[bad,hh0,u1,u11,u18,u24,u27,u28,u3,u5]
   ·rcases lt_or_ge r (45) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases u13 with u13|u13
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge K (41) with hh5|hh5
       ·linarith only[bad,hh2,hh5,u1,u11,u17,u18,u19,u2,u27,u5]
       ·rcases lt_or_ge K (42) with hh7|hh7
        ·rcases lt_or_ge i (1) with hh8|hh8
         ·linarith only[bad,hh2,hh7,hh8,u11,u17,u18,u19,u2,u27,u5]
         ·linarith only[bad,hh2,hh5,hh8,u11,u13,u16,u19,u21,u5]
        ·linarith only[bad,hh7,u0,u11,u13,u16,u19,u21,u24,u27,u28,u5]
      ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
     ·linarith only[bad,u11,u13,u16,u17,u18,u19,u24,u27,u28,u3,u5]
   ·linarith only[bad,hh0,u1,u11,u16,u19,u24,u25,u27,u28,u5,u8]
 ·have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-20)*e+(-12)*G+(3)*i+(-42)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u16,u18,u19,u21,u24,u25,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u18,u19,u24,u27,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u18,u24,u27,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u18,u19,u24,u27,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u19,u24,u25,u27,u28,u3,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((25)*K+(156)*r+(43)*e+(-108)*G+(151)*i+(-220)*v+(66)*c+(18)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u4,u8]
  ·linarith only[bad,u11,u16,u17,u18,u19,u23,u24,u27,u28,u4,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u4,u8]
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u2,u22,u24,u27,u8]
   ·rcases lt_or_ge K (84) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u11,u16,u18,u19,u2,u22,u24,u27,u8]
    ·rcases lt_or_ge r (91) with hh3|hh3
     ·linarith only[bad,hh2,hh3,u0,u11,u16,u17,u19,u24,u27,u28,u4]
     ·rcases lt_or_ge a (2) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (46) with hh5|hh5
       ·linarith only[bad,hh3,hh5,u0,u11,u14,u16,u18,u19,u24,u27,u28,u8]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh4,hh5,u0,u11,u14,u16,u19,u21,u24,u27,u3,u4]
        ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u27,u4,u8]
      ·linarith only[bad,hh4,u0,u11,u16,u17,u18,u19,u24,u27,u3,u4]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u4,u8]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(97)*r+(-108)*e+(-66)*G+(101)*i+(-136)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
  ·linarith only[bad,u11,u16,u17,u18,u19,u23,u24,u27,u28,u5,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·rcases u13 with u13|u13
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh1,u0,u11,u13,u16,u18,u19,u21,u27,u5]
     ·linarith only[bad,u0,u16,u18,u19,u21,u24,u26,u27,u28,u5]
    ·linarith only[bad,u0,u11,u13,u16,u17,u18,u19,u24,u27,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u28,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-60)*e+(-66)*G+(98)*i+(-134)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (171) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,u11,u16,u17,u18,u19,u23,u24,u27,u28,u5,u8]
   ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
   ·rcases lt_or_ge w (333) with hh2|hh2
    ·linarith only[bad,hh2,u0,u11,u16,u17,u19,u24,u27,u28,u3,u5]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge r (179) with hh5|hh5
      ·linarith only[hh5,u1,u16,u17,u18,u2,u24,u27,u8]
      ·rcases lt_or_ge K (166) with hh6|hh6
       ·linarith only[hh5,hh6,u1,u16,u17,u18,u2,u27]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·rcases lt_or_ge ((r-e)/2) (90) with hh8|hh8
         ·linarith only[hh2,hh7,hh8,u14,u16,u18,u2,u21,u27,u5]
         ·linarith only[bad,hh2,hh7,hh8,u11,u14,u16,u18,u19,u21,u27,u5]
        ·linarith only[bad,hh6,hh7,u11,u16,u19,u21,u24,u27,u28,u3,u5]
     ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,hh0,u0,u11,u17,u19,u24,u25,u26,u27,u28,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((52)*K+(342)*r+(-318)*e+(-234)*G+(52)*i+(-477)*v+(142)*c+(39)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge e (1) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u22,u24,u27,u28,u8]
   ·rcases lt_or_ge K (332) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases lt_or_ge ((r-e)/2) (179) with hh3|hh3
     ·linarith only[hh2,hh3,u14,u16,u17,u24,u27,u5,u8]
     ·rcases u21 with u21|u21
      ·rcases u13 with u13|u13
       ·linarith only[bad,hh1,hh3,u11,u13,u14,u16,u18,u19,u21,u27]
       ·rcases lt_or_ge ((r-e)/2) (180) with hh6|hh6
        ·linarith only[hh6,u13,u14,u16,u17,u24,u27,u5]
        ·linarith only[bad,hh1,hh6,u0,u11,u13,u14,u16,u19,u21,u24,u27,u28]
      ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
 ·have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-1024 := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((11)*K+(70)*r+(-81)*e+(-48)*G+(11)*i+(-98)*v+(30)*c+(8)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
