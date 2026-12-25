import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.zero65 (q:WallPoint6434 K r w e v i a H 0)
  (div8:64≤H → 8∣K-r+w) (div32:128≤H → 32∣K-r+w)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice65 H K r w 0 e c L i v:=by
 intro hc
 let G:ℤ:=0
 have g0:G=0:=rfl
 change wallPrice65 H K r w G e c L i v
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((44)*K+(289)*r+(-179)*e+(-198)*G+(256)*i+(-403)*v+(120)*c+(33)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u11,u12,u17,u18,u21,u23,u6]
    ·linarith only[bad,u0,u11,u17,u21,u23,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u6,u7]
    ·linarith only[bad,hh0,u0,u17,u21,u23,u3,u5,u7]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u0,u11,u12,u13,u17,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u0,u11,u12,u13,u17,u21,u7]
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(1)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases u23 with u23|u23|u23
  ·rcases u21 with u21|u21
   ·linarith only[bad,u10,u11,u17,u18,u21,u23,u4,u6]
   ·linarith only[bad,u0,u11,u17,u21,u23,u3,u4,u7]
  ·rcases u20 with u20|u20
   ·rcases u13 with u13|u13
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·linarith only[bad,hh3,u11,u13,u15,u17,u20,u23,u3,u4,u7]
     ·linarith only[bad,hh3,u11,u13,u15,u17,u23,u4,u6,u7]
    ·linarith only[bad,u0,u11,u13,u17,u20,u23,u3,u4]
   ·rcases u13 with u13|u13
    ·linarith only[bad,u10,u11,u13,u17,u20,u23,u4,u6]
    ·rcases u22 with u22|u22|u22
     ·linarith only[bad,u0,u11,u13,u17,u20,u22,u23,u4]
     ·linarith only[bad,u0,u11,u13,u17,u22,u23,u3,u4]
     ·linarith only[bad,u0,u11,u13,u17,u22,u23,u3,u4]
  ·rcases u21 with u21|u21
   ·linarith only[bad,u11,u17,u21,u23,u4,u6,u7]
   ·linarith only[bad,u0,u11,u17,u21,u23,u3,u4,u7]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div8 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-8*((K-r+w)/8) ∧ 0≤-(K-r+w-8*((K-r+w)/8)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(95)*r+(-108)*e+(-66)*G+(16)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/8) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-10) with hh5|hh5
      ·rcases lt_or_ge ((K-r+w)/8) (2) with hh6|hh6
       ·linarith only[hh5,hh6,u15,u23]
       ·linarith only[bad,hh6,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh5,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/8) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u5,u7]
     ·rcases u22 with u22|u22|u22
      ·linarith only[bad,hh0,u17,u21,u22,u23,u5,u7]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/8) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21,u7]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/8) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh3,u11,u12,u15,u17,u18,u21,u5]
      ·linarith only[hh2,u21]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-20)*e+(-12)*G+(3)*i+(-42)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/4) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u11,u12,u15,u17,u18,u21,u23,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u19,u20,u23,u5,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u20,u23,u5,u7]
      ·rcases u22 with u22|u22|u22
       ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u22,u23,u5]
       ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u22,u23,u3,u5]
       ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u22,u23,u3,u5]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u5,u7]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[hh4,u14,u21,u5]
      ·rcases u20 with u20|u20
       ·linarith only[bad,hh0,hh4,u0,u13,u14,u17,u20,u23,u3,u5]
       ·linarith only[bad,hh0,hh4,u0,u13,u14,u17,u20,u23,u3,u5]
  ·rcases lt_or_ge w (1) with hh1|hh1
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u20,u3,u5,u7]
     ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u20,u3,u5,u7]
    ·rcases u13 with u13|u13
     ·linarith only[bad,hh0,hh1,hh2,u0,u10,u11,u12,u13,u15,u17]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,u0,u11,u12,u13,u15,u17,u21,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[hh5,u14,u21,u5]
       ·linarith only[bad,hh0,hh1,hh2,hh5,u0,u11,u13,u14,u15,u17,u3]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge ((K-r+w)/4) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh3,u10,u11,u12,u15,u17,u19,u21]
     ·linarith only[bad,hh0,hh3,u11,u12,u15,u17,u18,u21,u5]
    ·linarith only[hh1,u21]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div32 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-32*((K-r+w)/32) ∧ 0≤-(K-r+w-32*((K-r+w)/32)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((25)*K+(156)*r+(-181)*e+(-108)*G+(151)*i+(-220)*v+(66)*c+(18)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u0,u11,u12,u15,u17,u18,u21,u23,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/32) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u5,u7]
     ·rcases u22 with u22|u22|u22
      ·linarith only[bad,hh0,u0,u17,u21,u22,u23,u5,u7]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/32) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/32) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·have qdiv:=div32 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-32*((K-r+w)/32) ∧ 0≤-(K-r+w-32*((K-r+w)/32)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(97)*r+(-108)*e+(-66)*G+(101)*i+(-136)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u0,u11,u12,u15,u17,u18,u21,u23,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/32) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u5,u7]
     ·rcases u22 with u22|u22|u22
      ·linarith only[bad,hh0,u0,u17,u21,u22,u23,u5,u7]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/32) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21,u7]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/32) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-60)*e+(-66)*G+(98)*i+(-134)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u0,u11,u12,u17,u18,u21,u23,u6]
    ·linarith only[bad,hh0,u0,u11,u17,u21,u23,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u6,u7]
    ·linarith only[bad,hh0,u0,u17,u21,u23,u3,u5,u7]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u0,u11,u12,u13,u17,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u0,u11,u12,u13,u17,u21,u7]
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((52)*K+(342)*r+(-318)*e+(-234)*G+(52)*i+(-477)*v+(142)*c+(39)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u13 with u13|u13
    ·linarith only[bad,u11,u12,u13,u17,u18,u23,u6]
    ·rcases u21 with u21|u21
     ·linarith only[bad,u11,u12,u13,u17,u18,u21,u23]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[hh4,u14,u21,u5]
      ·linarith only[bad,hh4,u0,u11,u14,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u19,u20,u23,u3,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u20,u23,u5,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u6,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u13,u17,u21,u23,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u11,u12,u13,u17,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u11,u12,u13,u17,u21,u7]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
     ·linarith only[hh3,u14,u21,u5]
     ·linarith only[bad,hh0,hh3,u0,u11,u14,u17,u21,u3,u7]
 ·have qdiv:=div32 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-32*((K-r+w)/32) ∧ 0≤-(K-r+w-32*((K-r+w)/32)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((11)*K+(70)*r+(-81)*e+(-48)*G+(11)*i+(-98)*v+(30)*c+(8)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u11,u12,u15,u17,u18,u21,u23,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/32) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u5,u7]
     ·rcases u22 with u22|u22|u22
      ·linarith only[bad,hh0,u17,u21,u22,u23,u5,u7]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u21,u22,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/32) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/32) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
