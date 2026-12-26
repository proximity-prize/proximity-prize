import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47

set_option Elab.async false
section Batch68WallZero67
set_option linter.all false

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.zero65 (q:WallPoint6434 K r w e v i a H 0)
  (div8:32≤H → 8∣K-r+w) (div16:64≤H → 16∣K-r+w) (div32:128≤H → 32∣K-r+w) (div64:256≤H → 64∣K-r+w)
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
 refine ⟨fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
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
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(-6)*e+(-6)*G+(12)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases u23 with u23|u23|u23
  ·rcases u21 with u21|u21
   ·linarith only[bad,u0,u10,u11,u12,u17,u18,u21,u23,u6]
   ·linarith only[bad,u0,u11,u17,u21,u23,u3,u5,u7]
  ·rcases u20 with u20|u20
   ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·linarith only[hh2,hh3,u14,u15,u19,u20,u7]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh3,u0,u11,u12,u15,u17,u20,u21,u23,u7]
      ·linarith only[bad,hh3,u0,u11,u15,u17,u21,u23,u3,u5]
    ·linarith only[bad,hh2,u0,u11,u14,u17,u20,u23,u3,u5,u7]
   ·rcases lt_or_ge K (1) with hh2|hh2
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge ((K-r+w)/4) (0) with hh4|hh4
      ·linarith only[bad,hh4,u0,u11,u13,u15,u17,u20,u23,u5,u7]
      ·linarith only[bad,hh4,u0,u11,u12,u13,u15,u17,u20,u23,u7]
     ·linarith only[hh2,u13,u20]
    ·rcases u13 with u13|u13
     ·linarith only[bad,hh2,u0,u11,u12,u13,u17,u20,u23,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,u0,u11,u12,u13,u17,u20,u21,u23,u5]
      ·rcases lt_or_ge ((K-r+w)/4) (0) with hh5|hh5
       ·linarith only[bad,hh5,u0,u11,u13,u15,u17,u20,u23,u3,u5]
       ·linarith only[bad,hh5,u0,u11,u13,u15,u17,u21,u23,u3,u5]
  ·rcases u13 with u13|u13
   ·linarith only[bad,u0,u11,u12,u13,u17,u23,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u11,u12,u13,u17,u21,u23,u7]
    ·rcases u20 with u20|u20
     ·linarith only[bad,u0,u11,u13,u17,u20,u21,u23,u3,u5]
     ·linarith only[bad,u0,u11,u13,u17,u20,u21,u23,u3,u5]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div8 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-8*((K-r+w)/8) ∧ 0≤-(K-r+w-8*((K-r+w)/8)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(-13)*e+(-12)*G+(3)*i+(-25)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u11,u12,u17,u18,u21,u23,u6]
    ·linarith only[bad,hh0,u0,u11,u17,u21,u23,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/8) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u12,u17,u21,u23,u6,u7]
    ·linarith only[bad,hh0,u0,u17,u21,u23,u3,u5,u7]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u11,u12,u13,u17,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u11,u12,u13,u17,u21,u7]
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u5]
 ·have qdiv:=div8 (by omega)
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
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((10)*K+(62)*r+(-68)*e+(-42)*G+(10)*i+(-144)*v+(27)*c+(7)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/8) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u11,u12,u15,u17,u18,u21,u23,u5]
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
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[hh4,u14,u21,u5]
      ·rcases u20 with u20|u20
       ·linarith only[bad,hh0,hh4,u0,u13,u14,u17,u20,u23,u3,u5]
       ·linarith only[bad,hh0,hh4,u0,u13,u14,u17,u20,u23,u3,u5]
  ·rcases lt_or_ge w (1) with hh1|hh1
   ·rcases lt_or_ge ((K-r+w)/8) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u20,u3,u5,u7]
     ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u20,u3,u5,u7]
    ·rcases u13 with u13|u13
     ·linarith only[bad,hh0,hh1,hh2,u0,u11,u12,u13,u15,u17,u7]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,u0,u11,u12,u13,u15,u17,u21,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[hh5,u14,u21,u5]
       ·linarith only[bad,hh0,hh1,hh2,hh5,u0,u11,u13,u14,u15,u17,u3]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge ((K-r+w)/8) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh3,u10,u11,u12,u15,u17,u19,u21]
     ·linarith only[bad,hh0,hh3,u11,u12,u15,u17,u18,u21,u5]
    ·linarith only[hh1,u21]
 ·have qdiv:=div16 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-16*((K-r+w)/16) ∧ 0≤-(K-r+w-16*((K-r+w)/16)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-40)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u11,u17,u18,u21,u23,u4,u6]
    ·linarith only[bad,hh0,u0,u11,u17,u21,u23,u3,u4]
   ·rcases lt_or_ge ((K-r+w)/16) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u4,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u4,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u17,u21,u23,u4,u6,u7]
    ·linarith only[bad,hh0,u0,u17,u21,u23,u3,u4,u7]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u11,u13,u17,u4,u6,u7]
   ·rcases u21 with u21|u21
    ·linarith only[bad,hh0,u11,u13,u17,u21,u4,u7]
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh0,u0,u11,u13,u17,u20,u21,u3,u4]
     ·rcases lt_or_ge K (2) with hh4|hh4
      ·linarith only[hh4,u13,u20]
      ·linarith only[bad,hh0,hh4,u0,u11,u17,u21,u3,u4]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div16 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-16*((K-r+w)/16) ∧ 0≤-(K-r+w-16*((K-r+w)/16)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(-20)*e+(-12)*G+(3)*i+(-24)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/16) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u11,u12,u15,u17,u18,u21,u23,u5]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u21,u23,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/16) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u5,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/16) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/16) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div16 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-16*((K-r+w)/16) ∧ 0≤-(K-r+w-16*((K-r+w)/16)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((59)*K+(364)*r+(-423)*e+(-252)*G+(59)*i+(-512)*v+(152)*c+(42)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/16) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-21) with hh6|hh6
      ·rcases lt_or_ge ((K-r+w)/16) (2) with hh7|hh7
       ·linarith only[hh6,hh7,u15,u23]
       ·linarith only[bad,hh7,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh6,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,u14,u21,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/16) (0) with hh2|hh2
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
    ·rcases lt_or_ge ((K-r+w)/16) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/16) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·have qdiv:=div16 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-16*((K-r+w)/16) ∧ 0≤-(K-r+w-16*((K-r+w)/16)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(18)*r+(-21)*e+(-12)*G+(3)*i+(-26)*v+(10)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/16) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u11,u12,u15,u17,u18,u21,u23,u5]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u21,u23,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/16) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u5,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/16) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/16) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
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
  have bad : 0≤-1-((57)*K+(365)*r+(-422)*e+(-252)*G+(389)*i+(-511)*v+(153)*c+(42)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-42) with hh7|hh7
      ·rcases lt_or_ge ((K-r+w)/32) (2) with hh8|hh8
       ·linarith only[hh7,hh8,u15,u23]
       ·linarith only[bad,hh8,u0,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh7,u0,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,u14,u21,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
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
  have bad : 0≤-1-((15)*K+(96)*r+(-110)*e+(-66)*G+(101)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-42) with hh6|hh6
      ·rcases lt_or_ge ((K-r+w)/32) (2) with hh7|hh7
       ·linarith only[hh6,hh7,u15,u23]
       ·linarith only[bad,hh7,u0,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,u14,u21,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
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
  have bad : 0≤-1-((126)*K+(821)*r+(-946)*e+(-558)*G+(873)*i+(-1146)*v+(338)*c+(93)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/32) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-42) with hh7|hh7
      ·rcases lt_or_ge ((K-r+w)/32) (2) with hh8|hh8
       ·linarith only[hh7,hh8,u15,u23]
       ·linarith only[bad,hh8,u0,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh7,u0,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,u14,u21,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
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
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div64 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-64*((K-r+w)/64) ∧ 0≤-(K-r+w-64*((K-r+w)/64)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((20)*K+(131)*r+(-131)*e+(-90)*G+(141)*i+(-180)*v+(55)*c+(15)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u11,u12,u17,u18,u21,u23]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,u14,u21,u5]
     ·linarith only[bad,hh4,u0,u11,u14,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/64) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u0,u12,u13,u17,u23,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases u21 with u21|u21
   ·linarith only[bad,hh0,u0,u11,u12,u17,u21,u7]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
    ·linarith only[hh3,u14,u21,u5]
    ·linarith only[bad,hh0,hh3,u0,u11,u14,u17,u3,u7]
 ·have qdiv:=div64 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-64*((K-r+w)/64) ∧ 0≤-(K-r+w-64*((K-r+w)/64)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((35)*K+(228)*r+(-249)*e+(-156)*G+(219)*i+(-319)*v+(96)*c+(26)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/64) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh2,u0,u11,u12,u15,u17,u18,u21,u23,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/64) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u0,u12,u13,u17,u23,u5,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u0,u12,u17,u21,u23,u5,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/64) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21,u7]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/64) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·unfold fee65
  rw[if_neg (by omega : ¬0<G)]
  have qdiv:=div64 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-64*((K-r+w)/64) ∧ 0≤-(K-r+w-64*((K-r+w)/64)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(105)*r+(-105)*e+(-72)*G+(16)*i+(-152)*v+(44)*c+(12)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,u11,u12,u17,u18,u21,u23]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,u14,u21,u5]
     ·linarith only[bad,hh4,u0,u11,u14,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/64) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u17,u20,u23,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u23]
   ·rcases u13 with u13|u13
    ·linarith only[bad,hh0,u12,u13,u17,u23,u7]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,u12,u17,u21,u23,u7]
     ·rcases u20 with u20|u20
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
      ·linarith only[bad,hh0,u0,u13,u17,u20,u21,u23,u3,u5]
  ·rcases u21 with u21|u21
   ·linarith only[bad,hh0,u11,u12,u17,u21,u7]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
    ·linarith only[hh3,u14,u21,u5]
    ·linarith only[bad,hh0,hh3,u0,u11,u14,u17,u3,u7]
 ·have qdiv:=div64 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-64*((K-r+w)/64) ∧ 0≤-(K-r+w-64*((K-r+w)/64)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((23)*K+(149)*r+(-172)*e+(-102)*G+(23)*i+(-208)*v+(62)*c+(17)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/64) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-85) with hh6|hh6
      ·rcases lt_or_ge ((K-r+w)/64) (2) with hh7|hh7
       ·linarith only[hh6,hh7,u15,u23]
       ·linarith only[bad,hh7,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh6,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,u14,u21,u5]
      ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/64) (0) with hh2|hh2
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
    ·rcases lt_or_ge ((K-r+w)/64) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/64) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
 ·have qdiv:=div64 (by omega)
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-64*((K-r+w)/64) ∧ 0≤-(K-r+w-64*((K-r+w)/64)) := by clear * - qdiv;omega
  have u17 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u18 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤1-i-e := by clear * - hi he ei;omega
  have u20 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((50)*K+(324)*r+(-374)*e+(-222)*G+(50)*i+(-453)*v+(137)*c+(37)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/64) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases lt_or_ge L (-85) with hh3|hh3
     ·rcases lt_or_ge ((K-r+w)/64) (2) with hh4|hh4
      ·linarith only[hh3,hh4,u15,u23]
      ·rcases u21 with u21|u21
       ·linarith only[bad,hh4,u11,u12,u15,u17,u18,u21,u23,u5]
       ·linarith only[bad,hh4,u0,u11,u15,u17,u21,u23,u3,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh2,hh3,u11,u12,u15,u17,u18,u21,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,u14,u21,u5]
       ·linarith only[bad,hh2,hh6,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/64) (0) with hh2|hh2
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
    ·rcases lt_or_ge ((K-r+w)/64) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/64) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u3,u5]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end Batch68WallZero67

section Batch68WallNear67
set_option linter.all false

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
 refine ⟨fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-16 ∧ 0≤-(H-16) := by clear * - ht;omega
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
  have bad : 0≤-1-((2)*K+(8)*r+(-6)*e+(-6)*G+(12)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u17,u18,u23,u25,u28,u5,u9]
  ·rcases lt_or_ge ((r-e)/2) (4) with hh1|hh1
   ·rcases u29 with u29|u29|u29|u29
    ·rcases u21 with u21|u21
     ·linarith only[u21,u29]
     ·linarith only[bad,u0,u12,u18,u21,u23,u25,u28,u5,u9]
    ·linarith only[bad,hh1,u0,u11,u14,u17,u18,u23,u28,u29,u5,u9]
    ·linarith only[bad,hh1,u11,u14,u17,u18,u23,u28,u29,u3,u5,u9]
    ·rcases u13 with u13|u13
     ·rcases u21 with u21|u21
      ·linarith only[bad,u0,u11,u12,u13,u18,u21,u23,u25,u29]
      ·linarith only[bad,u0,u12,u13,u18,u21,u23,u25,u28,u9]
     ·rcases u21 with u21|u21
      ·linarith only[bad,u0,u11,u12,u13,u21,u23,u25,u29,u5]
      ·linarith only[bad,u0,u12,u13,u21,u23,u25,u28,u5,u9]
   ·rcases u13 with u13|u13
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh1,u0,u11,u13,u14,u16,u18,u21,u23,u24,u28]
     ·linarith only[bad,hh1,u0,u13,u14,u18,u21,u23,u24,u28,u9]
    ·rcases u27 with u27|u27
     ·rcases u21 with u21|u21
      ·linarith only[u21,u27]
      ·linarith only[bad,hh1,u0,u14,u18,u21,u23,u24,u28,u3,u9]
     ·rcases lt_or_ge w (5) with hh4|hh4
      ·rcases u21 with u21|u21
       ·linarith only[bad,hh1,hh4,u0,u11,u14,u16,u21,u23,u24,u27,u3]
       ·linarith only[bad,hh1,u0,u14,u18,u21,u23,u24,u28,u5,u9]
      ·rcases u21 with u21|u21
       ·linarith only[bad,hh4,u0,u11,u13,u16,u18,u21,u23,u27,u5]
       ·linarith only[bad,hh1,hh4,u0,u14,u18,u21,u23,u28,u5,u9]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(-6)*e+(-12)*G+(3)*i+(-25)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u12,u16,u17,u18,u23,u25,u28,u3,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u10,u11,u12,u18,u21,u23,u25,u29]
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
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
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
  have bad : 0≤-1-((10)*K+(62)*r+(-68)*e+(-42)*G+(10)*i+(-144)*v+(27)*c+(7)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u16,u17,u18,u23,u24,u25,u28,u3,u5]
  ·rcases lt_or_ge L (63) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u23,u24,u28,u3,u5]
   ·rcases u13 with u13|u13
    ·rcases u29 with u29|u29|u29|u29
     ·rcases u21 with u21|u21
      ·linarith only[u21,u29]
      ·linarith only[bad,u12,u13,u16,u18,u21,u23,u28,u3,u5]
     ·linarith only[bad,hh1,u11,u13,u16,u17,u18,u23,u29,u3,u5]
     ·linarith only[bad,u11,u13,u16,u17,u18,u23,u28,u29,u3,u5]
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,hh5,u11,u18,u21,u23,u25,u29]
       ·rcases lt_or_ge K (1) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u12,u18,u2,u23]
         ·rcases lt_or_ge K (0) with hh8|hh8
          ·linarith only[hh8,u1,u12,u18,u2,u22,u23]
          ·linarith only[bad,hh7,hh8,u11,u12,u13,u21,u29,u5]
        ·linarith only[bad,hh6,u0,u11,u12,u13,u21,u29,u5]
      ·linarith only[bad,u12,u13,u16,u18,u21,u23,u28,u3,u5]
    ·rcases lt_or_ge L (92) with hh4|hh4
     ·rcases u29 with u29|u29|u29|u29
      ·rcases u21 with u21|u21
       ·linarith only[u21,u29]
       ·linarith only[bad,hh4,u16,u18,u21,u23,u24,u28,u3,u5]
      ·linarith only[bad,hh1,u11,u16,u17,u18,u23,u24,u29,u3,u5]
      ·rcases lt_or_ge K (12) with hh7|hh7
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge ((r-e)/2) (8) with hh9|hh9
         ·linarith only[hh8,hh9,u14,u16,u17,u29,u5]
         ·rcases u21 with u21|u21
          ·linarith only[bad,hh1,hh9,u11,u14,u16,u18,u21,u23,u24,u5]
          ·linarith only[bad,hh1,hh7,u16,u18,u21,u23,u29,u3,u5]
        ·linarith only[bad,hh8,u11,u13,u16,u17,u23,u28,u29,u3,u5]
       ·linarith only[bad,hh7,u0,u11,u16,u17,u28,u29,u3,u5]
      ·linarith only[hh4,u16,u29]
     ·rcases u29 with u29|u29|u29|u29
      ·rcases u21 with u21|u21
       ·linarith only[u21,u29]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[bad,hh7,u13,u14,u16,u21,u23,u25,u28,u3,u5]
        ·linarith only[bad,hh7,u14,u16,u18,u21,u23,u24,u28,u3,u5]
      ·linarith only[bad,hh4,u11,u16,u17,u18,u23,u24,u29,u3,u5]
      ·linarith only[bad,hh4,u11,u16,u17,u18,u23,u24,u29,u3,u5]
      ·rcases u21 with u21|u21
       ·rcases lt_or_ge K (2) with hh7|hh7
        ·linarith only[hh7,u13,u23]
        ·rcases lt_or_ge v (1) with hh8|hh8
         ·linarith only[bad,hh7,hh8,u0,u11,u12,u21,u29,u5]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[hh8,hh9,u14,u25,u5]
          ·rcases lt_or_ge K (3) with hh10|hh10
           ·linarith only[hh10,hh8,hh9,u13,u14,u23,u24]
           ·linarith only[bad,hh10,hh9,u0,u11,u14,u21,u24,u29,u5]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[bad,hh7,u13,u14,u16,u21,u23,u25,u28,u3,u5]
        ·linarith only[bad,hh7,u14,u16,u18,u21,u23,u24,u28,u3,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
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
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-40)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u16,u17,u18,u23,u24,u25,u28,u3,u5]
  ·rcases u13 with u13|u13
   ·rcases u29 with u29|u29|u29|u29
    ·rcases u21 with u21|u21
     ·linarith only[u21,u29]
     ·linarith only[bad,u16,u18,u21,u22,u23,u24,u25,u28,u3]
    ·linarith only[bad,u11,u13,u16,u17,u18,u23,u24,u28,u29,u3]
    ·linarith only[bad,u11,u13,u16,u17,u18,u22,u23,u28,u29,u3]
    ·rcases u21 with u21|u21
     ·linarith only[bad,u10,u11,u21,u23,u24,u25,u29]
     ·linarith only[bad,u16,u18,u21,u22,u23,u24,u25,u28,u3]
   ·rcases u29 with u29|u29|u29|u29
    ·rcases u21 with u21|u21
     ·linarith only[u21,u29]
     ·linarith only[bad,u13,u16,u18,u21,u23,u24,u25,u28,u3]
    ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
    ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
    ·rcases u21 with u21|u21
     ·linarith only[bad,u0,u11,u13,u21,u23,u24,u25,u29]
     ·linarith only[bad,u13,u16,u18,u21,u23,u24,u25,u28,u3]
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
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-24)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u10,u11,u16,u17,u18,u22,u23,u25,u28,u3]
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
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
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
  have bad : 0≤-1-((59)*K+(364)*r+(-42)*e+(-252)*G+(59)*i+(-512)*v+(152)*c+(42)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u10,u11,u12,u16,u17,u18,u23,u25,u28,u3]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge G (151) with hh4|hh4
      ·linarith only[bad,hh4,u12,u13,u16,u18,u21,u22,u23,u25,u28]
      ·rcases lt_or_ge c (102) with hh5|hh5
       ·linarith only[hh4,hh5,u16,u21]
       ·rcases lt_or_ge G (153) with hh6|hh6
        ·linarith only[bad,hh5,hh6,u12,u13,u16,u18,u22,u23,u25,u28]
        ·rcases lt_or_ge c (103) with hh7|hh7
         ·linarith only[hh6,hh7,u16,u21]
         ·rcases lt_or_ge L (554) with hh8|hh8
          ·linarith only[bad,hh7,hh8,u12,u13,u16,u18,u22,u23,u25,u28]
          ·rcases lt_or_ge G (155) with hh9|hh9
           ·linarith only[bad,hh7,hh8,hh9,u10,u12,u23,u25,u6]
           ·rcases lt_or_ge c (104) with hh10|hh10
            ·linarith only[hh10,hh9,u21]
            ·linarith only[bad,hh10,u12,u13,u16,u18,u21,u22,u23,u25,u28]
     ·linarith only[bad,u12,u13,u16,u21,u23,u25,u28,u3]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u10,u11,u12,u21,u23,u25,u29,u6]
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge G (151) with hh4|hh4
      ·linarith only[bad,hh4,u12,u13,u16,u18,u21,u22,u23,u25,u28]
      ·rcases lt_or_ge c (102) with hh5|hh5
       ·linarith only[hh4,hh5,u16,u21]
       ·rcases lt_or_ge G (153) with hh6|hh6
        ·linarith only[bad,hh5,hh6,u12,u13,u16,u18,u22,u23,u25,u28]
        ·rcases lt_or_ge c (103) with hh7|hh7
         ·linarith only[hh6,hh7,u16,u21]
         ·rcases lt_or_ge L (554) with hh8|hh8
          ·linarith only[bad,hh7,hh8,u12,u13,u16,u18,u22,u23,u25,u28]
          ·rcases lt_or_ge G (155) with hh9|hh9
           ·linarith only[bad,hh7,hh8,hh9,u10,u12,u23,u25,u6]
           ·rcases lt_or_ge c (104) with hh10|hh10
            ·linarith only[hh10,hh9,u21]
            ·linarith only[bad,hh10,u12,u13,u16,u18,u21,u22,u23,u25,u28]
     ·linarith only[bad,u12,u13,u16,u21,u23,u25,u28,u3]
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
  have bad : 0≤-1-((3)*K+(18)*r+(-21)*e+(-12)*G+(3)*i+(-26)*v+(10)*c+(2)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((57)*K+(365)*r+(84)*e+(-252)*G+(389)*i+(-511)*v+(153)*c+(42)*L) := by clear * - bad65;omega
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
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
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
  have bad : 0≤-1-((15)*K+(96)*r+(-19)*e+(-66)*G+(101)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u10,u12,u16,u18,u21,u23,u25,u28]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u10,u11,u12,u21,u23,u25,u29,u6]
    ·linarith only[bad,u0,u10,u12,u16,u18,u21,u23,u25,u28]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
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
  have bad : 0≤-1-((126)*K+(821)*r+(-946)*e+(-558)*G+(873)*i+(-1146)*v+(338)*c+(93)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u12,u16,u17,u18,u23,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·rcases lt_or_ge K (1) with hh17|hh17
     ·linarith only[bad,hh17,u12,u16,u18,u21,u23,u28,u3,u5]
     ·rcases u13 with u13|u13
      ·rcases lt_or_ge c (205) with hh19|hh19
       ·linarith only[bad,hh17,hh19,u0,u12,u13,u16,u21,u28,u5]
       ·linarith only[bad,hh17,hh19,u0,u12,u13,u16,u21,u28,u5]
      ·rcases lt_or_ge K (2) with hh19|hh19
       ·linarith only[hh19,u13,u23]
       ·rcases lt_or_ge v (1) with hh20|hh20
        ·linarith only[bad,hh19,hh20,u0,u12,u16,u21,u28,u5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
         ·linarith only[hh20,hh21,u14,u25,u5]
         ·linarith only[bad,hh21,u0,u14,u16,u18,u21,u23,u28,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u18,u21,u23,u25,u29]
     ·rcases lt_or_ge K (1) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u12,u18,u2,u21,u23,u29]
      ·rcases u13 with u13|u13
       ·linarith only[bad,hh4,u0,u11,u12,u13,u21,u29,u5]
       ·rcases lt_or_ge K (2) with hh6|hh6
        ·linarith only[hh6,u13,u23]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u11,u12,u21,u29,u5]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[hh7,hh8,u14,u25,u5]
          ·linarith only[bad,hh8,u0,u11,u14,u18,u21,u23,u24,u29,u5]
    ·rcases lt_or_ge K (1) with hh17|hh17
     ·linarith only[bad,hh17,u12,u16,u18,u21,u23,u28,u3,u5]
     ·rcases u13 with u13|u13
      ·rcases lt_or_ge c (205) with hh19|hh19
       ·linarith only[bad,hh17,hh19,u0,u12,u13,u16,u21,u28,u5]
       ·linarith only[bad,hh17,hh19,u0,u12,u13,u16,u21,u28,u5]
      ·rcases lt_or_ge K (2) with hh19|hh19
       ·linarith only[hh19,u13,u23]
       ·rcases lt_or_ge v (1) with hh20|hh20
        ·linarith only[bad,hh19,hh20,u0,u12,u16,u21,u28,u5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
         ·linarith only[hh20,hh21,u14,u25,u5]
         ·linarith only[bad,hh21,u0,u14,u16,u18,u21,u23,u28,u3,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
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
  have bad : 0≤-1-((20)*K+(131)*r+(-30)*e+(-90)*G+(141)*i+(-180)*v+(55)*c+(15)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u12,u16,u17,u18,u23,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u10,u12,u16,u18,u21,u23,u25,u28]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u10,u11,u12,u21,u23,u25,u29,u6]
    ·linarith only[bad,u0,u10,u12,u16,u18,u21,u23,u25,u28]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((35)*K+(228)*r+(-249)*e+(-156)*G+(219)*i+(-319)*v+(96)*c+(26)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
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
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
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
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - pos;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(105)*r+(-15)*e+(-72)*G+(16)*i+(-152)*v+(44)*c+(12)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u10,u11,u12,u16,u17,u18,u23,u25,u28,u3]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u10,u12,u16,u21,u22,u23,u25,u28,u3]
   ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u10,u11,u12,u21,u23,u25,u29,u6]
    ·linarith only[bad,u10,u12,u16,u21,u22,u23,u25,u28,u3]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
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
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((23)*K+(149)*r+(-172)*e+(-102)*G+(23)*i+(-208)*v+(62)*c+(17)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((50)*K+(324)*r+(-374)*e+(-222)*G+(50)*i+(-453)*v+(137)*c+(37)*L) := by clear * - bad65;omega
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
end Batch68WallNear67

section Batch68WallPrice64
set_option linter.all false

section UnitWallFar67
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
 refine ⟨fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  have u21 : 0≤w+r-2*G ∨ 0≤r+i-2*G := by clear * - hh;omega
  by_contra! bad65
  have bad : 0≤-1-((2)*K+(8)*r+(-6)*e+(-6)*G+(12)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases u21 with u21|u21
  ·linarith only[bad,u0,u11,u17,u18,u19,u20,u21,u3,u5,u9]
  ·linarith only[bad,u0,u11,u17,u19,u21,u3,u5,u7,u9]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(-6)*e+(-12)*G+(3)*i+(-25)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((10)*K+(62)*r+(-68)*e+(-42)*G+(10)*i+(-144)*v+(27)*c+(7)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-40)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u4,u7]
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
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-24)*v+(8)*c+(2)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((59)*K+(364)*r+(-42)*e+(-252)*G+(59)*i+(-512)*v+(152)*c+(42)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((3)*K+(18)*r+(-21)*e+(-12)*G+(3)*i+(-26)*v+(10)*c+(2)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((57)*K+(365)*r+(84)*e+(-252)*G+(389)*i+(-511)*v+(153)*c+(42)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u4,u7]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-128 ∧ 0≤-(H-128) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((15)*K+(96)*r+(-19)*e+(-66)*G+(101)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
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
  have bad : 0≤-1-((126)*K+(821)*r+(-946)*e+(-558)*G+(873)*i+(-1146)*v+(338)*c+(93)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-256 ∧ 0≤-(H-256) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((20)*K+(131)*r+(-30)*e+(-90)*G+(141)*i+(-180)*v+(55)*c+(15)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((35)*K+(228)*r+(-249)*e+(-156)*G+(219)*i+(-319)*v+(96)*c+(26)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-512 ∧ 0≤-(H-512) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((16)*K+(105)*r+(-15)*e+(-72)*G+(16)*i+(-152)*v+(44)*c+(12)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((23)*K+(149)*r+(-172)*e+(-102)*G+(23)*i+(-208)*v+(62)*c+(17)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((50)*K+(324)*r+(-374)*e+(-222)*G+(50)*i+(-453)*v+(137)*c+(37)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitWallFar67

section UnitWallPrice64
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.main65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (sz:sizes65 H) (hd:16∣H) (div256:1024≤H → 256∣H)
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
 refine ⟨fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-16 ∧ 0≤-(H-16) := by clear * - ht;omega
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
  have bad : 0≤-1-((2)*K+(8)*r+(-6)*e+(-6)*G+(12)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u1,u17,u2,u24,u25,u8,u9]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u0,u18,u19,u21,u24,u25,u26,u28,u5,u9]
   ·linarith only[bad,u11,u17,u18,u19,u2,u23,u24,u27,u5,u8,u9]
   ·linarith only[bad,u0,u11,u17,u18,u24,u27,u28,u5,u8,u9]
   ·rcases lt_or_ge w (21) with hh2|hh2
    ·linarith only[bad,hh2,u0,u11,u17,u19,u24,u27,u28,u3,u5,u9]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge ((r-e)/2) (6) with hh5|hh5
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·linarith only[hh2,hh5,hh6,u14,u16,u18,u2,u21,u27,u5]
       ·linarith only[bad,hh0,hh6,u11,u16,u18,u19,u21,u27,u3,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u16,u18,u19,u21,u27,u5]
     ·linarith only[bad,u0,u18,u19,u21,u24,u25,u26,u28,u5,u9]
   ·linarith only[bad,hh0,u0,u11,u16,u19,u24,u25,u26,u27,u28,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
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
  have bad : 0≤-1-((3)*K+(17)*r+(-6)*e+(-12)*G+(3)*i+(-25)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge r (23) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (11) with hh2|hh2
    ·linarith only[hh2,u1,u14,u16,u17,u18,u2,u24,u27,u5,u8]
    ·linarith only[hh1,hh2,u14,u16,u17,u18,u2,u22,u24,u27,u8]
   ·rcases u21 with u21|u21
    ·rcases u13 with u13|u13
     ·linarith only[bad,hh1,u11,u13,u16,u18,u19,u21,u27,u5]
     ·rcases lt_or_ge ((r-e)/2) (12) with hh4|hh4
      ·linarith only[hh4,u13,u14,u16,u17,u24,u27,u5]
      ·linarith only[bad,hh4,u11,u14,u16,u18,u19,u21,u24,u27,u28,u3,u4]
    ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-32 ∧ 0≤-(H-32) := by clear * - ht;omega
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
  have bad : 0≤-1-((10)*K+(62)*r+(-68)*e+(-42)*G+(10)*i+(-144)*v+(27)*c+(7)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u16,u18,u19,u21,u24,u25,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u18,u19,u24,u27,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u18,u24,u27,u28,u3,u5]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh1|hh1
   ·linarith only[hh1,u1,u14,u16,u17,u18,u2,u24,u27,u5,u8]
   ·rcases lt_or_ge K (21) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u1,u11,u14,u16,u18,u19,u22,u27,u3]
    ·rcases lt_or_ge r (23) with hh3|hh3
     ·linarith only[hh2,hh3,u16,u17,u24,u27,u8]
     ·rcases u13 with u13|u13
      ·rcases u21 with u21|u21
       ·linarith only[bad,hh3,u11,u13,u16,u18,u19,u21,u27,u5]
       ·linarith only[bad,u16,u19,u21,u24,u25,u27,u28,u3,u5]
      ·rcases lt_or_ge K (23) with hh5|hh5
       ·linarith only[hh5,u13,u16,u17,u24,u27]
       ·rcases lt_or_ge ((r-e)/2) (12) with hh6|hh6
        ·linarith only[hh5,hh6,u13,u14,u16,u17,u24,u27,u5]
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh5,hh6,u0,u11,u13,u14,u16,u19,u21,u24,u27,u28]
         ·linarith only[bad,u16,u19,u21,u24,u25,u27,u28,u3,u5]
  ·linarith only[bad,u11,u16,u17,u19,u24,u25,u27,u28,u3,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤e-i := by clear * - hi he ei;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-40)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u16,u18,u19,u21,u24,u25,u28,u3,u4]
  ·linarith only[bad,u11,u16,u17,u18,u19,u22,u23,u24,u27,u28,u3]
  ·linarith only[bad,u11,u16,u17,u18,u24,u27,u28,u3,u4]
  ·rcases lt_or_ge r (45) with hh2|hh2
   ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
   ·rcases lt_or_ge ((r-e)/2) (23) with hh3|hh3
    ·rcases lt_or_ge K (42) with hh4|hh4
     ·rcases lt_or_ge i (1) with hh5|hh5
      ·linarith only[bad,hh2,hh3,hh4,hh5,u11,u14,u17,u18,u19,u2,u27]
      ·rcases u21 with u21|u21
       ·rcases lt_or_ge w (85) with hh7|hh7
        ·linarith only[bad,hh2,hh5,hh7,u11,u16,u19,u21,u22,u27,u3]
        ·linarith only[bad,hh7,u1,u11,u16,u18,u19,u21,u22,u27]
       ·linarith only[bad,hh4,u16,u19,u21,u22,u24,u25,u27,u28,u3]
     ·linarith only[bad,hh3,hh4,u0,u11,u14,u16,u17,u19,u24,u27,u28,u5]
    ·rcases u13 with u13|u13
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh3,u11,u13,u14,u16,u18,u19,u21,u27,u4]
      ·linarith only[bad,u13,u16,u19,u21,u22,u24,u25,u27,u28,u4]
     ·rcases lt_or_ge K (44) with hh6|hh6
      ·linarith only[hh6,u13,u16,u17,u24,u27]
      ·rcases lt_or_ge r (47) with hh7|hh7
       ·linarith only[hh6,hh7,u13,u16,u17,u24,u27]
       ·rcases lt_or_ge ((r-e)/2) (24) with hh9|hh9
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh7,hh9,u0,u11,u13,u14,u16,u19,u21,u24,u27,u28]
         ·linarith only[bad,u16,u19,u21,u24,u25,u27,u28,u3,u4]
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh9,u0,u11,u13,u14,u16,u19,u21,u24,u27,u28,u4]
         ·linarith only[bad,u16,u19,u21,u24,u25,u27,u28,u3,u4]
  ·linarith only[bad,u11,u16,u17,u19,u24,u25,u27,u28,u3,u4]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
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
  have bad : 0≤-1-((3)*K+(17)*r+(5)*e+(-12)*G+(3)*i+(-24)*v+(8)*c+(2)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u1,u10,u16,u18,u19,u21,u22,u24,u25,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u22,u24,u27,u28,u8]
   ·linarith only[bad,hh0,u1,u11,u18,u22,u24,u27,u28,u3]
   ·rcases lt_or_ge r (45) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases lt_or_ge ((r-e)/2) (23) with hh3|hh3
     ·rcases lt_or_ge K (42) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh2,hh4,hh5,u16,u17,u18,u2,u27]
       ·rcases u21 with u21|u21
        ·rcases lt_or_ge w (85) with hh7|hh7
         ·linarith only[bad,hh2,hh5,hh7,u11,u16,u19,u21,u22,u27,u3]
         ·linarith only[bad,hh7,u1,u11,u16,u18,u19,u2,u21,u22,u27]
        ·linarith only[bad,hh2,u10,u16,u19,u21,u22,u24,u25,u27,u8]
      ·linarith only[bad,hh3,hh4,u0,u11,u14,u16,u17,u19,u24,u27,u28,u5]
     ·rcases lt_or_ge w (83) with hh4|hh4
      ·linarith only[bad,hh4,u0,u11,u16,u17,u19,u24,u27,u28,u3,u4]
      ·rcases lt_or_ge K (43) with hh5|hh5
       ·linarith only[bad,hh3,hh5,u11,u14,u16,u18,u19,u2,u22,u27,u4]
       ·rcases u13 with u13|u13
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh3,hh5,u0,u11,u13,u14,u16,u19,u21,u4]
         ·linarith only[bad,hh2,u10,u16,u19,u21,u22,u24,u25,u27,u8]
        ·rcases u21 with u21|u21
         ·linarith only[hh4,u13,u16,u21,u24,u27]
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
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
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
  have bad : 0≤-1-((59)*K+(364)*r+(-42)*e+(-252)*G+(59)*i+(-512)*v+(152)*c+(42)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u1,u10,u16,u18,u19,u21,u24,u25,u5,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·linarith only[bad,hh0,u1,u11,u18,u24,u27,u28,u3,u5]
   ·rcases lt_or_ge r (45) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge K (41) with hh4|hh4
      ·linarith only[bad,hh2,hh4,u1,u11,u17,u18,u19,u2,u27,u5]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases u21 with u21|u21
        ·rcases lt_or_ge K (42) with hh7|hh7
         ·linarith only[bad,hh2,hh5,hh7,u11,u17,u18,u19,u2,u27,u5]
         ·linarith only[bad,hh7,u0,u11,u13,u16,u19,u21,u24,u27,u28,u5]
        ·linarith only[bad,hh5,u16,u19,u21,u24,u25,u26,u27,u5,u8]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh2,hh4,hh5,u11,u13,u16,u19,u21,u5]
        ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
     ·linarith only[bad,u11,u13,u16,u17,u18,u19,u24,u27,u28,u3,u5]
   ·linarith only[bad,hh0,u1,u11,u16,u19,u24,u25,u27,u28,u5,u8]
 ·have u1 : 0≤1-i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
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
  have bad : 0≤-1-((3)*K+(18)*r+(-21)*e+(-12)*G+(3)*i+(-26)*v+(10)*c+(2)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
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
  have bad : 0≤-1-((57)*K+(365)*r+(84)*e+(-252)*G+(389)*i+(-511)*v+(153)*c+(42)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u4,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u19,u23,u24,u27,u4,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u4,u8]
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u2,u22,u24,u27,u8]
   ·rcases lt_or_ge K (84) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u11,u16,u18,u19,u2,u22,u24,u27,u8]
    ·rcases lt_or_ge r (91) with hh3|hh3
     ·linarith only[bad,hh2,hh3,u0,u11,u16,u17,u19,u24,u27,u28,u4]
     ·rcases lt_or_ge K (85) with hh5|hh5
      ·linarith only[bad,hh3,hh5,u11,u16,u18,u19,u2,u22,u24,u27,u8]
      ·rcases lt_or_ge ((r-e)/2) (46) with hh6|hh6
       ·linarith only[bad,hh3,hh5,hh6,u0,u11,u14,u16,u18,u19,u24,u27,u28]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh6,u0,u11,u14,u16,u18,u19,u21,u27,u3,u4]
        ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u27,u4,u8]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u4,u8]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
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
  have bad : 0≤-1-((15)*K+(96)*r+(-19)*e+(-66)*G+(101)*i+(-135)*v+(40)*c+(11)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
  ·linarith only[bad,u11,u16,u17,u18,u19,u23,u24,u27,u28,u5,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·rcases u21 with u21|u21
    ·rcases u13 with u13|u13
     ·linarith only[bad,hh1,u0,u11,u13,u16,u18,u19,u21,u27,u5]
     ·linarith only[bad,u0,u11,u13,u16,u17,u18,u19,u24,u27,u28,u5]
    ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u28,u5]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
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
  have bad : 0≤-1-((126)*K+(821)*r+(-946)*e+(-558)*G+(873)*i+(-1146)*v+(338)*c+(93)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u18,u19,u23,u24,u27,u5,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge K (83) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u2,u24,u27,u5,u8]
   ·rcases lt_or_ge r (90) with hh2|hh2
    ·linarith only[hh1,hh2,u16,u17,u24,u27,u8]
    ·rcases u13 with u13|u13
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh2,u0,u11,u13,u16,u18,u19,u21,u27,u5]
      ·linarith only[bad,u0,u16,u18,u19,u21,u24,u26,u27,u28,u5]
     ·linarith only[bad,u0,u11,u13,u16,u17,u18,u19,u24,u27,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u28,u5]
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
  have bad : 0≤-1-((20)*K+(131)*r+(-30)*e+(-90)*G+(141)*i+(-180)*v+(55)*c+(15)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (171) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u19,u23,u24,u27,u5,u8]
   ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
   ·rcases lt_or_ge w (333) with hh2|hh2
    ·linarith only[bad,hh2,u0,u11,u16,u17,u19,u24,u27,u28,u3,u5]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge K (167) with hh4|hh4
      ·rcases lt_or_ge r (179) with hh5|hh5
       ·linarith only[hh5,u1,u16,u17,u18,u2,u24,u27,u8]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[hh2,hh4,hh6,u18,u2]
        ·rcases lt_or_ge K (166) with hh7|hh7
         ·linarith only[bad,hh5,hh7,u1,u11,u17,u18,u19,u2,u27,u5]
         ·linarith only[bad,hh6,hh7,u11,u16,u19,u21,u24,u27,u28,u3,u5]
      ·rcases u13 with u13|u13
       ·linarith only[bad,hh2,hh4,u0,u11,u13,u16,u19,u21,u27,u5]
       ·linarith only[hh2,u13,u16,u21,u24,u27]
     ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,hh0,u0,u11,u17,u19,u24,u25,u26,u27,u28,u5]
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
  have bad : 0≤-1-((35)*K+(228)*r+(-249)*e+(-156)*G+(219)*i+(-319)*v+(96)*c+(26)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (171) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,u11,u16,u17,u18,u19,u23,u24,u27,u28,u5,u8]
   ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
   ·rcases lt_or_ge w (333) with hh3|hh3
    ·linarith only[bad,hh3,u0,u11,u16,u17,u19,u24,u27,u28,u3,u5]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge i (1) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (90) with hh6|hh6
       ·linarith only[hh3,hh5,hh6,u14,u16,u18,u2,u21,u27,u5]
       ·linarith only[bad,hh3,hh5,hh6,u11,u14,u16,u18,u19,u21,u27,u5]
      ·rcases lt_or_ge w (334) with hh6|hh6
       ·linarith only[bad,hh5,hh6,u11,u16,u17,u19,u24,u27,u28,u3,u5]
       ·linarith only[bad,hh6,u1,u11,u16,u18,u19,u2,u21,u27,u5]
     ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
   ·linarith only[bad,hh0,u0,u11,u17,u19,u24,u25,u26,u27,u28,u5]
 ·unfold fee65
  rw[if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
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
  have bad : 0≤-1-((16)*K+(105)*r+(-15)*e+(-72)*G+(16)*i+(-152)*v+(44)*c+(12)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u10,u16,u18,u19,u21,u24,u25,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge r (359) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (179) with hh2|hh2
    ·linarith only[hh2,u1,u14,u16,u17,u18,u2,u24,u27,u5,u8]
    ·linarith only[hh1,hh2,u14,u16,u17,u18,u2,u22,u24,u27,u8]
   ·rcases u13 with u13|u13
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh1,u11,u13,u16,u18,u19,u21,u27,u5]
     ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
    ·rcases lt_or_ge K (335) with hh3|hh3
     ·linarith only[hh3,u13,u16,u17,u24,u27]
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge ((r-e)/2) (180) with hh5|hh5
       ·linarith only[hh3,hh5,u13,u14,u16,u17,u24,u27,u5]
       ·linarith only[bad,hh3,hh5,u0,u11,u13,u14,u16,u19,u21,u24,u27,u28]
      ·linarith only[bad,u13,u16,u19,u21,u24,u25,u28,u3,u5]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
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
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((23)*K+(149)*r+(-172)*e+(-102)*G+(23)*i+(-208)*v+(62)*c+(17)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u3,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge K (332) with hh1|hh1
   ·linarith only[hh1,u1,u16,u17,u18,u2,u24,u27,u8]
   ·rcases lt_or_ge ((r-e)/2) (179) with hh2|hh2
    ·linarith only[hh1,hh2,u14,u16,u17,u24,u27,u5,u8]
    ·rcases u21 with u21|u21
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u14,u16,u18,u19,u21,u27,u5]
      ·rcases lt_or_ge K (335) with hh5|hh5
       ·linarith only[hh5,u13,u16,u17,u24,u27]
       ·linarith only[bad,hh5,u0,u11,u13,u16,u19,u21,u24,u27,u28,u5]
     ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
  ·linarith only[bad,u1,u11,u16,u17,u19,u24,u25,u26,u27,u5,u8]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u16 : 0≤H-1024 := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - casesG hH;omega
  have u18 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u19 : 0≤L+H := by clear * - l0;omega
  have u20 : 0≤H-256*(H/256) ∧ 0≤-(H-256*(H/256)) := by clear * - div256 ht;omega
  have u21 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((50)*K+(324)*r+(-374)*e+(-222)*G+(50)*i+(-453)*v+(137)*c+(37)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (683) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·linarith only[bad,hh0,u1,u11,u18,u24,u27,u28,u3,u5]
   ·rcases lt_or_ge r (717) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases lt_or_ge w (1332) with hh3|hh3
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,hh3,u0,u11,u13,u17,u19,u24,u27,u28,u5]
      ·linarith only[bad,u11,u13,u16,u17,u18,u19,u24,u27,u28,u3,u5]
     ·rcases lt_or_ge K (665) with hh4|hh4
      ·linarith only[hh2,hh4,u1,u16,u17,u18,u2,u27]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge r (718) with hh6|hh6
        ·linarith only[hh3,hh5,hh6,u18,u2,u24,u27,u8]
        ·rcases u13 with u13|u13
         ·rcases u21 with u21|u21
          ·rcases lt_or_ge ((r-e)/2) (359) with hh9|hh9
           ·linarith only[hh6,hh9,u14,u5]
           ·rcases lt_or_ge G (1027) with hh10|hh10
            ·linarith only[bad,hh10,hh9,u11,u13,u14,u17,u18,u19,u27,u5]
            ·rcases lt_or_ge (H/256) (5) with hh11|hh11
             ·linarith only[hh10,hh11,u20,u21]
             ·linarith only[bad,hh11,hh5,u11,u17,u18,u19,u20,u24,u27,u28,u5,u8]
          ·linarith only[bad,hh5,u16,u19,u21,u24,u25,u26,u27,u5,u8]
         ·linarith only[bad,hh3,u11,u13,u17,u18,u19,u24,u27,u28,u3,u5]
       ·rcases u21 with u21|u21
        ·rcases lt_or_ge G (1025) with hh7|hh7
         ·linarith only[bad,hh2,hh4,hh5,hh7,u11,u17,u19,u3,u5]
         ·rcases lt_or_ge ((K-r+w)/4) (321) with hh8|hh8
          ·linarith only[hh7,hh8,u15,u27]
          ·rcases lt_or_ge G (1028) with hh9|hh9
           ·linarith only[hh8,hh9,u15,u27]
           ·rcases lt_or_ge ((K-r+w)/4) (322) with hh10|hh10
            ·linarith only[hh10,hh9,u15,u27]
            ·rcases lt_or_ge G (1031) with hh11|hh11
             ·linarith only[hh10,hh11,u15,u27]
             ·rcases lt_or_ge ((K-r+w)/4) (323) with hh12|hh12
              ·linarith only[hh11,hh12,u15,u27]
              ·rcases lt_or_ge G (1034) with hh13|hh13
               ·linarith only[hh12,hh13,u15,u27]
               ·rcases lt_or_ge ((K-r+w)/4) (324) with hh14|hh14
                ·linarith only[hh13,hh14,u15,u27]
                ·rcases lt_or_ge G (1037) with hh15|hh15
                 ·linarith only[hh14,hh15,u15,u27]
                 ·rcases lt_or_ge ((K-r+w)/4) (325) with hh16|hh16
                  ·linarith only[hh15,hh16,u15,u27]
                  ·rcases lt_or_ge (H/256) (5) with hh17|hh17
                   ·linarith only[hh16,hh17,u15,u20,u21,u27]
                   ·rcases lt_or_ge r (896) with hh18|hh18
                    ·linarith only[hh17,hh18,u1,u17,u18,u2,u20,u24,u27,u8]
                    ·rcases lt_or_ge ((r-e)/2) (448) with hh19|hh19
                     ·linarith only[hh18,hh19,u14,u5]
                     ·rcases lt_or_ge G (1282) with hh20|hh20
                      ·linarith only[bad,hh19,hh20,hh5,u11,u14,u17,u18,u19,u27,u3,u5]
                      ·rcases lt_or_ge ((K-r+w)/4) (401) with hh21|hh21
                       ·linarith only[hh20,hh21,u15,u27]
                       ·rcases lt_or_ge G (1284) with hh22|hh22
                        ·linarith only[hh21,hh22,u15,u27]
                        ·rcases lt_or_ge ((K-r+w)/4) (402) with hh23|hh23
                         ·linarith only[hh22,hh23,u15,u27]
                         ·rcases lt_or_ge G (1287) with hh24|hh24
                          ·linarith only[hh23,hh24,u15,u27]
                          ·rcases lt_or_ge ((K-r+w)/4) (403) with hh25|hh25
                           ·linarith only[hh24,hh25,u15,u27]
                           ·rcases lt_or_ge G (1290) with hh26|hh26
                            ·linarith only[hh25,hh26,u15,u27]
                            ·rcases lt_or_ge ((K-r+w)/4) (404) with hh27|hh27
                             ·linarith only[hh26,hh27,u15,u27]
                             ·rcases lt_or_ge G (1293) with hh28|hh28
                              ·linarith only[hh27,hh28,u15,u27]
                              ·rcases lt_or_ge ((K-r+w)/4) (405) with hh29|hh29
                               ·linarith only[hh28,hh29,u15,u27]
                               ·rcases lt_or_ge (H/256) (6) with hh30|hh30
                                ·linarith only[hh29,hh30,u15,u20,u21,u27]
                                ·rcases lt_or_ge r (1075) with hh31|hh31
                                 ·linarith only[hh30,hh31,u1,u17,u18,u2,u20,u24,u27,u8]
                                 ·rcases lt_or_ge K (998) with hh32|hh32
                                  ·linarith only[bad,hh31,hh32,u1,u11,u17,u18,u19,u2,u27,u5]
                                  ·rcases lt_or_ge G (1537) with hh33|hh33
                                   ·linarith only[bad,hh32,hh33,hh5,u11,u17,u19,u24,u27,u28,u3,u5]
                                   ·rcases lt_or_ge ((K-r+w)/4) (481) with hh34|hh34
                                    ·linarith only[hh33,hh34,u15,u27]
                                    ·rcases lt_or_ge G (1540) with hh35|hh35
                                     ·linarith only[hh34,hh35,u15,u27]
                                     ·rcases lt_or_ge ((K-r+w)/4) (482) with hh36|hh36
                                      ·linarith only[hh35,hh36,u15,u27]
                                      ·rcases lt_or_ge G (1543) with hh37|hh37
                                       ·linarith only[hh36,hh37,u15,u27]
                                       ·rcases lt_or_ge ((K-r+w)/4) (483) with hh38|hh38
                                        ·linarith only[hh37,hh38,u15,u27]
                                        ·rcases lt_or_ge G (1546) with hh39|hh39
                                         ·linarith only[hh38,hh39,u15,u27]
                                         ·rcases lt_or_ge ((K-r+w)/4) (484) with hh40|hh40
                                          ·linarith only[hh39,hh40,u15,u27]
                                          ·rcases lt_or_ge G (1549) with hh41|hh41
                                           ·linarith only[hh40,hh41,u15,u27]
                                           ·rcases lt_or_ge ((K-r+w)/4) (485) with hh42|hh42
                                            ·linarith only[hh41,hh42,u15,u27]
                                            ·rcases lt_or_ge (H/256) (7) with hh43|hh43
                                             ·linarith only[hh42,hh43,u15,u20,u21,u27]
                                             ·rcases lt_or_ge K (1164) with hh44|hh44
                                              ·linarith only[hh43,hh44,u1,u17,u18,u2,u20,u24,u27,u8]
                                              ·rcases lt_or_ge w (2331) with hh45|hh45
                                               ·linarith only[bad,hh44,hh45,hh5,u11,u17,u19,u24,u27,u28,u3,u5]
                                               ·rcases lt_or_ge r (1255) with hh46|hh46
                                                ·linarith only[hh44,hh45,hh46,u24,u27,u8]
                                                ·rcases lt_or_ge G (1794) with hh47|hh47
                                                 ·linarith only[bad,hh46,hh47,hh5,u11,u17,u18,u19,u27,u3,u5]
                                                 ·rcases lt_or_ge (H/256) (8) with hh48|hh48
                                                  ·linarith only[hh47,hh48,u20,u21]
                                                  ·linarith only[bad,hh48,u1,u11,u17,u18,u19,u20,u24,u27,u3,u5,u8]
        ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
   ·linarith only[bad,hh0,u1,u11,u17,u19,u24,u25,u26,u27,u5,u8]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitWallPrice64
end Batch68WallPrice64

section Batch68PayD53
set_option linter.all false

section UnitFourthJetChargeValue49
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
section
open B6407Prefix.Jet49
def poleCash53 (R c p i:ℕ):ℕ :=
 if p=0 then 0 else 5*R-(100*c+44*p+min (14*p) 28+7*i)
def refund49 (D:KerD45Data) (r pole:K[X]) (v:L):=
 max (guarded51 v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
  (34+11*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (pole.map jK))
  (9*rootMultiplicity v (pole.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 ∧
     rootMultiplicity v (Ndom.map jK)=0 then
   creditD53 v (rootMultiplicity v (D.ResY.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else poleCash53 (rootMultiplicity v (D.ResY.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (pole.map jK)) (squarePolarAllowance D v).toNat)
   (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 then
    Light54.cash D v (rootMultiplicity v (D.ResY.map jK))
     (25+20*rootMultiplicity v (Ndom.map jK)+21*(squarePolarAllowance D v).toNat)
    else 0))
theorem minRefund51 {d u lead src mode det dir r0 r1 ds:ℤ} {p h a o:ℕ}
  (dm:det=2*d) (dr:dir=det+u-r0) (ln:0≤lead) (sn:0≤src) (b0:0≤mode)
  (ro:(p:ℤ)=11*(h:ℤ)+lead+src+4*dir)
  (rr:r1=0∨r1=lead) (sel:ds=r0-u) :
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+r1-34-31*mode ≤
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ) :=by
 omega
def rebate49 (D:KerD45Data) (r pole:K[X]):=
 ∑v∈(D.ResY.map jK).roots.toFinset,refund49 D r pole v
theorem refund49_sum (D:KerD45Data) (r pole:K[X]) (S:Finset L):
  (∑v∈S,refund49 D r pole v)≤ rebate49 D r pole:=by
 let V:=(D.ResY.map jK).roots.toFinset
 have eq:(∑v∈V∪S,refund49 D r pole v)=rebate49 D r pole:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
  intro z _ h
  have e:rootMultiplicity z (D.ResY.map jK)=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold refund49
  rw[e]
  have zz (u v w:ℕ):poleCash53 0 u v w=0:=by unfold poleCash53;split<;>omega
  have zc (a b f:L[X]):creditD53 z 0 a b f=0:=by simp[creditD53]
  have cl (u i:ℕ):Light54.cash D z 0 (25+20*u+21*i)=0:=by
   have h:=Light54.cash_le D z (R:=0) (due:=25+20*u+21*i) (by omega)
   omega
  rw[zz,zc,ite_self,cl,ite_self,max_self,max_eq_left (Nat.zero_le _)]
  rw[guarded51,(cash_cap51).2 (by omega)]
  omega
 exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq
def back49 (D:KerD45Data) (r t u:K[X]):=
 rebate49 D r (t^2*u)-(u.natDegree+9*t.natDegree)
end
section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
section
theorem NativeAlphaData.TerminalData.paypoint50 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))+n.leading-34-31*kind.lowAllowance≤
   (refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have det:n.determinant=2*n.determinantRoot:=pr.det_eq
 have sr:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
 have ln:0≤ n.leading:=pr.leading_nonneg
 have sn:0≤ n.finalSource:=by
  rcases pr.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have (k:TerminalSiteKind):0≤ k.lowAllowance:=by cases k<;> decide
 have b0:=this kind
 obtain ⟨node,low,_⟩:=atSite.site_values
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 unfold refund49
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr B6407Prefix.Jet49.guard_base51)
 rw[extended_polynomial_order,extended_polynomial_order,low]
 exact minRefund51 det sr ln sn b0 ro (Or.inr rfl) rfl
end
section
theorem NativeAlphaData.TerminalData.paypoint49 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance≤
   (refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have det:n.determinant=2*n.determinantRoot:=pr.det_eq
 have sr:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
 have ln:0≤ n.leading:=pr.leading_nonneg
 have sn:0≤ n.finalSource:=by
  rcases pr.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have (k:TerminalSiteKind):0≤ k.lowAllowance:=by cases k<;> decide
 have b0:=this kind
 obtain ⟨node,low,_⟩:=atSite.site_values
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 unfold refund49
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr B6407Prefix.Jet49.guard_base51)
 rw[extended_polynomial_order,extended_polynomial_order,low]
 simpa only [add_zero] using minRefund51 (a:=rootMultiplicity x (cut.map jK)) (o:=rootMultiplicity x (pole.map jK)) det sr ln sn b0 ro (Or.inl rfl) rfl
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitFourthJetChargeValue49

section UnitPayD53
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
def boost51 (s p:ℤ):ℤ:=if 0<s+2*p then 66 else 0
private theorem guarded_mul51 {a b R c pole node:ℕ} {n r s:ℤ}
  (hc:c=0) (hn:0≤ n)
  (hp:2*(pole:ℤ)≤a) (hr:(pole:ℤ)≤4*r)
  (hb:(a:ℤ)+b≤2*r+2*pole+node+1)
  (hh:s+34+31*n+11*node+a+8*pole≤(R:ℤ)) :
  5*s-40*r+boost51 s pole≤3*((min ((R-(34+11*node+31*n.toNat+20*c+8*pole))+
   (if 34+11*node+31*n.toNat+20*c+8*pole≤R then extra51 R a b else 0))
   ((R-(34+11*node+31*n.toNat+20*c+8*pole))+4*(R-(34+11*node+31*n.toNat+20*c+8*pole)+34-9*pole)):ℕ):ℤ):=by
 unfold extra51 boost51
 split_ifs<;>omega
private theorem point_floor51 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  (pr:TerminalPointRows kind n):
  0≤2*n.terminalDenominator+n.finalSource∧n.firstCoefficient≤2*n.terminalDenominator+n.finalSource:=by
 have h:=pr.second_factor
 have u:=pr.D_eq
 have k:=pr.cross_polynomial_nonneg
 have w:=pr.cross_formula
 have z:=pr.cross_nonneg
 have s:=pr.second_source_simple
 have l:=pr.source_lower
 have a:kind.lowAllowance≤1:=by cases kind<;>decide
 omega
private theorem point_guard51 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A0 B0:Polynomial L} {R c pole node:ℕ}
  (bn:B0≠0)
  (pr:TerminalPointRows kind n)
  (mov:MoveAt48 (c:ℤ) (pole:ℤ) kind n)
  (aa:(A0.rootMultiplicity x:ℤ)=n.leading)
  (bb:(B0.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  5*(8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-c-pole)+
  boost51 (8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance) pole ≤
   3*(guarded51 x A0 B0 R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*pole) (9*pole):ℤ):=by
 have lm:0≤kind.lowAllowance∧kind.lowAllowance≤1:=by cases kind <;>decide
 have det:=pr.det_eq
 have sr:=pr.S_eq
 have sn:=pr.second_source_simple
 have fst:=pr.first_factor
 have src:=pr.first_source_simple
 obtain ⟨r0,r1⟩:=point_floor51 pr
 rcases mov with ⟨cc,pp⟩|⟨pp,raw⟩|⟨cc,d,B,m,pp,raw⟩
 ·simp only[guarded51,cash51,profit51,ite_eq_right bn]
  apply guarded_mul51 (by omega) lm.1<;>omega
 ·obtain ⟨u,v,w,z⟩:=raw.paid pr
  unfold boost51;split_ifs<;>omega
 ·have l:=raw.a
  have u:=raw.b
  have k:=raw.pos
  simp only[guarded51,cash51,profit51,ite_eq_right bn]
  apply guarded_mul51 (by omega) lm.1<;>omega
theorem NativeAlphaData.TerminalData.paypointBoost51 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  (mov:MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m))
  : let n:=data.pointNumbers x m
  5*(8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))+
  boost51 (8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance) (ord x (ext (planeMap pole)))≤
   3*(refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw[extended_polynomial_order] at aa
 rw[extended_polynomial_order,extended_polynomial_order] at bb ro mov
 unfold refund49
 rw[extended_polynomial_order,extended_polynomial_order,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 exact (point_guard51 nb pr mov aa bb ro).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left _ _)) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
section
theorem plainShape52 {kind:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows kind n) :
  TShape47 kind.lowAllowance n.leading n.middle n.firstCoefficient n.initialSource
  n.firstNumerator n.secondNumerator n.finalSource n.crossPolynomial n.effectivePole
  n.determinantRoot (n.secondNumerator-n.firstDirection) (2*n.terminalDenominator+n.finalSource):=by
 obtain ⟨_,_,_,_,_,_,hi,_,_,src⟩:=wall1_basic pr
 have pe:=pr.second_factor
 have ow:=pr.wronskian
 have de:=pr.D_eq
 have node:kind.lowAllowance=1 → kind.isNode=1:=by
  cases kind<;>decide
 refine ⟨hi,pr.leading_nonneg,pr.middle_lower,pr.source_lower,pr.first_source_simple,
  pr.second_source_simple,pr.first_numerator_nonneg,pr.cross_polynomial_nonneg,pr.effective_pole_nonneg,
  pr.first_factor,by omega,by omega,?_,?_,?_,?_,fun i=>pr.originY (node i),?_,src,?_,?_,?_,?_⟩
 ·rw[←ow]; exact pr.effective_pole_cap
 ·have ht:=pr.determinant_lower
  unfold TerminalPointNumbers.halfPole at ht
  have du:=pr.det_eq
  omega
 ·have x:=pr.shift_cap
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=pr.middle_plane
  have y:=pr.cross_formula
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at x
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (node i)
  simp[z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
theorem middleHigh52 {i a h u y g G e p m k w r:ℤ} (s:TShape47 i a h u y g G e p m k w r)
  (pos:0<G) (up:r+i<w) (bill:r-e<2*(w-G-i)):2*h+w≤2*r∧w≤2*r+i:=by
 have i0:=s.low
 have rn:=(s.basic pos.le).1
 have pg:p<G:=by
  by_contra! ge
  have lo:=(s.atFar pos ge).2
  omega
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have mp:=s.midpay
 have mw:w-i ≤ m:=by omega
 have mm:=s.wr
 clear * - mp mw gg ur bill i0 mm
 omega
def MidBill52 (i k r w a e G σ:ℤ):Prop :=
 8*k-4*w-34-31*i+a+e≤σ ∧
 (0<G → r+i<w → r-e<2*(w-G-i) → 0≤8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66≤3*σ)
private theorem cashMid52 {A B R node pole:ℕ} {i a h M e d r w G:ℤ}
  (ia:0 ≤ i) (iu:i≤1) (aa:0≤a) (ee:0≤e)
  (eqA:(A:ℤ)=a+4*d-2*(d%2)) (eqB:(B:ℤ)=h+2*d+node)
  (eqR:(R:ℤ)=11*node+A+e+M+34+31*i+12*d+4*(d%2))
  (dp:(pole:ℤ)=2*d)
  (md:0<G → r+i<w → r-e<2*(w-G-i) → 2*h+w≤2*r∧w≤2*r+i) :
  let due:=34+11*node+31*i.toNat+8*pole
  let σ:ℤ:=((min ((R-due)+(if due≤R then extra51 R A B else 0))
  ((R-due)+4*(R-due+34-9*pole)):ℕ):ℤ)+8*pole
  M+a+e≤σ∧(0<G → r+i<w → r-e<2*(w-G-i) → 0≤M+a+e →
  5*M-20*r+10*w-5*a+66≤3*σ):=by
 intro due σ
 have hd:(due:ℤ)=34+11*node+31*i+8*pole:=by unfold due; omega
 have v:M+a+e≤((R-due:ℕ):ℤ):=by omega
 constructor
 ·unfold σ
  omega
 intro gp up bill nonneg
 have mh:=md gp up bill
 have rr:due≤R:=by omega
 unfold σ extra51
 rw[if_pos rr]
 omega
def MidTicket52 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (db dt σ:ℤ):Prop :=
 ∀ d m:ℤ,db=0 → dt=2*d →
  TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial m (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) →
  MidBill52 kind.lowAllowance (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) (n.leading-4*d+2*(d%2)) n.finalSource n.secondNumerator σ
private theorem midTicketCore52 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p node:ℕ} (bn:B≠0)
  (pr:TerminalPointRows kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  MidTicket52 kind n c p
   ((guarded51 x A B R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*p) (9*p):ℤ)+8*p):=by
 intro d m hc hp sh
 have c0:c=0:=by omega
 have ia:=sh.low
 have ee:=pr.second_source_simple
 have de:=pr.det_eq
 have dr:=pr.S_eq
 simp only[guarded51,cash51,profit51,ite_eq_right bn,c0,mul_zero,add_zero]
 apply cashMid52 (h:=n.middle-2*d) (d:=d) (by omega) (by omega) sh.lead (by omega)
  (by omega) (by omega) (by omega) hp (middleHigh52 sh)
theorem NativeAlphaData.TerminalData.midTicket52 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  : MidTicket52 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   ((refund49 D cut pole x:ℤ)+8*ord x (ext (planeMap pole))):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw[extended_polynomial_order] at aa
 rw[extended_polynomial_order,extended_polynomial_order] at bb ro
 unfold refund49
 rw[extended_polynomial_order,extended_polynomial_order,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 intro d m hc hp sh
 have mid:=midTicketCore52 nb pr aa bb ro d m hc hp sh
 unfold MidBill52 at mid ⊢
 exact ⟨mid.1.trans (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _),
  fun g w h a=>(mid.2 g w h a).trans (mul_le_mul_of_nonneg_left
   (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _) (by decide))⟩
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private theorem cancel53 {x:L} {a b v u:L[X]} {o:ℤ}
  (nz:a*v+b*u≠0) (le:((a*v+b*u).rootMultiplicity x:ℤ)≤o)
  (high:o+2≤b.rootMultiplicity x):v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o:= by
 let n:ℕ:=(o+1).toNat
 have small:¬ (X-C x)^n∣a*v+b*u:=by
  intro h
  have h':= (le_rootMultiplicity_iff nz).mpr h
  unfold n at h'
  omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>small (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n≤b.rootMultiplicity x by unfold n; omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have av:a*v≠0:=fun z=>h (by rw[z];exact dvd_zero _)
 have hv:v≠0:=right_ne_zero_of_mul av
 have bound:=mt (le_rootMultiplicity_iff av).mp h
 rw[rootMultiplicity_mul av] at bound
 unfold n at bound
 exact ⟨hv,by omega⟩
private theorem shift53 {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}
  (pos:0<w) (nz:s+ext (planeMap (C c))≠0)
  (le:ord x (s+ext (planeMap (C c)))≤ -w): s≠0∧ord x s≤ -w:=by
 by_cases h:ext (planeMap (C c))=0
 ·rw[h,add_zero] at nz le
  exact ⟨nz,le⟩
 have t:=ord_add_of_lt x nz (neg_ne_zero.mpr h)
  (by rw[ord_neg x h,extended_constant_order];omega)
 rw[add_neg_cancel_right] at t
 exact ⟨t.1,t.2.le.trans le⟩
private theorem wronsk53 {D:KerD45Data} {s:KerD45Syzygy D} {q:K[X]}
  (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ} (qnOrd:ord x (ext (planeMap q))=r)
  (low:ext (planeValue s)≠0∧ord x (ext (planeValue s))≤ -w)
  (high:2*r-w+2≤(((D.gj 1).map jK).rootMultiplicity x:ℤ)) :
  (D.f0.coeff 2).map jK≠0∧(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x≤2*r-w:= by
 have qq:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr qn)
 have hh:=native_plane_wronskian_product s 2 1
 have eq1:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.f0_coeff_even 1
 have eq2:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.f0_coeff_even 2
 rw[←q2,←eq1,←eq2] at hh
 let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have eq:ext (planeMap U)=(ext (planeMap q))^2*ext (planeValue s):= by
  unfold U
  rw[←hh,map_mul,map_pow,map_pow]
 have rn:U≠0:=by
  intro z
  have zz:=mul_ne_zero (pow_ne_zero 2 qq) low.1
  rw[←eq,z,map_zero,map_zero] at zz
  exact zz rfl
 have nz:U.map jK≠0:=fun z=>rn ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have le:((U.map jK).rootMultiplicity x:ℤ)≤2*r-w:=by
  rw[← extended_polynomial_order,eq,ord_mul x (pow_ne_zero 2 qq) low.1,ord_pow x qq,qnOrd]
  have vl:=low.2
  omega
 unfold U at nz le
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at nz le
 exact cancel53 nz le high
private theorem order53 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0<n.secondNumerator)
  (up:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection)
  (fe:n.finalSource=0) {m:ℤ}
  (uC:n.shiftedLoss≤max 0 (2*m-n.wronskianOrder)+2*kind.lowAllowance) :
  kind.isNode=0∧kind.lowAllowance=0∧n.wronskianOrder=2*n.terminalDenominator+n.finalSource ∧
  0<n.secondNumerator-n.firstDirection∧n.secondNumerator-n.firstDirection≤m:=by
 have shape:=plainShape52 pr
 have nn:kind.isNode=0∧kind.lowAllowance=0:= by
  have o:=pr.originY1
  rw[ite_eq_left gp] at o
  cases kind<;>simp[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,fe] at o ⊢
 have pg:n.crossPolynomial<n.secondNumerator:=by
  by_contra! ge
  have lo:=(shape.atFar gp ge).2
  omega
 have gg:=(shape.cross gp).1 pg
 have r0:=(shape.basic gp.le).1
 have ur:=shape.pay
 have eq:=pr.wronskian
 have loss:=pr.loss
 have phi:=pr.phi_eq
 clear * - nn gg r0 ur eq loss phi uC up
 omega
private theorem directCost53 {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}
  (bn:b≠0) (big:34≤R)
  (pay:o+2≤(b.rootMultiplicity x:ℤ)→v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x≤
   3*(max (guarded51 x a b R 34 0) (creditD53 x R a b v):ℕ):= by
 by_cases hi:o+2≤(b.rootMultiplicity x:ℤ)
 ·obtain ⟨vn,lo⟩:=pay hi
  have ok:25≤R∧v≠0∧v.rootMultiplicity x+2≤b.rootMultiplicity x:=⟨by omega,vn,by omega⟩
  rw[creditD53,ite_eq_left ok]
  omega
 simp only[guarded51,cash51,profit51,ite_eq_left big,ite_eq_right bn,extra51]
 omega
def Direct53 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop :=
  c=0 → p=0 → 0<n.secondNumerator →
  2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
  n.finalSource=0 →
  let xR:=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  34≤xR → 5*xR-104-20*(2*(2*n.terminalDenominator+n.finalSource)-
   (n.secondNumerator-n.firstDirection))-10*n.leading≤3*ρ
theorem NativeAlphaData.TerminalData.direct53 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  (cut pole:K[X]) {m0':ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m0')) :
  Direct53 kind (data.pointNumbers x m0') (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (refund49 D cut pole x) :=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
 let n:=data.pointNumbers x m0'
 obtain ⟨me',allow,three⟩:=atSite.site_values
 intro hc hp gp up fe xR big
 rw[allow] at uC
 obtain ⟨nn,ii,wr,w0,wle⟩:=order53 pr gp up fe uC
 have en:e=0:=me.symm.trans (me'.trans nn)
 obtain ⟨vn,vl⟩:=pos (by clear * - w0 wle;omega)
 rw[map_add] at vn vl
 rw[en,allow,ii] at vl
 have low:=shift53 w0 vn (vl.le.trans (by clear * - wle;omega))
 have pay:=wronsk53 qn q2 (s:=s) (x:=x) wr low
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 rw[nn,extended_polynomial_order] at me'
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 rw[extended_polynomial_order] at aa hc hp
 have rn:((D.ResY.map jK).rootMultiplicity x:ℤ)=xR:=by
  have det:=pr.det_eq
  have ss:=pr.S_eq
  clear * - det ss ro me'
  change _=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  change _=11*_+n.leading+n.finalSource+4*n.resultantDirection at ro
  change n.determinant=2*n.determinantRoot at det
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss
  omega
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have rs:=directCost53 (R:=(D.ResY.map jK).rootMultiplicity x) nb
  (by clear * - rn big;omega) pay
 rw[aa,rn] at rs
 have mn0:=Int.ofNat_eq_zero.mp me'
 have cn0:=Int.ofNat_eq_zero.mp hc
 have pn0:=Int.ofNat_eq_zero.mp hp
 simp only[refund49,allow,ii,mn0,cn0,pn0,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact rs.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitPayD53
end Batch68PayD53

section Batch68Net4964BigK0
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39
section
structure Valid49 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero45 H (K-r+w) L xT yT → ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H∨2*H≤ G) → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  Far45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT)∨8*H≤4*(K-r+w)) →
  ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Valid45.fee49 {t:ℤ} {d:Spec} {P:Weight} (v:Valid45 t d P):Valid49 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6
end
section
structure Reserve51 (K r w a v i u ρ:ℤ):Prop where
 pos:0≤ρ
 floor:8*K-4*w-34-31*i≤ρ
 bill:5*(8*K-4*w-34-31*i)-40*r≤3*ρ
 large:0<8*K-4*w-34-31*i → 5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ
 pole:u=0∨(u=1∧v=0∧3≤a∧1≤K+i∧2≤r+i)
structure Valid51 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero45 H (K-r+w) L xT yT →
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u≤P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H∨2*H≤ G) → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  Far45 H (K-r+w) yT →
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u≤P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u≤P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT)∨8*H≤4*(K-r+w)) →
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u≤P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
end
end Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.cross_formula
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h;omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
theorem Point39.apply51 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid51 t gSpec45 P Q)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,Reserve51 K r w n.leading v δ 0 ρ →
  (P.B-P.C-4*Q)*0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ paid
 let spec:=gSpec45
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi;omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear * - this h;omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi;omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear * - this h;omega
  clear * - h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - hv hv';omega,hr0,pr.leading_nonneg,hK,hs,
   fun h=> ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=> by
    rcases he with h'|h'
    ·rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e;clear * - hj;omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1→e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h=> ⟨src3 h,hv3 h⟩) zz 0 ρ paid
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1→e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r→(2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   (P.B-P.C-4*Q)*0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e+Q*ρ:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh) 0 ρ paid
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1→e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> ⟨hv3 h,src3 h⟩⟩ hhL hhX nw 0 ρ paid
 by_cases hw:w≤r
 ·exact far hw (Or.inr (by clear * - hLf;omega))
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=gInfo45 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,bucket15 hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ 0 ρ paid
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
section
def MoveCharge51 (db dt d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:= ∀
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid51 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero→bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+boost51 (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt ≤3*ρ →
  0≤P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)
theorem MoveCharge51.free {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n):MoveCharge51 0 0 0 kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor more
 simp only[mul_zero,sub_zero,add_zero] at floor more ⊢
 have aux:Reserve51 K r w n.leading v δ 0 ρ:=by
  refine ⟨pos,floor,?_,?_,Or.inl rfl⟩
  ·unfold boost51 at more;split_ifs at more<;>omega
  intro h
  unfold boost51 at more;split_ifs at more<;>omega
 have z:=Point39.apply51 pr j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp
  g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ aux
 simpa only [mul_zero] using z
theorem Point39.move_full51 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid51 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-n.leading)-4*(w+db)-34-31*δ≤ρ →
  0≤P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1
 obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
 change e=0 at de
 have d0:δ=0:=raw.low
 have v0:v=0:=raw.three
 have g0:G=0:=raw.noG
 have i0:bc=0:=by change bc≤δ at bci;omega
 have h0:=hh0 g0
 rw[g0] at fresh hc
 rw[dK,dr,dw,g0,de,d0,v0,i0]
 have hzd:=pr.second_denominator_nonneg
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 change 16≤ H at hH
 change 16∣H at h16
 have c0:c=0:=by simpa using hc
 have hX: -2*H≤ H*h:=by nlinarith only[hH,hh]
 have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=zero45 (0-0+0) hH hzd hzdiv
  (by linarith only[hb,dK,dr,dw]) hL0 h0 fresh
 have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
  (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
  (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩
 simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 linarith only[v]
theorem MoveRaw47.charge51 {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n):MoveCharge51 db n.leading 0 kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor _
 have z:=Point39.move_full51 pr db raw j hj b Λ h c t bc V S P pzero Q qp val
  ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor
 simp only[sub_zero,mul_zero,add_zero]
 exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by decide) pr.leading_nonneg)) qp))
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end Batch68Net4964BigK0
