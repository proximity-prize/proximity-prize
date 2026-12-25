import ProximityPrize.SubmissionBinaryLower.WallPrice63
set_option Elab.async false
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
def fee65 (G e:ℤ):ℤ:=if 0<G then e else 0
def sizes65 (H:ℤ):Prop:=H=16∨H=32∨H=64∨H=128∨H=256∨512≤H
/- For H equal to 64 and 128 retain the mass on the numerator support.
   All charges at a given height use the same derivative and log. -/
def wallPrice65 (H K r _w G e c L i v:ℤ):Prop :=
 (H≠64 → H≠128 → 2666*v-2031*i≤291*K+1913*r-1308*G-1182*e+793*c+218*L) ∧
 (H=64 → 12*v-2*i≤2*K+8*r-6*G+1*e+4*c+1*L+3*fee65 G e ∧
  111*v-12*i≤12*K+79*r-54*G-79*e+33*c+9*L+52*fee65 G e ∧
  42*v-3*i≤3*K+18*r-12*G-20*e+8*c+2*L) ∧
 (H=128 → 206*v-189*i≤24*K+147*r-102*G-156*e+72*c+17*L+183*fee65 G e ∧
  63*v-51*i≤8*K+43*r-30*G-50*e+22*c+5*L)
theorem wallPrice65.increase {u:ℤ} (q:wallPrice65 H K r w G e c L i v) (hu:0≤u) :
  wallPrice65 H K r w G e c (L+u) i v:=by
 refine ⟨fun h k=>?_,fun h=>⟨?_,?_,?_⟩,fun h=>⟨?_,?_⟩⟩
 ·linarith only[q.1 h k,hu]
 ·linarith only[(q.2.1 h).1,hu]
 ·linarith only[(q.2.1 h).2.1,hu]
 ·linarith only[(q.2.1 h).2.2,hu]
 ·linarith only[(q.2.2 h).1,hu]
 ·linarith only[(q.2.2 h).2,hu]
theorem WallPoint6434.zero65 (q:WallPoint6434 K r w e v i a H 0)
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
 refine ⟨fun ht ht2=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u6 : 0≤r := by clear * - hr0;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u16 : 0≤G ∧ 0≤-(G) := by clear * - g0;omega
  have u17 : 0≤r+i-w := by clear * - wi;omega
  have u19 : 0≤w ∨ 0≤K+w := by clear * - neg;omega
  have u20 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by clear * - hi hv vh;omega
  have u22 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((291)*K+(1913)*r+(-1182)*e+(-1308)*G+(2031)*i+(-2666)*v+(793)*c+(218)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u22 with u22|u22|u22
   ·rcases u20 with u20|u20
    ·linarith only[bad,hh0,u0,u11,u12,u16,u17,u20,u22,u6]
    ·linarith only[bad,hh0,u0,u11,u16,u20,u22,u3,u5]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u19 with u19|u19
     ·linarith only[bad,hh2,u0,u11,u15,u16,u19,u22,u3,u5,u7]
     ·linarith only[bad,hh2,u0,u11,u15,u16,u19,u22,u3,u5,u7]
    ·linarith only[hh0,hh2,u15,u22]
   ·rcases u20 with u20|u20
    ·linarith only[bad,hh0,u0,u12,u16,u20,u22,u6,u7]
    ·linarith only[bad,hh0,u0,u16,u20,u22,u3,u5,u7]
  ·rcases u13 with u13|u13
   ·linarith only[bad,hh0,u0,u11,u12,u13,u16,u6,u7]
   ·rcases u20 with u20|u20
    ·linarith only[bad,hh0,u0,u11,u12,u13,u16,u20,u7]
    ·rcases u19 with u19|u19
     ·linarith only[bad,hh0,u0,u11,u13,u16,u19,u20,u3,u5]
     ·linarith only[bad,hh0,u0,u11,u13,u16,u19,u20,u3,u5]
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
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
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
  have bad : 0≤-1-((12)*K+(79)*r+(-79)*e+(-54)*G+(12)*i+(-111)*v+(33)*c+(9)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases u21 with u21|u21
    ·linarith only[bad,u11,u12,u17,u18,u21,u23]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,u14,u21,u5]
     ·linarith only[bad,hh4,u0,u11,u14,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u19,u20,u23,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[hh2,hh4,u14,u15,u20,u5]
      ·linarith only[bad,hh4,u0,u11,u14,u17,u20,u23,u3,u5,u7]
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
  have u0 : 0≤ i := by clear * - hi;omega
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
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((24)*K+(147)*r+(-156)*e+(-102)*G+(189)*i+(-206)*v+(72)*c+(17)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/4) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u21 with u21|u21
     ·rcases lt_or_ge L (-5) with hh5|hh5
      ·rcases lt_or_ge ((K-r+w)/4) (2) with hh6|hh6
       ·linarith only[hh5,hh6,u15,u23]
       ·linarith only[bad,hh6,u0,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u12,u15,u17,u18,u21,u5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,u14,u21,u5]
      ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u5,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[hh2,hh4,u14,u15,u20,u5]
      ·linarith only[bad,hh4,u0,u11,u14,u17,u20,u23,u3,u5,u7]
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
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u10,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/4) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u21,u5]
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
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad65
  have bad : 0≤-1-((8)*K+(43)*r+(-50)*e+(-30)*G+(51)*i+(-63)*v+(22)*c+(5)*L) := by clear * - bad65;omega
  rcases lt_or_ge L (0) with hh0|hh0
  ·rcases u23 with u23|u23|u23
   ·rcases lt_or_ge ((K-r+w)/4) (1) with hh2|hh2
    ·linarith only[hh0,hh2,u15,u23]
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge K (5) with hh4|hh4
      ·rcases lt_or_ge L (-5) with hh5|hh5
       ·linarith only[bad,hh4,hh5,u11,u12,u13,u17,u18,u19,u23]
       ·linarith only[bad,hh2,hh5,u0,u11,u12,u13,u15,u17,u18,u5]
      ·linarith only[bad,hh4,u0,u11,u12,u13,u17,u18,u23,u5]
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge K (5) with hh5|hh5
       ·rcases lt_or_ge L (-5) with hh6|hh6
        ·linarith only[bad,hh5,hh6,u11,u13,u17,u18,u19,u21,u23]
        ·linarith only[bad,hh2,hh6,u0,u11,u12,u15,u17,u18,u21,u5]
       ·linarith only[bad,hh5,u0,u11,u12,u17,u18,u21,u23,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[hh5,u14,u21,u5]
       ·linarith only[bad,hh2,hh5,u0,u11,u14,u15,u17,u21,u23,u3]
   ·rcases lt_or_ge ((K-r+w)/4) (0) with hh2|hh2
    ·rcases u20 with u20|u20
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh2,u11,u13,u15,u17,u20,u23,u5,u7]
      ·linarith only[bad,hh2,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[hh2,hh4,u14,u15,u20,u5]
      ·linarith only[bad,hh4,u0,u11,u14,u17,u20,u23,u3,u5,u7]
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
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u10,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/4) (1) with hh3|hh3
     ·linarith only[bad,hh0,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u3]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh3,u0,u11,u12,u15,u17,u18,u21,u5]
      ·linarith only[hh2,u21]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
theorem WallPoint6434.far65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice65 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht ht2=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤G-H := by clear * - hg;omega
  have u18 : 0≤L+H := by clear * - hl;omega
  have u19 : 0≤r-G := by clear * - hr;omega
  by_contra! bad65
  have bad : 0≤-1-((291)*K+(1913)*r+(-1182)*e+(-1308)*G+(2031)*i+(-2666)*v+(793)*c+(218)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u18,u19,u3,u5,u7,u9]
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
  have bad : 0≤-1-((12)*K+(79)*r+(-27)*e+(-54)*G+(12)*i+(-111)*v+(33)*c+(9)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((24)*K+(147)*r+(27)*e+(-102)*G+(189)*i+(-206)*v+(72)*c+(17)*L) := by clear * - bad65;omega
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
  have bad : 0≤-1-((8)*K+(43)*r+(-50)*e+(-30)*G+(51)*i+(-63)*v+(22)*c+(5)*L) := by clear * - bad65;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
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
 unfold sizes65 at sz
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht ht2=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u12 : 0≤r-e := by clear * - he hr0 hp;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u16 : 0≤G-H := by clear * - pos;omega
  have u17 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u20 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u23 : 0≤e-v := by clear * - hi hv he sv;omega
  have u24 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u27 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u28 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  have u29 : 0≤16-H ∨ 0≤32-H ∧ 0≤H-32 ∨ 0≤256-H ∧ 0≤H-256 ∨ 0≤H-512 := by clear * - sz ht ht2;omega
  by_contra! bad65
  have bad : 0≤-1-((291)*K+(1913)*r+(-1182)*e+(-1308)*G+(2031)*i+(-2666)*v+(793)*c+(218)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27
  ·linarith only[bad,u0,u11,u16,u17,u22,u23,u24,u27,u5,u9]
  ·rcases u28 with u28|u28|u28|u28
   ·rcases u20 with u20|u20
    ·linarith only[u20,u28]
    ·rcases u13 with u13|u13
     ·linarith only[bad,u0,u12,u13,u17,u20,u22,u24,u27,u9]
     ·rcases lt_or_ge K (2) with hh5|hh5
      ·linarith only[hh5,u13,u22]
      ·rcases lt_or_ge v (1) with hh6|hh6
       ·linarith only[bad,hh5,hh6,u0,u12,u13,u20,u27,u9]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh6,hh7,u14,u24,u5]
        ·linarith only[bad,hh7,u0,u14,u17,u20,u22,u23,u27,u3,u9]
   ·linarith only[bad,u0,u11,u16,u17,u22,u27,u28,u3,u5,u9]
   ·rcases u13 with u13|u13
    ·linarith only[bad,u11,u13,u16,u17,u22,u27,u28,u3,u5,u9]
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[hh3,hh4,u14,u16,u28,u5,u9]
      ·rcases u29 with u29|u29|u29|u29
       ·linarith only[bad,hh4,u0,u11,u14,u17,u22,u23,u27,u28,u29,u3]
       ·linarith only[bad,u0,u11,u16,u17,u22,u27,u28,u29,u3,u5]
       ·linarith only[bad,u0,u11,u16,u17,u22,u27,u28,u29,u3,u5]
       ·linarith only[bad,u11,u16,u17,u22,u23,u27,u28,u29,u3,u5]
     ·linarith only[bad,hh3,u11,u13,u16,u22,u27,u28,u3,u5,u9]
   ·rcases u20 with u20|u20
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u17,u20,u22,u24,u28]
     ·linarith only[bad,hh3,u0,u11,u17,u20,u22,u24,u28,u5]
    ·rcases u13 with u13|u13
     ·linarith only[bad,u0,u12,u13,u17,u20,u22,u24,u27,u9]
     ·rcases lt_or_ge K (2) with hh6|hh6
      ·linarith only[hh6,u13,u22]
      ·rcases lt_or_ge v (1) with hh7|hh7
       ·linarith only[bad,hh6,hh7,u0,u12,u13,u20,u27,u9]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
        ·linarith only[hh7,hh8,u14,u24,u5]
        ·linarith only[bad,hh8,u0,u14,u17,u20,u22,u23,u27,u3,u9]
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
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad65
  have bad : 0≤-1-((12)*K+(79)*r+(-27)*e+(-54)*G+(12)*i+(-111)*v+(33)*c+(9)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u11,u12,u16,u17,u18,u23,u25,u28,u3,u5]
  ·rcases u13 with u13|u13
   ·rcases u29 with u29|u29|u29|u29
    ·rcases u21 with u21|u21
     ·linarith only[u21,u29]
     ·linarith only[bad,u12,u13,u16,u18,u21,u22,u23,u25,u28]
    ·linarith only[bad,u1,u11,u16,u17,u18,u23,u28,u29,u3,u5]
    ·linarith only[bad,u11,u13,u16,u17,u18,u23,u28,u29,u3,u5]
    ·rcases u21 with u21|u21
     ·linarith only[bad,u10,u11,u12,u18,u21,u23,u25,u29]
     ·linarith only[bad,u12,u13,u16,u18,u21,u22,u23,u25,u28]
   ·rcases u29 with u29|u29|u29|u29
    ·rcases u21 with u21|u21
     ·linarith only[u21,u29]
     ·linarith only[bad,u12,u13,u16,u21,u23,u25,u28,u3,u5]
    ·linarith only[bad,u11,u13,u16,u17,u18,u23,u28,u29,u3,u5]
    ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
    ·rcases u21 with u21|u21
     ·linarith only[bad,u0,u11,u12,u13,u21,u23,u25,u29]
     ·linarith only[bad,u12,u13,u16,u21,u23,u25,u28,u3,u5]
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
  have bad : 0≤-1-((24)*K+(147)*r+(27)*e+(-102)*G+(189)*i+(-206)*v+(72)*c+(17)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u10,u11,u16,u17,u18,u23,u24,u25,u28]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u10,u16,u21,u23,u24,u25,u28,u6]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u28,u29,u3]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u28,u29,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u10,u11,u21,u23,u25,u29,u4,u6]
    ·linarith only[bad,u0,u10,u16,u21,u23,u25,u28,u4,u6]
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
  have bad : 0≤-1-((8)*K+(43)*r+(-50)*e+(-30)*G+(51)*i+(-63)*v+(22)*c+(5)*L) := by clear * - bad65;omega
  rcases u28 with u28|u28
  ·linarith only[bad,u0,u11,u16,u17,u18,u23,u24,u25,u28,u5]
  ·rcases u29 with u29|u29|u29|u29
   ·rcases u21 with u21|u21
    ·linarith only[u21,u29]
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
   ·linarith only[bad,u0,u11,u16,u17,u18,u23,u28,u29,u3,u5]
   ·linarith only[bad,u11,u16,u17,u18,u23,u24,u28,u29,u3,u5]
   ·rcases u21 with u21|u21
    ·rcases lt_or_ge K (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u18,u21,u23,u25,u29]
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh3,u0,u11,u12,u13,u21,u29,u5]
      ·rcases lt_or_ge K (2) with hh5|hh5
       ·linarith only[hh5,u13,u23]
       ·rcases lt_or_ge v (1) with hh6|hh6
        ·linarith only[bad,hh5,hh6,u0,u11,u12,u21,u29,u5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[hh6,hh7,u14,u25,u5]
         ·linarith only[bad,hh7,u0,u11,u14,u18,u21,u23,u24,u29,u5]
    ·linarith only[bad,u0,u12,u16,u18,u21,u23,u25,u28,u5]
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
 unfold sizes65 at sz
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht ht2=>?_,fun ht=>⟨?_,?_,?_⟩,fun ht=>⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u8 : 0≤a := by clear * - ha;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u10 : 0≤4*K-2*w+r+6*i := by clear * - hshift;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u13 : 0≤-v ∨ 0≤2*K-w-4 ∧ 0≤a-1 ∧ 0≤1-a ∧ 0≤r-1 := by clear * - hi hv hv1;omega
  have u14 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - hp;omega
  have u15 : 0≤K-r+w-4*((K-r+w)/4) ∧ 0≤-(K-r+w-4*((K-r+w)/4)) := by clear * - hm;omega
  have u16 : 0≤G-H := by clear * - casesG hH;omega
  have u17 : 0≤2*K-w-4*v+3*i := by clear * - so;omega
  have u18 : 0≤L+H := by clear * - l0;omega
  have u19 : 0≤H-16*(H/16) ∧ 0≤-(H-16*(H/16)) := by clear * - hd;omega
  have u20 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u21 : 0≤e-i := by clear * - hi he ei;omega
  have u22 : 0≤16-H ∨ 0≤32-H ∧ 0≤H-32 ∨ 0≤256-H ∧ 0≤H-256 ∨ 0≤H-512 := by clear * - sz ht ht2;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad65
  have bad : 0≤-1-((291)*K+(1913)*r+(-1182)*e+(-1308)*G+(2031)*i+(-2666)*v+(793)*c+(218)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u1,u16,u2,u24,u25,u8,u9]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u20 with u20|u20
    ·linarith only[u20,u27]
    ·linarith only[bad,u0,u17,u18,u20,u24,u25,u26,u28,u5,u9]
   ·linarith only[bad,u10,u11,u16,u17,u18,u23,u24,u27,u5,u8,u9]
   ·linarith only[bad,u0,u11,u16,u17,u24,u27,u28,u5,u8,u9]
   ·rcases lt_or_ge w (21) with hh2|hh2
    ·linarith only[bad,hh2,u0,u11,u16,u18,u24,u27,u28,u3,u5,u9]
    ·rcases lt_or_ge K (11) with hh3|hh3
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·linarith only[hh2,hh3,hh4,u17,u2]
      ·rcases lt_or_ge ((K-r+w)/4) (6) with hh5|hh5
       ·linarith only[bad,hh0,hh4,hh5,u11,u15,u16,u17,u18,u27,u3,u5]
       ·linarith only[hh3,hh5,u1,u15,u17,u2,u24,u27,u8]
     ·rcases lt_or_ge r (12) with hh4|hh4
      ·linarith only[hh2,hh3,hh4,u24,u27,u8]
      ·rcases lt_or_ge ((r-e)/2) (6) with hh5|hh5
       ·linarith only[hh4,hh5,u14,u5]
       ·rcases lt_or_ge G (17) with hh6|hh6
        ·linarith only[bad,hh2,hh5,hh6,u0,u11,u14,u16,u17,u18,u27,u5]
        ·rcases u20 with u20|u20
         ·rcases lt_or_ge ((K-r+w)/4) (6) with hh8|hh8
          ·linarith only[hh6,hh8,u15,u27]
          ·rcases lt_or_ge G (20) with hh9|hh9
           ·linarith only[hh8,hh9,u15,u27]
           ·rcases lt_or_ge ((K-r+w)/4) (7) with hh10|hh10
            ·linarith only[hh10,hh9,u15,u27]
            ·rcases lt_or_ge G (23) with hh11|hh11
             ·linarith only[hh10,hh11,u15,u27]
             ·rcases lt_or_ge (H/16) (2) with hh12|hh12
              ·linarith only[hh11,hh12,u19,u20]
              ·rcases lt_or_ge ((r-e)/2) (11) with hh13|hh13
               ·linarith only[hh12,hh13,u1,u14,u16,u17,u19,u2,u24,u27,u5,u8]
               ·rcases lt_or_ge r (23) with hh14|hh14
                ·linarith only[hh12,hh13,hh14,u14,u16,u17,u19,u2,u21,u24,u27,u8]
                ·rcases lt_or_ge ((r-e)/2) (12) with hh15|hh15
                 ·rcases u22 with u22|u22|u22|u22
                  ·linarith only[hh11,u20,u22]
                  ·rcases u13 with u13|u13
                   ·linarith only[bad,hh14,u0,u11,u13,u17,u18,u20,u22,u27,u5]
                   ·linarith only[hh15,u13,u14,u16,u22,u24,u27,u5]
                  ·linarith only[hh15,u1,u14,u16,u22,u24,u26,u5,u8]
                  ·linarith only[hh15,u1,u14,u16,u22,u24,u26,u5,u8]
                 ·rcases lt_or_ge K (23) with hh16|hh16
                  ·linarith only[bad,hh15,hh16,u11,u14,u16,u17,u18,u2,u21,u27,u4]
                  ·rcases lt_or_ge e (1) with hh17|hh17
                   ·linarith only[bad,hh16,hh17,u0,u11,u16,u17,u18,u24,u27,u28,u8]
                   ·rcases lt_or_ge (H/16) (3) with hh18|hh18
                    ·linarith only[bad,hh15,hh17,hh18,u0,u11,u14,u17,u18,u19,u20,u27,u3]
                    ·rcases u22 with u22|u22|u22|u22
                     ·linarith only[hh11,u20,u22]
                     ·linarith only[hh18,u19,u22]
                     ·rcases lt_or_ge w (333) with hh20|hh20
                      ·linarith only[bad,hh20,u0,u11,u16,u18,u22,u24,u27,u28,u3,u5]
                      ·rcases lt_or_ge i (1) with hh21|hh21
                       ·rcases lt_or_ge K (167) with hh22|hh22
                        ·linarith only[hh20,hh21,hh22,u17,u2]
                        ·linarith only[bad,hh20,hh22,u0,u11,u17,u18,u20,u22,u27,u5]
                       ·rcases lt_or_ge r (179) with hh22|hh22
                        ·linarith only[hh22,u1,u16,u17,u2,u22,u24,u27,u8]
                        ·linarith only[bad,hh21,hh22,u11,u17,u18,u20,u22,u27,u3,u5]
                     ·rcases lt_or_ge r (359) with hh20|hh20
                      ·linarith only[bad,hh20,u11,u16,u17,u18,u2,u22,u24,u27,u5,u8]
                      ·rcases lt_or_ge L (-512) with hh21|hh21
                       ·rcases lt_or_ge (H/16) (33) with hh22|hh22
                        ·linarith only[hh21,hh22,u18,u19]
                        ·linarith only[bad,hh22,u0,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
                       ·linarith only[bad,hh20,hh21,u0,u11,u17,u24,u27,u28,u5,u8]
         ·linarith only[bad,u0,u17,u18,u20,u24,u25,u26,u28,u5,u9]
   ·linarith only[bad,hh0,u0,u11,u16,u18,u24,u25,u26,u27,u28,u5]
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
  have bad : 0≤-1-((12)*K+(79)*r+(-27)*e+(-54)*G+(12)*i+(-111)*v+(33)*c+(9)*L) := by clear * - bad65;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[hh0,u1,u16,u17,u2,u24,u25,u8]
  ·rcases u27 with u27|u27|u27|u27|u27
   ·rcases u21 with u21|u21
    ·linarith only[u21,u27]
    ·linarith only[bad,u1,u16,u18,u19,u21,u24,u25,u26,u5,u8]
   ·linarith only[bad,u1,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
   ·linarith only[bad,hh0,u1,u11,u18,u24,u27,u28,u3,u5]
   ·rcases lt_or_ge K (41) with hh2|hh2
    ·linarith only[hh2,u1,u16,u17,u18,u2,u24,u27,u8]
    ·rcases lt_or_ge r (45) with hh3|hh3
     ·linarith only[hh2,hh3,u16,u17,u24,u27,u8]
     ·rcases u13 with u13|u13
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases lt_or_ge K (42) with hh7|hh7
        ·linarith only[bad,hh3,hh6,hh7,u11,u17,u18,u19,u2,u27,u5]
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh7,u0,u11,u13,u16,u19,u21,u24,u27,u28,u5]
         ·linarith only[bad,hh6,u16,u19,u21,u24,u25,u26,u27,u5,u8]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh2,hh3,hh6,u11,u13,u16,u19,u21,u5]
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
  have bad : 0≤-1-((24)*K+(147)*r+(27)*e+(-102)*G+(189)*i+(-206)*v+(72)*c+(17)*L) := by clear * - bad65;omega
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
     ·rcases lt_or_ge K (85) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u16,u18,u19,u2,u22,u24,u27,u8]
      ·rcases lt_or_ge ((r-e)/2) (46) with hh5|hh5
       ·linarith only[bad,hh3,hh4,hh5,u0,u11,u14,u16,u18,u19,u24,u27,u28]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh5,u0,u11,u14,u16,u18,u19,u21,u27,u3,u4]
        ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u27,u4,u8]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u4,u8]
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
  have bad : 0≤-1-((8)*K+(43)*r+(-50)*e+(-30)*G+(51)*i+(-63)*v+(22)*c+(5)*L) := by clear * - bad65;omega
  rcases u27 with u27|u27|u27|u27|u27
  ·rcases u21 with u21|u21
   ·linarith only[u21,u27]
   ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u18,u19,u23,u24,u27,u5,u8]
  ·linarith only[bad,u0,u11,u16,u17,u18,u24,u27,u28,u5,u8]
  ·rcases lt_or_ge r (90) with hh1|hh1
   ·linarith only[bad,hh1,u11,u16,u17,u18,u19,u2,u24,u27,u5,u8]
   ·rcases u13 with u13|u13
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh1,u0,u11,u13,u16,u18,u19,u21,u27,u5]
     ·linarith only[bad,u0,u16,u18,u19,u21,u24,u25,u26,u28,u5]
    ·linarith only[bad,u0,u11,u13,u16,u17,u18,u19,u24,u27,u28,u5]
  ·linarith only[bad,u0,u11,u16,u17,u19,u24,u25,u26,u27,u28,u5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
