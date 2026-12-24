import ProximityPrize.SubmissionBinaryLower.WallPrice63

set_option Elab.async false
section
set_option maxHeartbeats 11000000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}

/-- Use the exceptional price only when the common power is exactly 64.
The log and derivative budgets are shared over all points at that power. -/
def wallPrice64 (H K r _w G e c L i v:ℤ):Prop :=
 (H≠64 → 270*v-234*i≤30*K+193*r-132*G-120*e+83*c+22*L) ∧
 (H=64 → 12*v-2*i≤2*K+8*r-6*G-10*e+4*c+1*L+14*wallFee63 H G e ∧
  99*v-11*i≤11*K+71*r-48*G-73*e+30*c+8*L)
theorem wallPrice64.increase {u:ℤ} (q:wallPrice64 H K r w G e c L i v) (hu:0≤u) :
  wallPrice64 H K r w G e c (L+u) i v:=by
 refine ⟨fun h => ?_,fun h => ⟨?_,?_⟩⟩
 ·linarith only[q.1 h,hu]
 ·linarith only[(q.2 h).1,hu]
 ·linarith only[(q.2 h).2,hu]
theorem WallPoint6434.zero64 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice64 H K r w 0 e c L i v:=by
 intro hc
 let G:ℤ:=0
 have g0:G=0:=rfl
 change wallPrice64 H K r w G e c L i v
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht => ?_,fun ht => ⟨?_,?_⟩⟩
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
  by_contra! bad64
  have bad : 0≤-1-((30)*K+(193)*r+(-120)*e+(-132)*G+(234)*i+(-270)*v+(83)*c+(22)*L) := by clear * - bad64;omega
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
 ·unfold wallFee63
  rw[if_pos ht,if_neg (by omega : ¬0<G)]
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
  have u22 : 0≤-v ∨ 0≤w ∨ 0≤K+w-1 := by clear * - hi hv vh;omega
  have u23 : 0≤4*(K-r+w)+3*L ∨ 0≤-4*(K-r+w)+L ∨ 0≤c+L := by clear * - cost;omega
  by_contra! bad64
  have bad : 0≤-1-((2)*K+(8)*r+(-10)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad64;omega
  rcases u23 with u23|u23|u23
  ·rcases u13 with u13|u13
   ·rcases lt_or_ge w (1) with hh5|hh5
    ·linarith only[bad,hh5,u0,u11,u12,u13,u17,u23,u5,u7]
    ·rcases lt_or_ge ((K-r+w)/4) (1) with hh6|hh6
     ·linarith only[bad,hh5,hh6,u10,u11,u13,u15,u17,u19,u23]
     ·linarith only[bad,hh6,u11,u12,u13,u15,u17,u18,u23,u5]
   ·rcases u21 with u21|u21
    ·linarith only[bad,u0,u11,u12,u13,u17,u18,u21,u23,u5]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
     ·linarith only[hh5,u14,u21,u5]
     ·linarith only[bad,hh5,u0,u11,u13,u14,u17,u21,u23,u3,u5]
  ·rcases u20 with u20|u20
   ·rcases lt_or_ge L (0) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·rcases u13 with u13|u13
      ·linarith only[bad,hh3,u11,u13,u15,u17,u19,u20,u23,u5,u7]
      ·linarith only[bad,hh3,u0,u11,u13,u15,u17,u20,u23,u3,u5]
     ·linarith only[hh2,hh3,u15,u23]
    ·rcases u13 with u13|u13
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,hh2,hh4,u11,u12,u13,u17,u7]
      ·rcases lt_or_ge ((K-r+w)/4) (0) with hh5|hh5
       ·linarith only[bad,hh2,hh5,u11,u13,u15,u17,u19,u20,u5,u7]
       ·rcases lt_or_ge K (1) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u10,u12,u15,u19]
        ·linarith only[bad,hh2,hh6,u0,u11,u12,u13,u17,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,u0,u11,u12,u13,u17,u20,u21,u23,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[hh5,u14,u21,u5]
       ·linarith only[bad,hh2,hh5,u0,u11,u13,u14,u17,u20,u3,u5]
   ·rcases u13 with u13|u13
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh5|hh5
     ·linarith only[bad,hh5,u11,u13,u15,u17,u20,u23,u5,u7]
     ·rcases lt_or_ge w (1) with hh6|hh6
      ·linarith only[bad,hh5,hh6,u0,u11,u12,u13,u15,u17,u23]
      ·linarith only[bad,hh6,u10,u11,u12,u13,u17,u19,u23,u5]
    ·rcases lt_or_ge K (2) with hh4|hh4
     ·linarith only[hh4,u13,u20]
     ·rcases u21 with u21|u21
      ·rcases lt_or_ge ((K-r+w)/4) (0) with hh7|hh7
       ·linarith only[bad,hh4,hh7,u0,u11,u15,u17,u20,u21,u23,u5]
       ·linarith only[bad,hh4,hh7,u0,u11,u12,u15,u17,u21,u23,u5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[hh7,u14,u21,u5]
       ·rcases u22 with u22|u22|u22
        ·linarith only[bad,hh4,hh7,u0,u11,u14,u17,u20,u22,u23,u5]
        ·linarith only[bad,hh4,hh7,u0,u11,u14,u17,u22,u23,u3,u5]
        ·rcases lt_or_ge ((K-r+w)/4) (0) with hh9|hh9
         ·linarith only[bad,hh4,hh9,u0,u11,u15,u17,u22,u23,u3,u5]
         ·linarith only[bad,hh7,hh9,u0,u11,u14,u15,u17,u21,u23,u3]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·rcases lt_or_ge w (1) with hh2|hh2
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh2,hh3,u0,u11,u12,u15,u17,u21,u23]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases lt_or_ge ((K-r+w)/4) (1) with hh3|hh3
     ·linarith only[bad,hh1,hh2,hh3,u10,u11,u14,u15,u17,u19,u23,u3]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh3,u11,u12,u15,u17,u18,u21,u23,u5]
      ·linarith only[hh2,u21]
   ·linarith only[bad,hh1,u0,u11,u14,u17,u23,u3,u5,u7]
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
  by_contra! bad64
  have bad : 0≤-1-((11)*K+(71)*r+(-73)*e+(-48)*G+(11)*i+(-99)*v+(30)*c+(8)*L) := by clear * - bad64;omega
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
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[hh2,hh4,u14,u15,u20,u5]
      ·linarith only[bad,hh4,u0,u11,u14,u17,u20,u23,u3,u5,u7]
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
    ·rcases lt_or_ge ((K-r+w)/4) (0) with hh3|hh3
     ·rcases u20 with u20|u20
      ·linarith only[hh1,hh3,u14,u15,u19,u20,u7]
      ·linarith only[hh1,hh3,u14,u15,u20,u5]
     ·rcases u21 with u21|u21
      ·linarith only[bad,hh0,hh2,hh3,u0,u10,u11,u12,u15,u17,u21]
      ·linarith only[hh1,u14,u21,u5]
    ·rcases u21 with u21|u21
     ·linarith only[bad,hh0,hh2,u10,u11,u12,u17,u19,u21,u3]
     ·linarith only[hh2,u21]
   ·linarith only[bad,hh0,hh1,u0,u11,u14,u17,u3,u5,u7]
theorem WallPoint6434.far64 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice64 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht => ?_,fun ht => ⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u9 : 0≤H-16 := by clear * - hH;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤G-H := by clear * - hg;omega
  have u18 : 0≤L+H := by clear * - hl;omega
  have u19 : 0≤r-G := by clear * - hr;omega
  by_contra! bad64
  have bad : 0≤-1-((30)*K+(193)*r+(-120)*e+(-132)*G+(234)*i+(-270)*v+(83)*c+(22)*L) := by clear * - bad64;omega
  linarith only[bad,u0,u11,u16,u18,u19,u3,u5,u7,u9]
 ·unfold wallFee63
  rw[if_pos ht,if_pos (by omega : 0<G)]
  have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u4 : 0≤e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad64
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad64;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u4,u7]
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
  have u5 : 0≤1-e := by clear * - he;omega
  have u7 : 0≤K+i := by clear * - hK;omega
  have u11 : 0≤c := by clear * - hc;omega
  have u16 : 0≤H-64 ∧ 0≤-(H-64) := by clear * - ht;omega
  have u17 : 0≤G-H := by clear * - hg;omega
  have u19 : 0≤L+H := by clear * - hl;omega
  have u20 : 0≤r-G := by clear * - hr;omega
  by_contra! bad64
  have bad : 0≤-1-((11)*K+(71)*r+(-73)*e+(-48)*G+(11)*i+(-99)*v+(30)*c+(8)*L) := by clear * - bad64;omega
  linarith only[bad,u0,u11,u16,u17,u19,u20,u3,u5,u7]
theorem WallPoint6434.near64 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice64 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht => ?_,fun ht => ⟨?_,?_⟩⟩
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
  have u19 : 0≤H-16*(H/16) ∧ 0≤-(H-16*(H/16)) := by clear * - hd;omega
  have u20 : 0≤G-H ∧ 0≤H-G ∨ 0≤G-2*H ∧ 0≤3*c-2*G ∧ 0≤30*c-15*G-12*H := by clear * - hc2 casesG;omega
  have u22 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u23 : 0≤e-v := by clear * - hi hv he sv;omega
  have u24 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u26 : 0≤G-H-1 ∨ 0≤L-2*H := by clear * - pos l1;omega
  have u27 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u28 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad64
  have bad : 0≤-1-((30)*K+(193)*r+(-120)*e+(-132)*G+(234)*i+(-270)*v+(83)*c+(22)*L) := by clear * - bad64;omega
  rcases u27 with u27|u27
  ·linarith only[bad,u0,u11,u16,u17,u22,u24,u27,u5,u9]
  ·rcases u28 with u28|u28|u28|u28
   ·rcases u20 with u20|u20
    ·linarith only[u20,u28]
    ·linarith only[bad,u0,u12,u17,u20,u22,u24,u27,u5,u9]
   ·linarith only[bad,u0,u11,u16,u17,u22,u27,u28,u3,u5,u9]
   ·rcases u13 with u13|u13
    ·linarith only[bad,u0,u11,u13,u16,u17,u22,u27,u28,u5,u9]
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[hh3,hh4,u14,u16,u28,u5,u9]
      ·rcases u26 with u26|u26
       ·linarith only[bad,u0,u11,u17,u22,u26,u27,u28,u3,u5,u9]
       ·rcases u20 with u20|u20
        ·rcases lt_or_ge (H/16) (2) with hh7|hh7
         ·linarith only[bad,hh4,hh7,u0,u11,u14,u17,u19,u20,u22,u23,u26,u3]
         ·linarith only[bad,hh7,u0,u11,u16,u17,u19,u22,u27,u28,u3,u5]
        ·linarith only[bad,u0,u17,u20,u22,u27,u28,u3,u5,u9]
     ·linarith only[bad,hh3,u11,u13,u16,u22,u27,u28,u3,u5,u9]
   ·rcases u20 with u20|u20
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh3,u0,u11,u12,u17,u20,u22,u24,u28]
     ·linarith only[bad,hh3,u0,u11,u17,u20,u22,u24,u28,u5]
    ·linarith only[bad,u0,u12,u17,u20,u22,u24,u27,u5,u9]
 ·unfold wallFee63
  rw[if_pos ht,if_pos (by omega : 0<G)]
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
  by_contra! bad64
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad64;omega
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
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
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
  have u23 : 0≤K-r+w ∧ 0≤-(K-r+w) := by clear * - kr;omega
  have u24 : 0≤e-v := by clear * - hi hv he sv;omega
  have u25 : 0≤r-2*v := by clear * - hi hv hvr hr0;omega
  have u28 : 0≤L+H-4*(2*G-w-r) ∨ 0≤L+H-4*G+2*(r+i) := by clear * - l2;omega
  have u29 : 0≤G-H-1 ∨ 0≤3*H-4*(2*G-w-r) ∨ 0≤3*H-4*G+2*(r+i) ∨ 0≤L-6*H := by clear * - pos l3;omega
  by_contra! bad64
  have bad : 0≤-1-((11)*K+(71)*r+(-73)*e+(-48)*G+(11)*i+(-99)*v+(30)*c+(8)*L) := by clear * - bad64;omega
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
       ·linarith only[bad,hh4,hh5,u0,u11,u12,u21,u29,u5]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[hh5,hh6,u14,u25,u5]
        ·linarith only[bad,hh6,u11,u14,u18,u21,u23,u24,u29,u5]
    ·linarith only[bad,u12,u16,u18,u21,u23,u25,u28,u3,u5]
theorem WallPoint6434.main64 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice64 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 refine ⟨fun ht => ?_,fun ht => ⟨?_,?_⟩⟩
 ·have u0 : 0≤ i := by clear * - hi;omega
  have u1 : 0≤1-i := by clear * - hi;omega
  have u2 : 0≤v := by clear * - hv;omega
  have u3 : 0≤1-v-i := by clear * - hv;omega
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
  have u22 : 0≤16-H ∨ 0≤32-H ∨ 0≤H-128 := by clear * - size ht;omega
  have u23 : 0≤w-r-1 := by clear * - hwr;omega
  have u24 : 0≤w-2*G-a+r ∧ 0≤-(w-2*G-a+r) := by clear * - we;omega
  have u25 : 0≤2*r+i-4*v-w := by clear * - w1;omega
  have u26 : 0≤4*G+4*r-2*e+5*i+2-5*w := by clear * - w5;omega
  have u27 : 0≤G-H-1 ∨ 0≤G-4*(K-r+w) ∨ 0≤K-r+w-G ∧ 0≤G-K+r-w ∧ 0≤L ∨ 0≤4*(K-r+w)-5*G ∧ 0≤5*G-4*(K-r+w) ∨ 0≤K-r+w-2*G := by clear * - g1 casesG hH;omega
  have u28 : 0≤a-v := by clear * - hi hv hv1 ha;omega
  by_contra! bad64
  have bad : 0≤-1-((30)*K+(193)*r+(-120)*e+(-132)*G+(234)*i+(-270)*v+(83)*c+(22)*L) := by clear * - bad64;omega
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
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·linarith only[bad,hh4,hh6,u0,u11,u16,u17,u18,u24,u27,u28,u8]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge ((K-r+w)/4) (6) with hh8|hh8
          ·linarith only[hh2,hh5,hh6,hh7,hh8,u14,u15,u24,u27]
          ·rcases lt_or_ge G (20) with hh9|hh9
           ·linarith only[hh8,hh9,u15,u27]
           ·rcases u20 with u20|u20
            ·rcases lt_or_ge ((K-r+w)/4) (7) with hh11|hh11
             ·linarith only[hh11,hh9,u15,u27]
             ·rcases lt_or_ge G (23) with hh12|hh12
              ·linarith only[hh11,hh12,u15,u27]
              ·rcases lt_or_ge (H/16) (2) with hh13|hh13
               ·linarith only[hh12,hh13,u19,u20]
               ·rcases lt_or_ge ((r-e)/2) (11) with hh14|hh14
                ·linarith only[hh13,hh14,u1,u14,u16,u17,u19,u2,u24,u27,u5,u8]
                ·rcases u22 with u22|u22|u22
                 ·linarith only[hh12,u20,u22]
                 ·rcases lt_or_ge w (42) with hh16|hh16
                  ·linarith only[bad,hh13,hh16,u0,u11,u16,u18,u19,u24,u27,u28,u3,u5]
                  ·linarith only[bad,hh14,hh16,u0,u11,u14,u17,u18,u20,u22,u27,u5]
                 ·rcases lt_or_ge i (1) with hh16|hh16
                  ·rcases lt_or_ge r (90) with hh17|hh17
                   ·linarith only[hh16,hh17,u16,u17,u2,u22,u24,u27,u8]
                   ·rcases lt_or_ge ((r-e)/2) (45) with hh18|hh18
                    ·linarith only[hh17,hh18,u14,u5]
                    ·rcases lt_or_ge K (85) with hh19|hh19
                     ·linarith only[bad,hh16,hh18,hh19,hh6,u11,u14,u16,u17,u18,u2,u27]
                     ·rcases lt_or_ge r (92) with hh20|hh20
                      ·linarith only[bad,hh19,hh20,u0,u11,u16,u17,u18,u24,u27,u28,u5]
                      ·rcases lt_or_ge ((r-e)/2) (46) with hh21|hh21
                       ·linarith only[hh20,hh21,u14,u5]
                       ·rcases lt_or_ge K (87) with hh22|hh22
                        ·linarith only[bad,hh16,hh21,hh22,hh6,u11,u14,u16,u17,u18,u2,u27]
                        ·rcases lt_or_ge r (94) with hh23|hh23
                         ·linarith only[bad,hh22,hh23,u0,u11,u16,u18,u24,u27,u28,u3,u5]
                         ·rcases lt_or_ge ((r-e)/2) (47) with hh24|hh24
                          ·linarith only[hh23,hh24,u14,u5]
                          ·rcases lt_or_ge (H/16) (9) with hh25|hh25
                           ·linarith only[bad,hh24,hh25,hh6,u0,u11,u14,u17,u18,u19,u20,u27,u3]
                           ·rcases lt_or_ge K (94) with hh26|hh26
                            ·linarith only[hh16,hh25,hh26,u16,u17,u19,u2,u24,u27,u8]
                            ·rcases u13 with u13|u13
                             ·rcases lt_or_ge w (188) with hh28|hh28
                              ·linarith only[bad,hh26,hh28,u0,u11,u13,u16,u18,u24,u27,u28,u5]
                              ·rcases lt_or_ge r (102) with hh29|hh29
                               ·linarith only[hh26,hh28,hh29,u24,u27,u8]
                               ·rcases lt_or_ge ((r-e)/2) (51) with hh30|hh30
                                ·linarith only[hh29,hh30,u14,u5]
                                ·rcases lt_or_ge K (96) with hh31|hh31
                                 ·linarith only[bad,hh16,hh30,hh31,hh6,u11,u14,u16,u17,u18,u2,u27]
                                 ·rcases lt_or_ge w (192) with hh32|hh32
                                  ·linarith only[bad,hh31,hh32,u0,u11,u13,u16,u18,u24,u27,u28,u5]
                                  ·rcases lt_or_ge r (104) with hh33|hh33
                                   ·linarith only[hh31,hh32,hh33,u24,u27,u8]
                                   ·rcases lt_or_ge ((r-e)/2) (52) with hh34|hh34
                                    ·linarith only[hh33,hh34,u14,u5]
                                    ·rcases lt_or_ge K (98) with hh35|hh35
                                     ·linarith only[bad,hh16,hh34,hh35,hh6,u11,u14,u16,u17,u18,u2,u27]
                                     ·rcases lt_or_ge w (196) with hh36|hh36
                                      ·linarith only[bad,hh35,hh36,u0,u11,u13,u16,u18,u24,u27,u28,u5]
                                      ·rcases lt_or_ge r (106) with hh37|hh37
                                       ·linarith only[hh35,hh36,hh37,u24,u27,u8]
                                       ·rcases lt_or_ge ((r-e)/2) (53) with hh38|hh38
                                        ·linarith only[hh37,hh38,u14,u5]
                                        ·rcases lt_or_ge K (100) with hh39|hh39
                                         ·linarith only[bad,hh16,hh38,hh39,hh6,u11,u14,u16,u17,u18,u2,u27]
                                         ·rcases lt_or_ge G (154) with hh40|hh40
                                          ·linarith only[bad,hh39,hh40,u0,u11,u13,u16,u18,u24,u27,u28,u5]
                                          ·rcases lt_or_ge (H/16) (10) with hh41|hh41
                                           ·linarith only[hh40,hh41,u19,u20]
                                           ·rcases lt_or_ge ((r-e)/2) (56) with hh42|hh42
                                            ·linarith only[hh16,hh41,hh42,u14,u16,u17,u19,u2,u24,u27,u5,u8]
                                            ·rcases lt_or_ge G (162) with hh43|hh43
                                             ·linarith only[bad,hh42,hh43,hh6,u0,u11,u13,u14,u16,u17,u18,u27]
                                             ·rcases lt_or_ge ((K-r+w)/4) (51) with hh44|hh44
                                              ·linarith only[hh43,hh44,u15,u27]
                                              ·rcases lt_or_ge G (164) with hh45|hh45
                                               ·linarith only[hh44,hh45,u15,u27]
                                               ·rcases lt_or_ge (H/16) (11) with hh46|hh46
                                                ·linarith only[hh45,hh46,u19,u20]
                                                ·rcases lt_or_ge K (115) with hh47|hh47
                                                 ·linarith only[hh16,hh46,hh47,u16,u17,u19,u2,u24,u27,u8]
                                                 ·rcases lt_or_ge L (-176) with hh48|hh48
                                                  ·rcases lt_or_ge (H/16) (12) with hh49|hh49
                                                   ·linarith only[hh48,hh49,u18,u19]
                                                   ·rcases lt_or_ge r (135) with hh50|hh50
                                                    ·linarith only[hh16,hh49,hh50,u16,u17,u19,u2,u24,u27,u8]
                                                    ·rcases lt_or_ge K (126) with hh51|hh51
                                                     ·linarith only[bad,hh16,hh50,hh51,u11,u16,u17,u18,u2,u27,u5]
                                                     ·rcases lt_or_ge L (-193) with hh52|hh52
                                                      ·rcases lt_or_ge (H/16) (13) with hh53|hh53
                                                       ·linarith only[hh52,hh53,u18,u19]
                                                       ·linarith only[bad,hh53,u0,u11,u16,u17,u18,u19,u24,u27,u28,u5,u8]
                                                      ·linarith only[bad,hh51,hh52,u0,u11,u13,u17,u24,u27,u28,u5]
                                                  ·linarith only[bad,hh47,hh48,u0,u11,u13,u17,u24,u27,u28,u5]
                             ·linarith only[bad,hh25,u0,u11,u13,u16,u17,u18,u19,u24,u27,u28,u5]
                  ·linarith only[bad,hh16,u11,u16,u17,u18,u22,u24,u27,u28,u5,u8]
            ·linarith only[bad,u0,u17,u18,u20,u24,u25,u26,u28,u5,u9]
         ·linarith only[bad,hh2,hh7,u0,u11,u16,u17,u18,u24,u27,u3,u5]
   ·linarith only[bad,hh0,u0,u11,u16,u18,u24,u25,u26,u27,u28,u5]
 ·unfold wallFee63
  rw[if_pos ht,if_pos (by omega : 0<G)]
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
  by_contra! bad64
  have bad : 0≤-1-((2)*K+(8)*r+(4)*e+(-6)*G+(2)*i+(-12)*v+(4)*c+(1)*L) := by clear * - bad64;omega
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
 ·have u0 : 0≤ i := by clear * - hi;omega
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
  by_contra! bad64
  have bad : 0≤-1-((11)*K+(71)*r+(-73)*e+(-48)*G+(11)*i+(-99)*v+(30)*c+(8)*L) := by clear * - bad64;omega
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
     ·rcases lt_or_ge K (41) with hh5|hh5
      ·linarith only[hh2,hh5,u1,u16,u17,u18,u2,u27]
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases lt_or_ge K (42) with hh7|hh7
        ·linarith only[hh2,hh6,hh7,u16,u17,u18,u2,u27]
        ·rcases u21 with u21|u21
         ·linarith only[bad,hh7,u0,u11,u13,u16,u19,u21,u24,u27,u28,u5]
         ·linarith only[bad,hh6,u16,u19,u21,u24,u25,u26,u27,u5,u8]
       ·rcases u21 with u21|u21
        ·linarith only[bad,hh2,hh5,hh6,u11,u13,u16,u19,u21,u5]
        ·linarith only[bad,u1,u16,u19,u21,u24,u25,u26,u27,u5,u8]
     ·linarith only[bad,u11,u13,u16,u17,u18,u19,u24,u27,u28,u3,u5]
   ·linarith only[bad,hh0,u1,u11,u16,u19,u24,u25,u27,u28,u5,u8]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
