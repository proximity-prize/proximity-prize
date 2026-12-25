import ProximityPrize.SubmissionBinaryLower.WallPrice64

set_option Elab.async false
section
set_option maxHeartbeats 11000000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}

def wallPrice65 (H K r w G e c L i v:ℤ):Prop:=
 (H≠64 → 477*v-365*i≤52*K+343*r-234*G-212*e+142*c+39*L) ∧
 (H=64 → 12*v-2*i≤2*K+8*r-6*G-10*e+4*c+1*L+14*wallFee63 H G e ∧
  99*v-11*i≤11*K+71*r-48*G-73*e+30*c+8*L)
theorem wallPrice65.increase {u:ℤ} (q:wallPrice65 H K r w G e c L i v) (hu:0≤u) :
  wallPrice65 H K r w G e c (L+u) i v:=by
 refine ⟨fun h => ?_,fun h => ⟨?_,?_⟩⟩
 ·linarith only[q.1 h,hu]
 ·linarith only[(q.2 h).1,hu]
 ·linarith only[(q.2 h).2,hu]
theorem WallPoint6434.zero65 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L)
  (hc:0 ≤ c): wallPrice65 H K r w 0 e c L i v:=by
 refine ⟨fun ne=>?_,(q.zero64 wi ei neg vh cost hc).2⟩
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 grind -ring
theorem WallPoint6434.far65 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice65 H K r w G e c L i v:=by
 refine ⟨fun ne=>?_,(q.far64 so hg hr hc hl hh).2⟩
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 grind -ring
theorem WallPoint6434.near65 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice65 H K r w G e c L i v:=by
 refine ⟨fun ne=>?_,(q.near64 hd so sv pos hc hc2 casesG kr hvr l0 l1 l2 l3 hb ei).2⟩
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 have h65_0 : 0 ≤ H-16 := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_2 : 0 ≤ i := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_4 : 0 ≤ 1-i-v := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_6 : 0 ≤ 1-e := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_7 : 0 ≤ r := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_9 : 0 ≤ 4*K-2*w+r+6*i := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_11 : 0 ≤ 2*K-w-4*v+3*i := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_12 : 0 ≤ c := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_14 : 0 ≤ H-16*(H/16) ∧ 0 ≤ 16*(H/16)-H := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_15 : 0 ≤ -v ∨ 0 ≤ 2*K-w-4 ∧ 0 ≤ a-1 ∧ 0 ≤ 1-a ∧ 0 ≤ r-1 := by clear * - hi hv hv1;omega
 have h65_17 : 0 ≤ H-G ∧ 0 ≤ G-H ∨ 0 ≤ G-2*H ∧ 0 ≤ 3*c-2*G ∧ 0 ≤ 30*c-15*G-12*H := by clear * - casesG hc2;omega
 have h65_19 : 0 ≤ K-r+w ∧ 0 ≤ r-w-K := by clear * - kr l0;omega
 have h65_21 : 0 ≤ e-v := by clear * - hi he hv sv hvr hp hr0;omega
 have h65_22 : 0 ≤ r-3*v := by clear * - hi he hv sv hvr hp hr0;omega
 have h65_23 : 0 ≤ G-H-1 ∨ 0 ≤ L-2*H := by clear * - casesG l1 hd hH;omega
 have h65_24 : 0 ≤ L+H-4*(2*G-w-r) ∨ 0 ≤ L+H-4*G+2*(r+i) := by clear * - l2;omega
 have h65_25 : 0 ≤ G-H-1 ∨ 0 ≤ 3*H-4*(2*G-w-r) ∨ 0 ≤ 3*H-4*G+2*(r+i) ∨ 0 ≤ L-6*H := by clear * - casesG hH l3;omega
 by_contra! bad65
 have bad : 0 ≤ -1-(52*K+343*r-234*G-212*e+142*c+39*L-477*v+365*i) := by clear * - bad65;omega
 rcases lt_or_ge ((r-e)/2) (0) with hu65_0|hu65_0
 ·linarith only[h65_10,h65_6,h65_7,hu65_0]
 ·rcases h65_17 with h65_17|h65_17
  ·rcases h65_23 with h65_23|h65_23
   ·linarith only[h65_17,h65_23]
   ·rcases h65_24 with h65_24|h65_24
    ·linarith only[bad,h65_0,h65_10,h65_11,h65_12,h65_17,h65_19,h65_2,h65_22,h65_24,h65_6,hu65_0]
    ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25
     ·linarith only[h65_17,h65_25]
     ·linarith only[bad,h65_0,h65_11,h65_12,h65_17,h65_19,h65_2,h65_23,h65_25,h65_4,h65_6]
     ·rcases h65_15 with h65_15|h65_15
      ·linarith only[bad,h65_0,h65_11,h65_12,h65_15,h65_17,h65_19,h65_24,h65_25,h65_4,h65_6]
      ·rcases lt_or_ge ((r-e)/2) (4) with hu65_7|hu65_7
       ·linarith only[bad,h65_0,h65_10,h65_12,h65_15,h65_17,h65_19,h65_24,h65_25,h65_4,h65_6,hu65_7]
       ·rcases lt_or_ge (H/16) (2) with hu65_8|hu65_8
        ·linarith only[bad,h65_10,h65_11,h65_12,h65_14,h65_17,h65_19,h65_2,h65_21,h65_23,h65_4,hu65_7,hu65_8]
        ·linarith only[bad,h65_11,h65_12,h65_14,h65_17,h65_19,h65_2,h65_24,h65_25,h65_4,h65_6,hu65_8]
     ·linarith only[bad,h65_10,h65_11,h65_12,h65_17,h65_19,h65_2,h65_22,h65_25,h65_9,hu65_0]
  ·rcases h65_24 with h65_24|h65_24
   ·linarith only[bad,h65_0,h65_11,h65_17,h65_19,h65_2,h65_22,h65_24,h65_6,h65_9]
   ·rcases lt_or_ge v (1) with hu65_4|hu65_4
    ·linarith only[bad,h65_0,h65_10,h65_11,h65_17,h65_19,h65_2,h65_22,h65_24,hu65_0,hu65_4]
    ·linarith only[bad,h65_0,h65_11,h65_17,h65_19,h65_2,h65_22,h65_24,h65_6,hu65_4]
theorem WallPoint6434.main65 (q:WallPoint6434 K r w e v i a H G)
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
  wallPrice65 H K r w G e c L i v:=by
 refine ⟨fun ne=>?_,(q.main64 so size hd hc hc2 casesG hwr we w1 w2 w5 ei l0 g1).2⟩
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 have h65_0 : 0 ≤ H-16 := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_1 : 0 ≤ a := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_2 : 0 ≤ i := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_3 : 0 ≤ v := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_4 : 0 ≤ 1-i-v := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_6 : 0 ≤ 1-e := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_11 : 0 ≤ 2*K-w-4*v+3*i := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_12 : 0 ≤ c := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_13 : 0 ≤ K-r+w-4*((K-r+w)/4) ∧ 0 ≤ 4*((K-r+w)/4)-K+r-w := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_14 : 0 ≤ H-16*(H/16) ∧ 0 ≤ 16*(H/16)-H := by clear * - hH ha hi hv he hr0 hp hK hshift hm so hc hd;omega
 have h65_15 : 0 ≤ -v ∨ 0 ≤ 2*K-w-4 ∧ 0 ≤ a-1 ∧ 0 ≤ 1-a ∧ 0 ≤ r-1 := by clear * - hi hv hv1;omega
 have h65_16 : 0 ≤ e-i := by clear * - ei hi he;omega
 have h65_17 : 0 ≤ H-G ∧ 0 ≤ G-H ∨ 0 ≤ G-2*H ∧ 0 ≤ 3*c-2*G ∧ 0 ≤ 30*c-15*G-12*H := by clear * - casesG hc2;omega
 have h65_18 : 0 ≤ 32-H ∨ 0 ≤ H-128 := by clear * - hH ne size;omega
 have h65_19 : 0 ≤ w-r-1 := by clear * - hwr we w1 w5 l0;omega
 have h65_20 : 0 ≤ w-2*G-a+r ∧ 0 ≤ 2*G+a-r-w := by clear * - hwr we w1 w5 l0;omega
 have h65_21 : 0 ≤ 2*r+i-4*v-w := by clear * - hwr we w1 w5 l0;omega
 have h65_22 : 0 ≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - hwr we w1 w5 l0;omega
 have h65_23 : 0 ≤ L+H := by clear * - hwr we w1 w5 l0;omega
 have h65_24 : 0 ≤ G-H-1 ∨ 0 ≤ G-16*((K-r+w)/4) ∨ 0 ≤ 4*((K-r+w)/4)-G ∧ 0 ≤ G-4*((K-r+w)/4) ∧ 0 ≤ L ∨ 0 ≤ 16*((K-r+w)/4)-5*G ∧ 0 ≤ 5*G-16*((K-r+w)/4) ∨ 0 ≤ 4*((K-r+w)/4)-2*G := by clear * - g1 casesG hm hH;omega
 by_contra! bad65
 have bad : 0 ≤ -1-(52*K+343*r-234*G-212*e+142*c+39*L-477*v+365*i) := by clear * - bad65;omega
 rcases h65_17 with h65_17|h65_17
 ·rcases lt_or_ge r (11) with hu65_1|hu65_1
  ·linarith only[h65_0,h65_1,h65_16,h65_17,h65_20,h65_21,h65_3,h65_6,hu65_1]
  ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24
   ·linarith only[h65_17,h65_24]
   ·linarith only[bad,h65_0,h65_1,h65_11,h65_12,h65_13,h65_17,h65_19,h65_2,h65_20,h65_23,h65_24,h65_6]
   ·linarith only[bad,h65_0,h65_1,h65_11,h65_12,h65_13,h65_17,h65_2,h65_20,h65_24,h65_4,h65_6]
   ·rcases lt_or_ge e (1) with hu65_3|hu65_3
    ·rcases h65_15 with h65_15|h65_15
     ·linarith only[bad,h65_0,h65_1,h65_11,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,hu65_3]
     ·linarith only[bad,h65_0,h65_11,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,h65_4,hu65_3]
    ·rcases lt_or_ge K (11) with hu65_4|hu65_4
     ·rcases lt_or_ge i (1) with hu65_5|hu65_5
      ·linarith only[h65_0,h65_1,h65_11,h65_13,h65_17,h65_20,h65_24,h65_3,hu65_4,hu65_5]
      ·rcases lt_or_ge ((K-r+w)/4) (6) with hu65_6|hu65_6
       ·linarith only[bad,h65_11,h65_12,h65_13,h65_17,h65_23,h65_24,h65_4,h65_6,hu65_1,hu65_5,hu65_6]
       ·linarith only[h65_1,h65_11,h65_13,h65_20,h65_24,h65_3,h65_4,hu65_4,hu65_6]
     ·rcases lt_or_ge ((r-e)/2) (6) with hu65_5|hu65_5
      ·linarith only[h65_0,h65_1,h65_10,h65_13,h65_17,h65_20,h65_24,h65_6,hu65_4,hu65_5]
      ·rcases lt_or_ge ((K-r+w)/4) (6) with hu65_6|hu65_6
       ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_17,h65_2,h65_23,h65_24,h65_4,hu65_3,hu65_5,hu65_6]
       ·rcases lt_or_ge G (20) with hu65_7|hu65_7
        ·linarith only[h65_24,hu65_6,hu65_7]
        ·rcases lt_or_ge (H/16) (2) with hu65_9|hu65_9
         ·linarith only[h65_14,h65_17,hu65_7,hu65_9]
         ·rcases lt_or_ge ((r-e)/2) (11) with hu65_10|hu65_10
          ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,h65_4,h65_6,hu65_10,hu65_9]
          ·rcases h65_18 with h65_18|h65_18
           ·rcases h65_15 with h65_15|h65_15
            ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_15,h65_17,h65_18,h65_2,h65_23,h65_24,hu65_10,hu65_3]
            ·rcases lt_or_ge ((r-e)/2) (12) with hu65_13|hu65_13
             ·linarith only[h65_10,h65_13,h65_14,h65_15,h65_17,h65_20,h65_24,h65_6,hu65_13,hu65_9]
             ·linarith only[bad,h65_10,h65_12,h65_13,h65_15,h65_17,h65_18,h65_2,h65_20,h65_23,h65_24,h65_4,hu65_13,hu65_3]
           ·rcases lt_or_ge ((r-e)/2) (45) with hu65_12|hu65_12
            ·linarith only[bad,h65_1,h65_10,h65_11,h65_12,h65_13,h65_17,h65_18,h65_20,h65_23,h65_24,h65_3,h65_6,hu65_12]
            ·rcases lt_or_ge ((K-r+w)/4) (41) with hu65_13|hu65_13
             ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_17,h65_2,h65_23,h65_24,h65_4,hu65_12,hu65_13,hu65_3]
             ·rcases lt_or_ge (H/16) (9) with hu65_15|hu65_15
              ·linarith only[h65_14,h65_17,h65_24,hu65_13,hu65_15]
              ·rcases lt_or_ge ((r-e)/2) (50) with hu65_16|hu65_16
               ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,h65_4,h65_6,hu65_15,hu65_16]
               ·rcases lt_or_ge a (1) with hu65_17|hu65_17
                ·rcases lt_or_ge K (94) with hu65_18|hu65_18
                 ·linarith only[bad,h65_1,h65_10,h65_11,h65_12,h65_16,h65_17,h65_20,h65_23,h65_3,h65_6,hu65_16,hu65_18]
                 ·rcases lt_or_ge i (1) with hu65_19|hu65_19
                  ·rcases h65_15 with h65_15|h65_15
                   ·rcases lt_or_ge ((K-r+w)/4) (46) with hu65_21|hu65_21
                    ·linarith only[bad,h65_1,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,h65_6,hu65_18,hu65_21]
                    ·rcases lt_or_ge (H/16) (10) with hu65_22|hu65_22
                     ·linarith only[h65_14,h65_17,h65_24,hu65_21,hu65_22]
                     ·rcases lt_or_ge ((r-e)/2) (56) with hu65_23|hu65_23
                      ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_22,hu65_23]
                      ·rcases lt_or_ge ((K-r+w)/4) (51) with hu65_24|hu65_24
                       ·linarith only[bad,h65_10,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,hu65_17,hu65_23,hu65_24,hu65_3]
                       ·rcases lt_or_ge ((r-e)/2) (57) with hu65_25|hu65_25
                        ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_24,hu65_25]
                        ·rcases lt_or_ge ((K-r+w)/4) (52) with hu65_26|hu65_26
                         ·linarith only[bad,h65_10,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,hu65_17,hu65_25,hu65_26,hu65_3]
                         ·rcases lt_or_ge (H/16) (11) with hu65_27|hu65_27
                          ·linarith only[h65_14,h65_17,h65_24,hu65_26,hu65_27]
                          ·rcases lt_or_ge K (115) with hu65_28|hu65_28
                           ·linarith only[h65_1,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,hu65_19,hu65_27,hu65_28]
                           ·rcases lt_or_ge ((r-e)/2) (62) with hu65_29|hu65_29
                            ·linarith only[bad,h65_1,h65_10,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,h65_6,hu65_28,hu65_29]
                            ·rcases lt_or_ge ((K-r+w)/4) (56) with hu65_30|hu65_30
                             ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_15,h65_17,h65_2,h65_23,h65_24,hu65_29,hu65_3,hu65_30]
                             ·rcases lt_or_ge ((r-e)/2) (63) with hu65_31|hu65_31
                              ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_30,hu65_31]
                              ·rcases lt_or_ge ((K-r+w)/4) (57) with hu65_32|hu65_32
                               ·linarith only[bad,h65_10,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,hu65_17,hu65_3,hu65_31,hu65_32]
                               ·rcases lt_or_ge (H/16) (12) with hu65_33|hu65_33
                                ·linarith only[h65_14,h65_17,h65_24,hu65_32,hu65_33]
                                ·rcases lt_or_ge ((r-e)/2) (67) with hu65_34|hu65_34
                                 ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_33,hu65_34]
                                 ·rcases lt_or_ge ((K-r+w)/4) (61) with hu65_35|hu65_35
                                  ·linarith only[bad,h65_10,h65_12,h65_13,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,hu65_17,hu65_3,hu65_34,hu65_35]
                                  ·rcases lt_or_ge (H/16) (13) with hu65_36|hu65_36
                                   ·linarith only[h65_14,h65_17,h65_24,hu65_35,hu65_36]
                                   ·rcases lt_or_ge ((r-e)/2) (73) with hu65_37|hu65_37
                                    ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_36,hu65_37]
                                    ·rcases lt_or_ge ((K-r+w)/4) (66) with hu65_38|hu65_38
                                     ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_15,h65_17,h65_2,h65_23,h65_24,hu65_3,hu65_37,hu65_38]
                                     ·rcases lt_or_ge ((r-e)/2) (74) with hu65_39|hu65_39
                                      ·linarith only[h65_1,h65_10,h65_11,h65_13,h65_20,h65_24,h65_3,h65_6,hu65_19,hu65_38,hu65_39]
                                      ·rcases lt_or_ge ((K-r+w)/4) (67) with hu65_40|hu65_40
                                       ·linarith only[bad,h65_10,h65_11,h65_12,h65_13,h65_15,h65_17,h65_2,h65_23,h65_24,hu65_3,hu65_39,hu65_40]
                                       ·rcases lt_or_ge (H/16) (14) with hu65_42|hu65_42
                                        ·linarith only[h65_14,h65_17,h65_24,hu65_40,hu65_42]
                                        ·rcases lt_or_ge K (146) with hu65_43|hu65_43
                                         ·linarith only[h65_1,h65_11,h65_13,h65_14,h65_17,h65_20,h65_24,h65_3,hu65_19,hu65_42,hu65_43]
                                         ·rcases lt_or_ge (H/16) (15) with hu65_44|hu65_44
                                          ·linarith only[bad,h65_1,h65_12,h65_13,h65_14,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,h65_6,hu65_43,hu65_44]
                                          ·linarith only[bad,h65_1,h65_11,h65_12,h65_13,h65_14,h65_15,h65_17,h65_2,h65_20,h65_23,h65_24,h65_6,hu65_44]
                   ·linarith only[h65_15,hu65_17]
                  ·linarith only[bad,h65_1,h65_11,h65_12,h65_13,h65_17,h65_20,h65_23,h65_24,h65_4,h65_6,hu65_18,hu65_19]
                ·linarith only[bad,h65_11,h65_12,h65_13,h65_14,h65_17,h65_2,h65_20,h65_23,h65_24,h65_4,h65_6,hu65_15,hu65_17]
   ·linarith only[bad,h65_1,h65_12,h65_13,h65_17,h65_2,h65_20,h65_21,h65_22,h65_23,h65_24,h65_6,hu65_1]
 ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_2,h65_20,h65_21,h65_22,h65_23,h65_6]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
