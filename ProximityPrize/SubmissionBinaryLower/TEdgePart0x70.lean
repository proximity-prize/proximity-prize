import ProximityPrize.SubmissionBinaryLower.TEdgeCost2x70
import ProximityPrize.SubmissionBinaryLower.TEdgeCost13x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.TEdgeCost0x70
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

/-- A rate retaining the order-three count at height 4.
It holds for the stationary and moving forms of the edge bill. -/
def stationRate4_72 : EdgeRate70 :=⟨4,25,-29,-18,30,-30,12,26,9,2⟩

set_option maxHeartbeats 8500000 in
private theorem stationRate4_72case0 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) : 0≤stationRate4_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate4_72,if_neg hg]
 by_contra! neg
 have bad:0≤ -1-((4)*k+(25)*r+(-29)*e+(-18)*g+(30)*i+(-30)*v+(12)*D+(26)*0+(9)*c+(2)*x):=by clear * - neg;omega
 rcases t15 with t15|t15
 ·rcases t16 with t16|t16
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t9,t10,t13,t15,t16,t22,bad,split3]
    ·rcases t21 with t21|t21|t21
     ·linarith only[t2,t4,t6,t7,t9,t10,t13,t15,t21,t22,height,bad]
     ·rcases lt_or_ge (i) (1) with split5|split5
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t4,t9,t10,t12,t13,t14,t16,t21,t22,height,bad,split6]
      ·linarith only[t4,t5,t9,t10,t13,t14,t16,t21,t22,height,bad,split5]
     ·rcases lt_or_ge (i) (1) with split5|split5
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·rcases t19 with t19|t19|t19|t19
        ·linarith only[t0,t4,t7,t9,t10,t13,t16,t19,t21,t22,bad]
        ·linarith only[t12,t19,split3,split6]
        ·linarith only[t1,t4,t7,t9,t10,t13,t19,t21,t22,bad,split5]
        ·linarith only[t0,t9,t10,t12,t13,t16,t19,t21,t22,bad,split6]
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t4,t7,t9,t10,t12,t13,t16,t21,t22,bad,split5,split6]
   ·linarith only[t4,t6,t7,t9,t10,t11,t13,t15,t16,t22,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·rcases lt_or_ge (e) (1) with split4|split4
     ·linarith only[t0,t5,t9,t10,t13,t14,t16,t20,t22,height,bad,split4]
     ·rcases lt_or_ge (i) (1) with split5|split5
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t4,t9,t10,t12,t13,t14,t16,t20,t22,height,bad,split6]
      ·linarith only[t4,t5,t9,t10,t13,t14,t16,t20,t22,height,bad,split5]
    ·linarith only[t20,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t16,t19,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t16,t19,t20,t22,bad,split4]
  ·rcases lt_or_ge (((r-e)/2)) (1) with split2|split2
   ·linarith only[t4,t12,t16,split2]
   ·rcases t22 with t22|t22|t22
    ·linarith only[t0,t2,t4,t7,t9,t10,t12,t13,t15,t22,bad,split2]
    ·linarith only[t4,t6,t7,t9,t10,t11,t12,t13,t15,t22,height,bad,split2]
    ·rcases t20 with t20|t20|t20|t20
     ·linarith only[t0,t2,t9,t10,t12,t13,t16,t20,t22,height,bad,split2]
     ·linarith only[t20,t22,height]
     ·linarith only[t0,t2,t9,t10,t11,t12,t13,t16,t20,bad,split2]
     ·linarith only[t0,t2,t9,t11,t12,t13,t16,t20,t22,bad,split2]
 ·rcases t16 with t16|t16
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t9,t10,t13,t15,t16,t22,bad,split3]
    ·rcases lt_or_ge (i) (1) with split4|split4
     ·rcases t21 with t21|t21|t21
      ·linarith only[t0,t4,t7,t9,t10,t13,t15,t16,t21,t22,height,bad]
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t4,t9,t10,t12,t13,t14,t16,t21,t22,height,bad,split6]
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·rcases t19 with t19|t19|t19|t19
        ·linarith only[t0,t4,t7,t9,t10,t13,t16,t19,t21,t22,bad]
        ·linarith only[t12,t19,split3,split6]
        ·linarith only[t1,t4,t7,t9,t10,t13,t19,t21,t22,bad,split4]
        ·linarith only[t0,t9,t10,t12,t13,t16,t19,t21,t22,bad,split6]
     ·rcases lt_or_ge (((r-e)/2)) (0) with split5|split5
      ·linarith only[t4,t5,t12,split5]
      ·linarith only[t4,t7,t9,t10,t12,t13,t15,t16,t22,bad,split4,split5]
   ·linarith only[t0,t4,t7,t9,t10,t11,t13,t15,t16,t22,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·rcases lt_or_ge (e) (1) with split4|split4
     ·linarith only[t0,t5,t9,t10,t13,t14,t16,t20,t22,height,bad,split4]
     ·rcases lt_or_ge (i) (1) with split5|split5
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t4,t9,t10,t12,t13,t14,t16,t20,t22,height,bad,split6]
      ·linarith only[t4,t5,t9,t10,t13,t14,t16,t20,t22,height,bad,split5]
    ·linarith only[t20,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t16,t19,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t16,t19,t20,t22,bad,split4]
  ·rcases lt_or_ge (((r-e)/2)) (1) with split2|split2
   ·linarith only[t4,t12,t16,split2]
   ·rcases t17 with t17|t17|t17
    ·rcases t21 with t21|t21|t21
     ·linarith only[t0,t4,t7,t9,t10,t11,t13,t15,t17,t21,height,bad]
     ·linarith only[t0,t9,t10,t11,t12,t13,t16,t17,t21,height,bad,split2]
     ·linarith only[t0,t9,t10,t11,t12,t13,t16,t17,t21,height,bad,split2]
    ·rcases t22 with t22|t22|t22
     ·linarith only[t0,t2,t4,t7,t9,t10,t12,t13,t17,t22,bad,split2]
     ·linarith only[t1,t4,t7,t9,t10,t11,t13,t15,t17,t22,height,bad]
     ·rcases t20 with t20|t20|t20|t20
      ·linarith only[t0,t2,t9,t10,t12,t13,t16,t20,t22,height,bad,split2]
      ·linarith only[t20,t22,height]
      ·linarith only[t0,t2,t9,t10,t11,t12,t13,t16,t20,bad,split2]
      ·linarith only[t0,t2,t9,t11,t12,t13,t16,t20,t22,bad,split2]
    ·rcases t21 with t21|t21|t21
     ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13,t17,t21,height,bad]
     ·rcases t20 with t20|t20|t20|t20
      ·linarith only[t0,t2,t9,t10,t12,t13,t16,t20,t21,height,bad,split2]
      ·linarith only[t20,t21,height]
      ·linarith only[t0,t2,t9,t10,t11,t12,t13,t16,t20,bad,split2]
      ·linarith only[t0,t2,t9,t11,t12,t13,t16,t20,t21,bad,split2]
     ·rcases t22 with t22|t22|t22
      ·linarith only[t0,t2,t4,t7,t9,t10,t12,t13,t21,t22,bad,split2]
      ·linarith only[t21,t22,height]
      ·linarith only[t21,t22,height]

set_option maxHeartbeats 8500000 in
private theorem stationRate4_72case1 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) : 0≤stationRate4_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate4_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((4)*k+(25)*r+(-29)*e+(-18)*g+(30)*i+(-30)*v+(12)*D+(26)*e+(9)*c+(2)*x):=by clear * - neg;omega
 linarith only[t0,t2,t4,t6,t9,t10,t11,t13,t24,height,bad]

set_option maxHeartbeats 8500000 in
private theorem stationRate4_72case2 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) : 0≤stationRate4_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate4_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((4)*k+(25)*r+(-29)*e+(-18)*g+(30)*i+(-30)*v+(12)*D+(26)*e+(9)*c+(2)*x):=by clear * - neg;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·rcases t27 with t27|t27
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t10,t16,t17,t24,t25,t27,bad,split3]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·linarith only[t0,t7,t10,t12,t16,t17,t24,t25,t27,bad,split3,split4]
   ·linarith only[t0,t2,t4,t7,t10,t16,t17,t24,t25,t27,bad]
  ·linarith only[t17,t30,height]
  ·linarith only[t0,t2,t4,t5,t7,t10,t17,t24,t25,t30,height,bad]
 ·rcases t27 with t27|t27
  ·rcases t15 with t15|t15
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·rcases lt_or_ge (e) (1) with split5|split5
      ·linarith only[t0,t5,t7,t10,t16,t17,t24,t25,t27,bad,split5]
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t7,t10,t12,t16,t17,t24,t26,t27,bad,split5,split6]
     ·linarith only[t15,t17,height]
     ·linarith only[t0,t4,t5,t7,t10,t15,t17,t24,t25,t27,height,bad]
    ·linarith only[t2,t4,t7,t10,t15,t16,t24,t25,t26,t27,height,bad]
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t9,t10,t15,t24,t27,t30,bad,split3]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·linarith only[t0,t7,t9,t10,t12,t15,t24,t27,t30,bad,split3,split4]
  ·rcases t15 with t15|t15
   ·rcases t17 with t17|t17|t17
    ·linarith only[t0,t2,t4,t7,t10,t16,t17,t24,t25,t27,bad]
    ·linarith only[t15,t17,height]
    ·linarith only[t0,t2,t4,t7,t10,t15,t17,t24,t25,t27,height,bad]
   ·linarith only[t0,t2,t4,t7,t9,t10,t15,t24,t27,t30,bad]
 ·linarith only[t0,t2,t4,t7,t8,t9,t10,t13,t24,t25,t30,height,bad]
 ·rcases lt_or_ge (((r-e)/2)) (4) with split1|split1
  ·linarith only[t2,t4,t7,t9,t10,t12,t13,t24,t25,t30,height,bad,split1]
  ·linarith only[t0,t2,t7,t9,t10,t12,t14,t16,t24,t25,height,bad,split1]

set_option maxHeartbeats 8500000 in
private theorem stationRate4_72case3 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) : 0≤stationRate4_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate4_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((4)*k+(25)*r+(-29)*e+(-18)*g+(30)*i+(-30)*v+(12)*D+(26)*e+(9)*c+(2)*x):=by clear * - neg;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[t0,t4,t7,t8,t10,t11,t16,t18,t24,t25,t26,height,bad]
 ·linarith only[t0,t4,t7,t8,t9,t10,t13,t18,t24,t25,t26,height,bad]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge (((r-e)/2)) (6) with split2|split2
   ·rcases lt_or_ge (i) (1) with split3|split3
    ·linarith only[t1,t4,t7,t8,t12,t13,t18,t24,height,split2,split3]
    ·rcases lt_or_ge (e) (1) with split4|split4
     ·linarith only[t1,t2,t7,t8,t12,t13,t18,t24,height,split2,split4]
     ·rcases lt_or_ge (((r-e)/2)) (5) with split5|split5
      ·linarith only[t1,t2,t4,t7,t8,t12,t13,t18,t24,height,split5]
      ·linarith only[t7,t8,t10,t11,t12,t16,t18,t24,t27,height,bad,split3,split4,split5]
   ·linarith only[t0,t7,t8,t10,t11,t12,t14,t16,t18,t24,t27,height,bad,split2]
  ·rcases lt_or_ge (((r-e)/2)) (6) with split2|split2
   ·linarith only[t1,t4,t7,t9,t10,t11,t12,t13,t18,t24,t27,height,bad,split2]
   ·linarith only[t0,t2,t7,t10,t11,t12,t14,t16,t18,t24,t27,height,bad,split2]
 ·linarith only[t0,t4,t8,t9,t10,t11,t16,t18,t24,t25,t26,height,bad]

theorem stationRate4_72_good {h:ℤ} (height:h=4) : stationRate4_72.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact stationRate4_72case0 base cur height
 ·exact stationRate4_72case1 base cur height
 ·exact stationRate4_72case2 base cur height
 ·exact stationRate4_72case3 base cur height

/-- A rate retaining the order-three count at height 8.
It holds for the stationary and moving forms of the edge bill. -/
def stationRate8_72 : EdgeRate70 :=⟨12,76,-80,-54,111,-111,36,105,27,6⟩

set_option maxHeartbeats 8500000 in
private theorem stationRate8_72case0 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤stationRate8_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate8_72,if_neg hg]
 by_contra! neg
 have bad:0≤ -1-((12)*k+(76)*r+(-80)*e+(-54)*g+(111)*i+(-111)*v+(36)*D+(105)*0+(27)*c+(6)*x):=by clear * - neg;omega
 rcases t15 with t15|t15
 ·rcases t16 with t16|t16
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t9,t10,t13,t15,t16,t22,bad,split3]
    ·rcases t21 with t21|t21|t21
     ·linarith only[t2,t4,t6,t7,t9,t10,t13,t15,t21,t22,height,bad]
     ·linarith only[t0,t4,t5,t9,t10,t13,t14,t16,t21,t22,height,bad]
     ·rcases lt_or_ge (i) (1) with split5|split5
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t7,t9,t10,t12,t13,t16,t21,t22,bad,split6]
      ·linarith only[t4,t5,t7,t9,t10,t13,t16,t21,t22,bad,split5]
   ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13,t15,t22,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[t0,t4,t5,t9,t10,t13,t14,t16,t20,t22,height,bad]
    ·linarith only[t20,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
  ·rcases t21 with t21|t21|t21
   ·linarith only[t2,t4,t6,t7,t9,t10,t11,t13,t15,t21,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[t0,t2,t4,t9,t10,t13,t16,t20,t21,height,bad]
    ·linarith only[t20,t21,height]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·linarith only[t0,t2,t9,t10,t11,t12,t13,t16,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·linarith only[t0,t2,t9,t11,t12,t13,t16,t20,t21,bad,split4]
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·rcases t22 with t22|t22|t22
     ·linarith only[t0,t7,t9,t10,t13,t15,t16,t21,t22,bad,split3]
     ·linarith only[t21,t22,height]
     ·linarith only[t21,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·rcases t22 with t22|t22|t22
      ·linarith only[t0,t2,t7,t9,t10,t12,t13,t21,t22,bad,split4]
      ·linarith only[t21,t22,height]
      ·linarith only[t21,t22,height]
 ·rcases t16 with t16|t16
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·linarith only[t0,t5,t7,t9,t10,t13,t15,t16,t22,bad,split3]
    ·rcases lt_or_ge (i) (1) with split4|split4
     ·rcases t21 with t21|t21|t21
      ·linarith only[t0,t4,t7,t9,t10,t13,t15,t16,t21,t22,height,bad]
      ·linarith only[t0,t4,t5,t9,t10,t13,t14,t16,t21,t22,height,bad]
      ·rcases lt_or_ge (((r-e)/2)) (0) with split6|split6
       ·linarith only[t4,t5,t12,split6]
       ·linarith only[t0,t7,t9,t10,t12,t13,t16,t21,t22,bad,split6]
     ·linarith only[t4,t5,t7,t9,t10,t13,t15,t16,t22,bad,split4]
   ·linarith only[t0,t4,t7,t9,t10,t11,t13,t15,t16,t22,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[t0,t4,t5,t9,t10,t13,t14,t16,t20,t22,height,bad]
    ·linarith only[t20,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
      ·linarith only[t0,t4,t9,t10,t11,t13,t14,t16,t19,t20,bad]
      ·linarith only[t0,t9,t10,t11,t12,t13,t14,t16,t19,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (0) with split4|split4
     ·linarith only[t4,t5,t12,split4]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
      ·linarith only[t0,t4,t9,t11,t13,t14,t16,t19,t20,t22,bad]
      ·linarith only[t0,t9,t11,t12,t13,t14,t16,t19,t20,t22,bad,split4]
  ·rcases t21 with t21|t21|t21
   ·linarith only[t0,t2,t4,t7,t9,t10,t11,t13,t15,t21,height,bad]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[t0,t2,t4,t9,t10,t13,t16,t20,t21,height,bad]
    ·linarith only[t20,t21,height]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·linarith only[t0,t2,t9,t10,t11,t12,t13,t16,t20,bad,split4]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·linarith only[t0,t2,t9,t11,t12,t13,t16,t20,t21,bad,split4]
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·rcases t22 with t22|t22|t22
     ·linarith only[t0,t2,t7,t9,t10,t13,t16,t21,t22,bad,split3]
     ·linarith only[t21,t22,height]
     ·linarith only[t21,t22,height]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
     ·linarith only[t4,t12,t16,split4]
     ·rcases t22 with t22|t22|t22
      ·linarith only[t0,t2,t7,t9,t10,t12,t13,t21,t22,bad,split4]
      ·linarith only[t21,t22,height]
      ·linarith only[t21,t22,height]

set_option maxHeartbeats 8500000 in
private theorem stationRate8_72case1 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤stationRate8_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate8_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((12)*k+(76)*r+(-80)*e+(-54)*g+(111)*i+(-111)*v+(36)*D+(105)*e+(27)*c+(6)*x):=by clear * - neg;omega
 linarith only[t0,t2,t6,t9,t10,t11,t13,t14,t24,height,bad]

set_option maxHeartbeats 8500000 in
private theorem stationRate8_72case2 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤stationRate8_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate8_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((12)*k+(76)*r+(-80)*e+(-54)*g+(111)*i+(-111)*v+(36)*D+(105)*e+(27)*c+(6)*x):=by clear * - neg;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·rcases t27 with t27|t27
   ·linarith only[t0,t5,t7,t10,t14,t16,t17,t24,t25,t27,bad]
   ·linarith only[t0,t2,t7,t10,t14,t16,t17,t24,t25,t27,bad]
  ·linarith only[t17,t30,height]
  ·linarith only[t0,t2,t5,t7,t10,t14,t17,t24,t25,t30,height,bad]
 ·rcases t27 with t27|t27
  ·rcases t15 with t15|t15
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·linarith only[t0,t5,t7,t10,t14,t16,t17,t24,t25,t27,bad]
     ·linarith only[t15,t17,height]
     ·linarith only[t0,t5,t7,t10,t14,t15,t17,t24,t25,t27,height,bad]
    ·linarith only[t0,t7,t10,t14,t15,t16,t24,t25,t26,t27,height,bad]
   ·linarith only[t0,t5,t7,t9,t10,t14,t15,t24,t27,t30,bad]
  ·rcases t15 with t15|t15
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·linarith only[t0,t2,t7,t10,t14,t16,t17,t24,t26,t27,bad]
     ·linarith only[t15,t17,height]
     ·linarith only[t0,t2,t5,t7,t10,t14,t15,t17,t24,t25,height,bad]
    ·rcases t17 with t17|t17|t17
     ·linarith only[t0,t2,t7,t10,t14,t16,t17,t24,t25,t26,height,bad]
     ·linarith only[t15,t17,height]
     ·linarith only[t0,t2,t7,t10,t14,t15,t17,t24,t25,t26,height,bad]
   ·linarith only[t0,t2,t7,t9,t10,t14,t15,t24,t27,t30,bad]
 ·linarith only[t0,t2,t7,t8,t9,t10,t13,t14,t24,t25,t30,height,bad]
 ·linarith only[t0,t2,t7,t9,t10,t13,t14,t24,t25,t30,height,bad]

set_option maxHeartbeats 8500000 in
private theorem stationRate8_72case3 {i v k r e w g a c x D h:ℤ}
 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤stationRate8_72.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height;omega
 simp only [EdgeRate70.value,stationRate8_72,if_pos hg]
 by_contra! neg
 have bad:0≤ -1-((12)*k+(76)*r+(-80)*e+(-54)*g+(111)*i+(-111)*v+(36)*D+(105)*e+(27)*c+(6)*x):=by clear * - neg;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[t0,t1,t3,t7,t8,t10,t11,t16,t18,t24,t25,height,bad]
 ·linarith only[t0,t1,t3,t7,t8,t9,t10,t13,t18,t24,t25,height,bad]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge (((r-e)/2)) (12) with split2|split2
   ·rcases lt_or_ge (e) (1) with split3|split3
    ·rcases lt_or_ge (i) (1) with split4|split4
     ·linarith only[t1,t7,t8,t12,t13,t18,t24,height,split2,split3,split4]
     ·rcases lt_or_ge (((r-e)/2)) (11) with split5|split5
      ·linarith only[t1,t2,t7,t8,t12,t13,t18,t24,height,split3,split5]
      ·rcases t15 with t15|t15
       ·linarith only[t0,t7,t8,t10,t11,t14,t15,t16,t18,t24,t27,height,bad]
       ·linarith only[t3,t7,t8,t9,t10,t11,t12,t14,t15,t24,height,bad,split4,split5]
    ·rcases lt_or_ge (((r-e)/2)) (11) with split4|split4
     ·linarith only[t1,t4,t7,t8,t9,t10,t11,t12,t13,t18,t24,height,bad,split4]
     ·rcases t15 with t15|t15
      ·linarith only[t0,t7,t8,t10,t11,t14,t15,t16,t18,t24,t27,height,bad]
      ·linarith only[t0,t7,t8,t9,t10,t11,t12,t15,t24,t27,height,bad,split3,split4]
   ·linarith only[t0,t3,t7,t8,t10,t11,t12,t14,t16,t18,t24,height,bad,split2]
  ·rcases lt_or_ge (((r-e)/2)) (12) with split2|split2
   ·linarith only[t0,t4,t7,t9,t10,t11,t12,t13,t18,t24,t27,height,bad,split2]
   ·linarith only[t0,t3,t7,t10,t11,t12,t14,t16,t18,t24,t27,height,bad,split2]
 ·linarith only[t0,t1,t3,t8,t9,t10,t11,t16,t18,t24,t25,height,bad]

theorem stationRate8_72_good {h:ℤ} (height:h=8) : stationRate8_72.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact stationRate8_72case0 base cur height
 ·exact stationRate8_72case1 base cur height
 ·exact stationRate8_72case2 base cur height
 ·exact stationRate8_72case3 base cur height

theorem edgeAccount0x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=16)):EdgeLine0 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate0 (edgeRate0_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate0] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 refine ⟨by linarith only[low,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due stationRate4_72 (stationRate4_72_good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,stationRate4_72] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount1x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):EdgeLine1 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,bound68⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate1 (edgeRate1_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate1] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr bound68
 push_cast at cash ds low fee high
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow1_83 (auxRaterow1_83_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow1_83] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow2_42 (auxRaterow2_42_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow2_42] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due stationRate8_72 (stationRate8_72_good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,stationRate8_72] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount2x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=32 ∧ 18624≤y)):EdgeLine2 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate2 (edgeRate2_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate2] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 refine ⟨by linarith only[low,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow2_42 (auxRaterow2_42_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow2_42] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount3x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=64 ∧ y≤2560)):EdgeLine3 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate3 (edgeRate3_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate3] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow4_83 (auxRaterow4_83_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow4_83] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
