import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsMoreEdge72row15_72275
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow15_72275 : EdgeRate70 :=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem siterow15_72275case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_72275.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,auxRaterow15_72275,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 rcases t22 with t22|t22|t22
 ·omega
 ·rcases t15 with t15|t15
  ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
  ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
 ·rcases t20 with t20|t20|t20|t20
  ·linarith only[bad,t0,t10,t13,t14,t2,t20,t22,t23,t4,t5,t9]
  ·linarith only[t20,t22,t23]
  ·omega
  ·omega
private theorem siterow15_72275case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_72275.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,auxRaterow15_72275,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow15_72275case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_72275.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,auxRaterow15_72275,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·omega
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
 ·rcases t15 with t15|t15
  ·omega
  ·omega
 ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow15_72275case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_72275.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,auxRaterow15_72275,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·have hr:6*g-10*h≤5*r+3*i:=by clear * - t7 t18 t24 t8 t1;omega
   have hk:2*g-r≤2*k+3*i:=by clear * - t7 t24 t8 t1;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·linarith only[lo,hr,hk,bad,t10,t11,t13,t27,t28,t4,t9]
   rcases le_or_gt e (0:ℤ) with low|low
   ·linarith only[low,hr,hk,bad,t0,t10,t11,t13,t27,t28,t9]
   have rplus:6*g-10*h+1≤5*r:=by clear * - hr lo low t4 t12;omega
   have kplus:2*g-r+1≤2*k:=by clear * - hk lo low t4 t12;omega
   linarith only[rplus,kplus,bad,t0,t10,t11,t13,t27,t28,t4,t9]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow15_72275_good70 (height:256≤h) : auxRaterow15_72275.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow15_72275case0 base cur height
 ·exact siterow15_72275case1 base cur height
 ·exact siterow15_72275case2 base cur height
 ·exact siterow15_72275case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275

section ProofsEdgeRefund13x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund13x72 : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund13x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund13x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund13x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund13x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund13x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund13x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund13x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund13x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund13x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·linarith only[bad,floor,hh0,t10,t12,t14,t16,t17,t2,t30,t31,t4,t7]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund13x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund13x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund13x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRefund13x72_good (height:h=128) : edgeRefund13x72.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund13x72case0 base cur height pos floor
 ·exact edgeRefund13x72case1 base cur height pos floor
 ·exact edgeRefund13x72case2 base cur height pos floor
 ·exact edgeRefund13x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72

section ProofsTEdgeCost13x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site13case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate13.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,edgeRate13,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (385) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·rcases lt_or_ge k (129) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem site13case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate13.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,edgeRate13,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site13case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate13.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,edgeRate13,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·linarith only[bad,t0,t10,t14,t16,t24,t25,t30,t31,t4,t5,t7]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·rcases t15 with t15|t15
    ·linarith only[bad,hh2,t10,t15,t16,t2,t24,t25,t31,t4,t5,t7]
    ·linarith only[bad,hh1,hh2,t0,t10,t12,t15,t16,t24,t30,t5,t7]
   ·rcases t27 with t27|t27
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t15,t16,t24,t25,t27,t31,t4,t5,t7]
     ·linarith only[bad,hh1,hh2,t0,t10,t12,t15,t16,t27,t30,t4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t15 with t15|t15
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t25,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t9]
private theorem site13case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate13.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,edgeRate13,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·linarith only[bad,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t8,t9]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate13_good70 (height:h=128) : edgeRate13.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site13case0 base cur height
 ·exact site13case1 base cur height
 ·exact site13case2 base cur height
 ·exact site13case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70

section ProofsEdgeRefund12x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund12x72 : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund12x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund12x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund12x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,floor,pos,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund12x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund12x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund12x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund12x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund12x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund12x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·linarith only[bad,pos,t0,t10,t16,t17,t2,t27,t30,t4]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund12x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund12x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund12x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (359) with hh2|hh2
  ·linarith only[bad,hh2,pos,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
  ·rcases t27 with t27|t27
   ·linarith only[bad,hh2,pos,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
   ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8]
theorem edgeRefund12x72_good (height:h=128) : edgeRefund12x72.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund12x72case0 base cur height pos floor
 ·exact edgeRefund12x72case1 base cur height pos floor
 ·exact edgeRefund12x72case2 base cur height pos floor
 ·exact edgeRefund12x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72

section ProofsEdgeRefund14x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund14x72 : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund14x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund14x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund14x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,floor,pos,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund14x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund14x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund14x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund14x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund14x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund14x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·linarith only[bad,pos,t0,t10,t16,t17,t2,t27,t30,t4]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund14x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund14x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund14x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge e (1) with hh1|hh1
  ·linarith only[bad,hh1,pos,t0,t10,t11,t13,t14,t18,t24,t7,t8,t9]
  ·rcases lt_or_ge ((r-e)/2) (358) with hh2|hh2
   ·linarith only[hh2,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh1,hh2,pos,t0,t10,t11,t12,t16,t18,t24,t27,t28,t7,t8]
    ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8]
theorem edgeRefund14x72_good (height:h=256) : edgeRefund14x72.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund14x72case0 base cur height pos floor
 ·exact edgeRefund14x72case1 base cur height pos floor
 ·exact edgeRefund14x72case2 base cur height pos floor
 ·exact edgeRefund14x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72

section ProofsMoreEdge72row15_75231
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow15_75231 : EdgeRate70 :=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem siterow15_75231case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_75231.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,auxRaterow15_75231,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 rcases lt_or_ge D (0) with hh0|hh0
 ·rcases t22 with t22|t22|t22
  ·linarith only[hh0,t22]
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t22,t23,t4,t5,t9]
   ·linarith only[t20,t22,t23]
   ·linarith only[bad,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,t20,t22,t23,t4,t5,t9]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases t21 with t21|t21|t21
   ·rcases t15 with t15|t15
    ·linarith only[bad,hh0,t10,t13,t15,t2,t21,t23,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,t10,t13,t15,t2,t21,t23,t4,t7,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t21,t23,t4,t5,t9]
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t16,t21,t7,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh0,hh3,hh5,t0,t10,t12,t13,t2,t21,t7,t9]
    ·linarith only[bad,hh0,hh1,hh3,t10,t12,t13,t2,t21,t4,t7,t9]
private theorem siterow15_75231case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_75231.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,auxRaterow15_75231,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow15_75231case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_75231.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,auxRaterow15_75231,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·linarith only[bad,hh0,hh4,t10,t12,t14,t16,t17,t24,t26,t5,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases lt_or_ge k (3) with hh7|hh7
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t14,t16,t17,t24,t26,t7]
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t16,t17,t2,t26,t4]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t15 with t15|t15
    ·rcases t17 with t17|t17|t17
     ·rcases lt_or_ge e (1) with hh5|hh5
      ·linarith only[bad,hh5,t0,t10,t14,t16,t17,t24,t25,t5,t7]
      ·rcases lt_or_ge w (1) with hh6|hh6
       ·rcases t27 with t27|t27
        ·linarith only[bad,hh0,hh5,hh6,t0,t10,t12,t16,t17,t24,t26,t27]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·linarith only[hh8,t12,t27,t4]
         ·linarith only[bad,hh6,hh8,t0,t10,t12,t14,t16,t17,t2,t24,t26]
       ·linarith only[bad,hh0,hh6,t10,t12,t16,t17,t2,t24,t26,t4,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t24,t25,t31,t4,t5,t7]
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·linarith only[bad,hh0,hh4,t10,t12,t14,t15,t16,t24,t30,t5,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t15,t16,t27,t30,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases lt_or_ge k (3) with hh7|hh7
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t14,t15,t16,t24,t30,t7]
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t15,t16,t2,t30,t4]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow15_75231case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_75231.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,auxRaterow15_75231,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t2,t24,t25,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem auxRaterow15_75231_good70 (height:256≤h) : auxRaterow15_75231.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow15_75231case0 base cur height
 ·exact siterow15_75231case1 base cur height
 ·exact siterow15_75231case2 base cur height
 ·exact siterow15_75231case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
