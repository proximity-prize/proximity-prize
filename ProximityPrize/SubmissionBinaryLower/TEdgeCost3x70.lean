import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsTEdgeCost3x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site3case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate3.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate3,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 rcases t22 with t22|t22|t22
 ·rcases t16 with t16|t16
  ·linarith only[bad,t0,t10,t13,t16,t22,t3,t5,t6,t9]
  ·linarith only[bad,t0,t10,t13,t16,t2,t22,t3,t6,t9]
 ·rcases t15 with t15|t15
  ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t3,t6,t7,t9]
  ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t3,t7,t9]
 ·rcases t20 with t20|t20|t20|t20
  ·linarith only[bad,t0,t10,t13,t14,t2,t20,t22,t23,t3,t5,t9]
  ·linarith only[t20,t22,t23]
  ·rcases t16 with t16|t16
   ·linarith only[bad,t0,t10,t11,t13,t14,t16,t20,t3,t5,t9]
   ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t3,t9]
  ·rcases t16 with t16|t16
   ·linarith only[bad,t0,t11,t13,t14,t16,t20,t22,t3,t5,t9]
   ·linarith only[bad,t0,t11,t13,t16,t2,t20,t22,t3,t9]
private theorem site3case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate3.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site3case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate3.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 rcases t26 with t26|t26
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t31,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
   ·linarith only[hh3,t12,t4,t5]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
 ·rcases t30 with t30|t30|t30|t30
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
private theorem site3case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate3.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge r (45) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t3,t7,t8,t9]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t27,t28,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t27,t28,t7,t8,t9]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t27,t28,t7,t8]
     ·rcases lt_or_ge ((r-e)/2) (23) with hh6|hh6
      ·linarith only[bad,hh2,hh6,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem edgeRate3_good70 (height:h=16) : edgeRate3.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site3case0 base cur height
 ·exact site3case1 base cur height
 ·exact site3case2 base cur height
 ·exact site3case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost3x70

section ProofsTEdgeCost0x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site0case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) : 0≤edgeRate0.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,edgeRate0,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t22 with t22|t22|t22
  ·rcases t16 with t16|t16
   ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t22,t5,t6,t9]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t22,t23,t5,t9]
    ·linarith only[bad,t0,t10,t13,t16,t2,t20,t22,t23,t4,t9]
   ·linarith only[t20,t22,t23]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t5,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t22,t23,t5,t9]
private theorem site0case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) : 0≤edgeRate0.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,edgeRate0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 rcases t25 with t25|t25
 ·linarith only[bad,t0,t10,t11,t13,t14,t24,t25,t29,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t13,t2,t25,t29,t4,t6,t9]
private theorem site0case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) : 0≤edgeRate0.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,edgeRate0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t24,t25,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·rcases t27 with t27|t27
    ·rcases t15 with t15|t15
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t25,t26,t27,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t26,t27,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t25,t26,t31,t4,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases t29 with t29|t29
     ·linarith only[bad,t0,t10,t16,t2,t24,t28,t29,t30,t31,t4,t7]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
      ·linarith only[hh3,hh5,t12,t13,t30,t31,t4]
      ·rcases t15 with t15|t15
       ·linarith only[bad,t0,t10,t15,t16,t2,t24,t29,t30,t31,t4,t7]
       ·linarith only[bad,hh5,t0,t10,t12,t14,t15,t16,t2,t24,t29,t31,t7]
    ·linarith only[bad,hh3,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem site0case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) : 0≤edgeRate0.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,edgeRate0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (11) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (12) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t23,t24,t25,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·rcases t15 with t15|t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
      ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
       ·linarith only[hh3,hh6,t12,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t2,t23,t28,t7]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate0_good70 (height:h=4) : edgeRate0.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site0case0 base cur height
 ·exact site0case1 base cur height
 ·exact site0case2 base cur height
 ·exact site0case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost0x70

section ProofsMoreEdge72row1_72315
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow1_72315 : EdgeRate70 :=⟨30,185,-194,-132,270,-259,88,250,66,15⟩
private theorem siterow1_72315case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_72315.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x by
  simp only[EdgeRate70.value,auxRaterow1_72315,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases lt_or_ge k (24) with hh2|hh2
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t16,t23,t4,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh2,hh4,t0,t10,t11,t12,t13,t2,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t5,t7,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow1_72315case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_72315.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,auxRaterow1_72315,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow1_72315case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_72315.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,auxRaterow1_72315,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 rcases lt_or_ge w (9) with hh0|hh0
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t27 with t27|t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[hh3,t12,t4,t5]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
     ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
     ·linarith only[bad,hh3,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·rcases lt_or_ge r (15) with hh2|hh2
   ·rcases lt_or_ge D (18) with hh3|hh3
    ·linarith only[bad,hh0,hh2,hh3,t10,t13,t14,t2,t24,t25,t31,t9]
    ·rcases lt_or_ge ((r-e)/2) (7) with hh4|hh4
     ·rcases t30 with t30|t30|t30|t30
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t26,t31,t7]
       ·linarith only[t17,t30,t31]
       ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t26,t30,t31,t7]
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t26,t31,t7]
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t30,t31,t7]
       ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t26,t30,t31,t7]
      ·linarith only[bad,hh3,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
      ·linarith only[bad,hh2,hh3,hh4,t10,t12,t13,t2,t24,t30,t31,t7,t9]
     ·linarith only[bad,hh0,hh2,hh4,t0,t10,t12,t14,t16,t24,t25,t31,t9]
   ·linarith only[bad,hh0,hh2,t0,t10,t14,t16,t2,t24,t25,t31,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem siterow1_72315case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_72315.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,auxRaterow1_72315,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (22) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (23) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
      ·rcases t15 with t15|t15
       ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
       ·rcases t27 with t27|t27
        ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
        ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·rcases lt_or_ge k (20) with hh3|hh3
    ·linarith only[bad,hh1,hh2,hh3,t1,t10,t11,t13,t24,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,t10,t11,t14,t18,t2,t24,t28,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow1_72315_good70 (height:h=8) : auxRaterow1_72315.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow1_72315case0 base cur height
 ·exact siterow1_72315case1 base cur height
 ·exact siterow1_72315case2 base cur height
 ·exact siterow1_72315case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row1_72315

section ProofsMoreEdge72row2_72046
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow2_72046 : EdgeRate70 :=⟨18,118,-135,-79,270,-270,53,0,39,9⟩
private theorem siterow2_72046case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_72046.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,auxRaterow2_72046,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t0,t10,t11,t13,t15,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases lt_or_ge k (24) with hh2|hh2
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·rcases t19 with t19|t19|t19|t19
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t19,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t23,t9]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t16,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t23,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t7,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t7,t9]
    ·linarith only[bad,hh3,t0,t1,t10,t13,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow2_72046case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_72046.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,auxRaterow2_72046,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow2_72046case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_72046.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,auxRaterow2_72046,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge r (18) with hh1|hh1
  ·rcases lt_or_ge w (11) with hh2|hh2
   ·rcases lt_or_ge c (22) with hh3|hh3
    ·rcases t30 with t30|t30|t30|t30
     ·linarith only[hh3,t16,t30,t31]
     ·rcases t27 with t27|t27
      ·rcases t15 with t15|t15
       ·linarith only[hh3,t15,t16,t31]
       ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t31,t4,t7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases t15 with t15|t15
        ·linarith only[hh3,t15,t16,t31]
        ·linarith only[bad,hh6,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
     ·linarith only[hh1,hh2,t13,t30,t31,t8]
     ·rcases lt_or_ge k (7) with hh5|hh5
      ·linarith only[bad,hh5,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
      ·rcases lt_or_ge v (1) with hh6|hh6
       ·linarith only[bad,hh5,hh6,t0,t10,t13,t25,t30,t31,t4,t9]
       ·rcases lt_or_ge ((r-e)/2) (8) with hh7|hh7
        ·linarith only[hh6,hh7,t12,t13,t2,t30,t31,t4]
        ·rcases t29 with t29|t29
         ·linarith only[bad,hh1,t10,t16,t2,t24,t25,t29,t30,t31,t4,t7]
         ·linarith only[bad,hh7,t0,t10,t12,t16,t2,t24,t29,t30,t31,t4,t7]
    ·rcases t26 with t26|t26
     ·rcases t27 with t27|t27
      ·rcases t15 with t15|t15
       ·rcases t17 with t17|t17|t17
        ·rcases lt_or_ge w (1) with hh8|hh8
         ·linarith only[bad,hh0,hh8,t0,t10,t12,t16,t17,t24,t26,t27,t7]
         ·linarith only[bad,hh8,t0,t1,t10,t16,t17,t24,t26,t4,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,hh0,t0,t10,t12,t15,t17,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t24,t26,t27,t31,t4,t7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases t15 with t15|t15
        ·rcases t17 with t17|t17|t17
         ·rcases lt_or_ge w (1) with hh9|hh9
          ·linarith only[bad,hh6,hh9,t0,t10,t12,t14,t16,t17,t24,t26,t4]
          ·linarith only[bad,hh6,hh9,t0,t10,t12,t16,t17,t24,t26,t4,t7]
         ·linarith only[t15,t17,t31]
         ·linarith only[bad,hh6,t0,t10,t12,t15,t17,t2,t24,t26,t31,t4,t7]
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t15,t2,t24,t26,t31,t4,t7]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh3,t0,t10,t17,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,t0,t10,t13,t17,t2,t24,t25,t26,t31,t4,t7]
   ·linarith only[bad,hh1,hh2,t0,t10,t16,t24,t25,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem siterow2_72046case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_72046.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,auxRaterow2_72046,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge i (1) with hh1|hh1
  ·rcases lt_or_ge r (23) with hh2|hh2
   ·linarith only[hh1,hh2,t1,t13,t18,t24,t28,t7,t8]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t13,t14,t18,t23,t24,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t28,t4,t7,t8]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh2,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
      ·rcases lt_or_ge ((r-e)/2) (12) with hh6|hh6
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
  ·linarith only[bad,hh1,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem auxRaterow2_72046_good70 (height:h=8) : auxRaterow2_72046.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow2_72046case0 base cur height
 ·exact siterow2_72046case1 base cur height
 ·exact siterow2_72046case2 base cur height
 ·exact siterow2_72046case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row2_72046

section ProofsTEdgeCost1x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site1case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t22 with t22|t22|t22
  ·rcases t16 with t16|t16
   ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t22,t5,t6,t9]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·rcases lt_or_ge k (24) with hh2|hh2
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t22,t23,t5,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t22,t23,t4,t9]
    ·linarith only[t20,t22,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t5,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t22,t5,t9]
     ·linarith only[bad,t0,t11,t13,t16,t2,t20,t22,t4,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t16,t23,t5,t9]
    ·rcases t20 with t20|t20|t20|t20
     ·linarith only[bad,hh2,t0,t10,t13,t16,t2,t20,t4,t9]
     ·linarith only[t20,t22,t23]
     ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t4,t9]
     ·linarith only[bad,hh2,t0,t11,t13,t16,t2,t20,t23,t4,t9]
private theorem site1case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site1case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge r (16) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t5,t7]
     ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem site1case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate1.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (22) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh2|hh2
   ·linarith only[hh1,hh2,t12,t4]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases lt_or_ge r (23) with hh4|hh4
     ·linarith only[hh3,hh4,t1,t13,t18,t24,t28,t7,t8]
     ·rcases t23 with t23|t23|t23|t23
      ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
      ·linarith only[bad,hh4,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
      ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
      ·rcases t27 with t27|t27
       ·rcases t15 with t15|t15
        ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
        ·linarith only[bad,hh4,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
       ·rcases lt_or_ge ((r-e)/2) (12) with hh7|hh7
        ·linarith only[bad,hh7,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
        ·linarith only[bad,hh7,t0,t10,t11,t12,t14,t16,t18,t2,t24,t27,t28,t7]
    ·linarith only[bad,hh2,hh3,t10,t11,t12,t13,t18,t2,t24,t28,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate1_good70 (height:h=8) : edgeRate1.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site1case0 base cur height
 ·exact site1case1 base cur height
 ·exact site1case2 base cur height
 ·exact site1case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow1_83 : EdgeRate70 :=⟨8,51,-54,-36,75,-71,24,70,18,4⟩
private theorem siterow1_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x by
  simp only[EdgeRate70.value,auxRaterow1_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases lt_or_ge k (24) with hh2|hh2
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
      ·linarith only[hh7,t12,t16,t4]
      ·linarith only[bad,hh7,t0,t11,t12,t13,t16,t2,t20,t21,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·rcases t19 with t19|t19|t19|t19
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t19,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t16,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow1_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,auxRaterow1_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow1_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,auxRaterow1_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge r (15) with hh0|hh0
 ·rcases lt_or_ge w (9) with hh1|hh1
  ·rcases t26 with t26|t26
   ·rcases t30 with t30|t30|t30|t30
    ·rcases t17 with t17|t17|t17
     ·rcases t27 with t27|t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
     ·linarith only[hh4,t12,t4,t5]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
   ·rcases t30 with t30|t30|t30|t30
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t26,t30,t31,t7]
    ·linarith only[hh0,hh1,t13,t30,t31,t8]
    ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem siterow1_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow1_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,auxRaterow1_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (22) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (23) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t16,t18,t24,t27,t28,t7,t8]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
     ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow1_83_good70 (height:h=8) : auxRaterow1_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow1_83case0 base cur height
 ·exact siterow1_83case1 base cur height
 ·exact siterow1_83case2 base cur height
 ·exact siterow1_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost1x70

section ProofsTEdgeCost2x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site2case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,edgeRate2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (25) with hh3|hh3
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
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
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
private theorem site2case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,edgeRate2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site2case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,edgeRate2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge r (16) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t26 with t26|t26
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[bad,hh0,hh5,t10,t12,t16,t17,t24,t25,t26,t7]
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t26,t27,t4]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·rcases t27 with t27|t27
    ·rcases t15 with t15|t15
     ·rcases t26 with t26|t26
      ·rcases t17 with t17|t17|t17
       ·rcases lt_or_ge w (1) with hh7|hh7
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t16,t17,t24,t26,t27]
        ·linarith only[bad,hh0,hh7,t1,t10,t12,t16,t17,t24,t26,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t15,t17,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t0,t10,t15,t16,t24,t25,t26,t27,t31,t4,t7]
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t15,t16,t24,t30,t5,t7]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t15,t16,t27,t30,t4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t15 with t15|t15
      ·rcases t17 with t17|t17|t17
       ·rcases t26 with t26|t26
        ·linarith only[bad,hh4,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,hh4,t0,t10,t12,t15,t17,t2,t24,t25,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem site2case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤edgeRate2.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,edgeRate2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (22) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh2|hh2
   ·linarith only[hh1,hh2,t12,t4]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t12,t14,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·rcases t27 with t27|t27
     ·rcases t15 with t15|t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·rcases lt_or_ge ((r-e)/2) (12) with hh6|hh6
      ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh6,t0,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate2_good70 (height:h=8) : edgeRate2.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site2case0 base cur height
 ·exact site2case1 base cur height
 ·exact site2case2 base cur height
 ·exact site2case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow2_42 : EdgeRate70 :=⟨518,3482,-4000,-2329,4000,-4000,1553,0,1165,259⟩
private theorem siterow2_42case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_42.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,auxRaterow2_42,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases lt_or_ge k (24) with hh2|hh2
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t23,t9]
     ·linarith only[bad,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·rcases t19 with t19|t19|t19|t19
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·rcases t16 with t16|t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow2_42case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_42.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,auxRaterow2_42,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow2_42case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_42.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,auxRaterow2_42,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·rcases t26 with t26|t26
    ·rcases lt_or_ge w (1) with hh5|hh5
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t24,t26,t27,t31]
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,hh0,hh5,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
    ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,hh0,t0,t10,t12,t17,t2,t24,t25,t30,t31,t4,t7]
  ·rcases lt_or_ge w (1) with hh3|hh3
   ·rcases t27 with t27|t27
    ·rcases t26 with t26|t26
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t27,t30,t31]
      ·linarith only[bad,hh0,t0,t10,t12,t17,t24,t25,t27,t30,t31,t4,t7]
     ·linarith only[bad,hh3,t10,t16,t24,t25,t26,t27,t30,t31,t4]
    ·rcases t15 with t15|t15
     ·rcases t17 with t17|t17|t17
      ·rcases t26 with t26|t26
       ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
       ·linarith only[bad,hh3,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t31,t4,t7]
   ·rcases t15 with t15|t15
    ·rcases t17 with t17|t17|t17
     ·rcases t26 with t26|t26
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
    ·linarith only[bad,hh0,hh3,t1,t10,t12,t15,t16,t24,t30,t31,t4,t7]
  ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow2_42case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤auxRaterow2_42.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,auxRaterow2_42,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (22) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh2|hh2
   ·linarith only[hh1,hh2,t12,t4]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t12,t13,t18,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·rcases t27 with t27|t27
     ·rcases t15 with t15|t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·rcases lt_or_ge r (24) with hh6|hh6
      ·linarith only[bad,hh6,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh6,t0,t10,t11,t16,t18,t2,t24,t27,t28,t4,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow2_42_good70 (height:h=8) : auxRaterow2_42.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow2_42case0 base cur height
 ·exact siterow2_42case1 base cur height
 ·exact siterow2_42case2 base cur height
 ·exact siterow2_42case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost2x70
