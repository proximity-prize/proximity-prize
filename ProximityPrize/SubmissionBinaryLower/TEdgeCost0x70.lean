import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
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
