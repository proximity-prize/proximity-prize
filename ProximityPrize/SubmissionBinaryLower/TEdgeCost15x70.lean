import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site15case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤edgeRate15.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,edgeRate15,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge D (0) with hh0|hh0
 ·rcases t22 with t22|t22|t22
  ·linarith only[hh0,t22]
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[hh2,t12,t4,t5]
   ·rcases t16 with t16|t16
    ·rcases t20 with t20|t20|t20|t20
     ·linarith only[bad,t0,t10,t13,t14,t16,t20,t22,t23,t4,t5,t9]
     ·linarith only[t20,t22,t23]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,t16,t19,t20,t22,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·rcases t20 with t20|t20|t20|t20
      ·linarith only[bad,t0,t10,t13,t14,t16,t2,t20,t22,t23,t4,t9]
      ·linarith only[t20,t22,t23]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t22,t9]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases t21 with t21|t21|t21
   ·rcases t15 with t15|t15
    ·linarith only[bad,hh0,t10,t13,t15,t2,t21,t23,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,t10,t13,t15,t2,t21,t23,t4,t7,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t21,t23,t4,t5,t9]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t21,t5,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t16,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t13,t16,t2,t21,t9]
private theorem site15case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤edgeRate15.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,edgeRate15,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site15case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤edgeRate15.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,edgeRate15,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge D (630) with hh0|hh0
 ·linarith only[bad,hh0,t0,t10,t13,t2,t24,t25,t31,t4,t7,t9]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[hh2,t12,t4,t5]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·linarith only[bad,hh2,hh4,t0,t10,t12,t16,t17,t24,t30,t5,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh2,hh4,t0,t10,t12,t16,t17,t27,t30,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t30,t4,t7]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t4,t7,t9]
private theorem site15case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤edgeRate15.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,edgeRate15,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate15_good70 (height:256≤h) : edgeRate15.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site15case0 base cur height
 ·exact site15case1 base cur height
 ·exact site15case2 base cur height
 ·exact site15case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
