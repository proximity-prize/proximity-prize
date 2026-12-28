import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost3x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·obtain t16|t16:=t16
  ·linarith only[bad,t0,t10,t13,t16,t22,t3,t5,t6,t9]
  ·linarith only[bad,t0,t10,t13,t16,t2,t22,t3,t6,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t3,t6,t7,t9]
  ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t3,t7,t9]
 ·obtain t20|t20|t20|t20:=t20
  ·linarith only[bad,t0,t10,t13,t14,t2,t20,t22,t23,t3,t5,t9]
  ·linarith only[t20,t22,t23]
  ·obtain t16|t16:=t16
   ·linarith only[bad,t0,t10,t11,t13,t14,t16,t20,t3,t5,t9]
   ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t3,t9]
  ·obtain t16|t16:=t16
   ·linarith only[bad,t0,t11,t13,t14,t16,t20,t22,t3,t5,t9]
   ·linarith only[bad,t0,t11,t13,t16,t2,t20,t22,t3,t9]
private theorem uDM1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDM2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain t26|t26:=t26
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t31,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
 ·obtain t30|t30|t30|t30:=t30
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
private theorem uDM3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 45
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t3,t7,t8,t9]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t27,t28,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t27,t28,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t27,t28,t7,t8]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh2,hh6,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uB9T (height:h=16) : uyL.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM0 base cur height
 ·exact uDM1 base cur height
 ·exact uDM2 base cur height
 ·exact uDM3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost3x70

section ProofsTEdgeCost0x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t22|t22|t22:=t22
  ·obtain t16|t16:=t16
   ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t22,t5,t6,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t22,t23,t5,t9]
    ·linarith only[bad,t0,t10,t13,t16,t2,t20,t22,t23,t4,t9]
   ·linarith only[t20,t22,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t5,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t22,t23,t5,t9]
private theorem uDMR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 ·linarith only[bad,t0,t10,t11,t13,t14,t24,t25,t29,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t13,t2,t25,t29,t4,t6,t9]
private theorem uDMS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t24,t25,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t25,t26,t27,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t26,t27,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t25,t26,t31,t4,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·obtain t29|t29:=t29
     ·linarith only[bad,t0,t10,t16,t2,t24,t28,t29,t30,t31,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 4
      ·linarith only[hh3,hh5,t12,t13,t30,t31,t4]
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,t10,t15,t16,t2,t24,t29,t30,t31,t4,t7]
       ·linarith only[bad,hh5,t0,t10,t12,t14,t15,t16,t2,t24,t29,t31,t7]
    ·linarith only[bad,hh3,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDMT (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) : 0≤uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-4 ∧ 0≤4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 11
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 12
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t23,t24,t25,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 6
       ·linarith only[hh3,hh6,t12,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t2,t23,t28,t7]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9K (height:h=4) : uyC.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMQ base cur height
 ·exact uDMR base cur height
 ·exact uDMS base cur height
 ·exact uDMT base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost0x70

section ProofsMoreEdge72row1_72315
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxo : EdgeRate70 :=⟨30,185,-194,-132,270,-259,88,250,66,15⟩
private theorem uDOz (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t16,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh2,hh4,t0,t10,t11,t12,t13,t2,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t5,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDO0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDO1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 9
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh3,t12,t4,t5]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
     ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
     ·linarith only[bad,hh3,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge r 15
   ·obtain hh3|hh3:=lt_or_ge D 18
    ·linarith only[bad,hh0,hh2,hh3,t10,t13,t14,t2,t24,t25,t31,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 7
     ·obtain t30|t30|t30|t30:=t30
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t26,t31,t7]
       ·linarith only[t17,t30,t31]
       ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t26,t30,t31,t7]
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t26,t31,t7]
       ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t30,t31,t7]
       ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t26,t30,t31,t7]
      ·linarith only[bad,hh3,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
      ·linarith only[bad,hh2,hh3,hh4,t10,t12,t13,t2,t24,t30,t31,t7,t9]
     ·linarith only[bad,hh0,hh2,hh4,t0,t10,t12,t14,t16,t24,t25,t31,t9]
   ·linarith only[bad,hh0,hh2,t0,t10,t14,t16,t2,t24,t25,t31,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem uDO2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 23
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 12
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
        ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 20
    ·linarith only[bad,hh1,hh2,hh3,t1,t10,t11,t13,t24,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,t10,t11,t14,t18,t2,t24,t28,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUS (height:h=8) : uxo.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOz base cur height
 ·exact uDO0 base cur height
 ·exact uDO1 base cur height
 ·exact uDO2 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row1_72315

section ProofsMoreEdge72row2_72046
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvG : EdgeRate70 :=⟨18,118,-135,-79,270,-270,53,0,39,9⟩
private theorem uDPB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t0,t10,t11,t13,t15,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t19,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t23,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t16,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t23,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t7,t9]
    ·linarith only[bad,hh3,t0,t1,t10,t13,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDPC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDPD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 18
  ·obtain hh2|hh2:=lt_or_ge w 11
   ·obtain hh3|hh3:=lt_or_ge c 22
    ·obtain t30|t30|t30|t30:=t30
     ·linarith only[hh3,t16,t30,t31]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[hh3,t15,t16,t31]
       ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t31,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t15|t15:=t15
        ·linarith only[hh3,t15,t16,t31]
        ·linarith only[bad,hh6,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
     ·linarith only[hh1,hh2,t13,t30,t31,t8]
     ·obtain hh5|hh5:=lt_or_ge k 7
      ·linarith only[bad,hh5,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
      ·obtain hh6|hh6:=lt_or_ge v 1
       ·linarith only[bad,hh5,hh6,t0,t10,t13,t25,t30,t31,t4,t9]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 8
        ·linarith only[hh6,hh7,t12,t13,t2,t30,t31,t4]
        ·obtain t29|t29:=t29
         ·linarith only[bad,hh1,t10,t16,t2,t24,t25,t29,t30,t31,t4,t7]
         ·linarith only[bad,hh7,t0,t10,t12,t16,t2,t24,t29,t30,t31,t4,t7]
    ·obtain t26|t26:=t26
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·obtain t17|t17|t17:=t17
        ·obtain hh8|hh8:=lt_or_ge w 1
         ·linarith only[bad,hh0,hh8,t0,t10,t12,t16,t17,t24,t26,t27,t7]
         ·linarith only[bad,hh8,t0,t1,t10,t16,t17,t24,t26,t4,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,hh0,t0,t10,t12,t15,t17,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t24,t26,t27,t31,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t15|t15:=t15
        ·obtain t17|t17|t17:=t17
         ·obtain hh9|hh9:=lt_or_ge w 1
          ·linarith only[bad,hh6,hh9,t0,t10,t12,t14,t16,t17,t24,t26,t4]
          ·linarith only[bad,hh6,hh9,t0,t10,t12,t16,t17,t24,t26,t4,t7]
         ·linarith only[t15,t17,t31]
         ·linarith only[bad,hh6,t0,t10,t12,t15,t17,t2,t24,t26,t31,t4,t7]
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t15,t2,t24,t26,t31,t4,t7]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh3,t0,t10,t17,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,t0,t10,t13,t17,t2,t24,t25,t26,t31,t4,t7]
   ·linarith only[bad,hh1,hh2,t0,t10,t16,t24,t25,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem uDPE (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge i 1
  ·obtain hh2|hh2:=lt_or_ge r 23
   ·linarith only[hh1,hh2,t1,t13,t18,t24,t28,t7,t8]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t13,t14,t18,t23,t24,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t28,t4,t7,t8]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh2,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 12
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
  ·linarith only[bad,hh1,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem uApa (height:h=8) : uvG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPB base cur height
 ·exact uDPC base cur height
 ·exact uDPD base cur height
 ·exact uDPE base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row2_72046

section ProofsTEdgeCost1x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMs (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t22|t22|t22:=t22
  ·obtain t16|t16:=t16
   ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t22,t5,t6,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    ·linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t22,t23,t5,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t22,t23,t4,t9]
    ·linarith only[t20,t22,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t5,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t22,t5,t9]
     ·linarith only[bad,t0,t11,t13,t16,t2,t20,t22,t4,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t16,t23,t5,t9]
    ·obtain t20|t20|t20|t20:=t20
     ·linarith only[bad,hh2,t0,t10,t13,t16,t2,t20,t4,t9]
     ·linarith only[t20,t22,t23]
     ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t4,t9]
     ·linarith only[bad,hh2,t0,t11,t13,t16,t2,t20,t23,t4,t9]
private theorem uDMt (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMu (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 16
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t5,t7]
     ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem uDMv (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·obtain hh4|hh4:=lt_or_ge r 23
     ·linarith only[hh3,hh4,t1,t13,t18,t24,t28,t7,t8]
     ·obtain t23|t23|t23|t23:=t23
      ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
      ·linarith only[bad,hh4,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
      ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
      ·obtain t27|t27:=t27
       ·obtain t15|t15:=t15
        ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
        ·linarith only[bad,hh4,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 12
        ·linarith only[bad,hh7,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
        ·linarith only[bad,hh7,t0,t10,t11,t12,t14,t16,t18,t2,t24,t27,t28,t7]
    ·linarith only[bad,hh2,hh3,t10,t11,t12,t13,t18,t2,t24,t28,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9R (height:h=8) : uyD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMs base cur height
 ·exact uDMt base cur height
 ·exact uDMu base cur height
 ·exact uDMv base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxp : EdgeRate70 :=⟨8,51,-54,-36,75,-71,24,70,18,4⟩
private theorem uDO3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
     ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh7,t12,t16,t4]
      ·linarith only[bad,hh7,t0,t11,t12,t13,t16,t2,t20,t21,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t19,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t16,t4]
       ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t16,t19,t2,t20,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDO4 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDO5 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 15
 ·obtain hh1|hh1:=lt_or_ge w 9
  ·obtain t26|t26:=t26
   ·obtain t30|t30|t30|t30:=t30
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
     ·linarith only[hh4,t12,t4,t5]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t26,t30,t31,t7]
    ·linarith only[hh0,hh1,t13,t30,t31,t8]
    ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem uDO6 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 23
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 12
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t16,t18,t24,t27,t28,t7,t8]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
     ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUT (height:h=8) : uxp.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO3 base cur height
 ·exact uDO4 base cur height
 ·exact uDO5 base cur height
 ·exact uDO6 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost1x70

section ProofsTEdgeCost2x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 25
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDMx (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMy (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 16
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t26|t26:=t26
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·linarith only[bad,hh0,hh5,t10,t12,t16,t17,t24,t25,t26,t7]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t26,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t16,t17,t24,t26,t27]
        ·linarith only[bad,hh0,hh7,t1,t10,t12,t16,t17,t24,t26,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t15,t17,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t0,t10,t15,t16,t24,t25,t26,t27,t31,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t15,t16,t24,t30,t5,t7]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t15,t16,t27,t30,t4]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain t17|t17|t17:=t17
       ·obtain t26|t26:=t26
        ·linarith only[bad,hh4,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,hh4,t0,t10,t12,t15,t17,t2,t24,t25,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem uDMz (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t12,t14,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 12
      ·linarith only[bad,hh6,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh6,t0,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9S (height:h=8) : uyK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMw base cur height
 ·exact uDMx base cur height
 ·exact uDMy base cur height
 ·exact uDMz base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvF : EdgeRate70 :=⟨518,3482,-4000,-2329,4000,-4000,1553,0,1165,259⟩
private theorem uDO7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh2,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t23,t9]
     ·linarith only[bad,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,hh0,hh2,t0,t10,t12,t13,t2,t20,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,t20,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDO8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDO9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain hh5|hh5:=lt_or_ge w 1
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t24,t26,t27,t31]
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,hh0,hh5,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
    ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,hh0,t0,t10,t12,t17,t2,t24,t25,t30,t31,t4,t7]
  ·obtain hh3|hh3:=lt_or_ge w 1
   ·obtain t27|t27:=t27
    ·obtain t26|t26:=t26
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t27,t30,t31]
      ·linarith only[bad,hh0,t0,t10,t12,t17,t24,t25,t27,t30,t31,t4,t7]
     ·linarith only[bad,hh3,t10,t16,t24,t25,t26,t27,t30,t31,t4]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t26|t26:=t26
       ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
       ·linarith only[bad,hh3,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t31,t4,t7]
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
    ·linarith only[bad,hh0,hh3,t1,t10,t12,t15,t16,t24,t30,t31,t4,t7]
  ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDPA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) : 0≤uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-8 ∧ 0≤8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t0,t10,t12,t13,t18,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,t10,t11,t15,t16,t18,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge r 24
      ·linarith only[bad,hh6,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh6,t0,t10,t11,t16,t18,t2,t24,t27,t28,t4,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uApZ (height:h=8) : uvF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO7 base cur height
 ·exact uDO8 base cur height
 ·exact uDO9 base cur height
 ·exact uDPA base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost2x70
