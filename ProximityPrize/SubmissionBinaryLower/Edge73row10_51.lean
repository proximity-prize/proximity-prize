import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsEdge73row10_51
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edge73row10_51 : EdgeRate70 :=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edge73row10_51case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row10_51.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,edge73row10_51,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases t19 with t19|t19|t19|t19
    ·rcases t16 with t16|t16
     ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t19,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[t16,t19]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t4,t9]
     ·linarith only[t16,t19]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t19,t2,t20,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem edge73row10_51case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row10_51.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,edge73row10_51,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem edge73row10_51case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row10_51.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,edge73row10_51,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
 ·rcases t17 with t17|t17|t17
  ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
  ·linarith only[bad,t0,t10,t14,t16,t17,t24,t30,t31,t4,t5,t7]
  ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem edge73row10_51case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row10_51.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,edge73row10_51,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t10,t11,t14,t16,t18,t2,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t10,t13,t14,t18,t2,t24,t25,t28,t3,t7,t8,t9]
 ·linarith only[bad,t10,t11,t13,t14,t18,t2,t24,t28,t3,t7,t8,t9]
 ·linarith only[bad,t10,t11,t14,t16,t18,t2,t24,t25,t28,t3,t8,t9]
theorem edge73row10_51_good (height:h=64) : edge73row10_51.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge73row10_51case0 base cur height pos floor
 ·exact edge73row10_51case1 base cur height pos floor
 ·exact edge73row10_51case2 base cur height pos floor
 ·exact edge73row10_51case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51

section ProofsEdge73row8_94
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edge73row8_94 : EdgeRate70 :=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edge73row8_94case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row8_94.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,edge73row8_94,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·linarith only[bad,pos,t0,t10,t13,t15,t16,t21,t22,t4,t7,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·linarith only[bad,pos,t0,t10,t13,t16,t2,t22,t4,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edge73row8_94case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row8_94.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,edge73row8_94,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t7,t9]
private theorem edge73row8_94case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row8_94.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,edge73row8_94,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t30]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t7,t9]
private theorem edge73row8_94case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row8_94.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,edge73row8_94,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t24,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem edge73row8_94_good (height:h=32) : edge73row8_94.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge73row8_94case0 base cur height pos floor
 ·exact edge73row8_94case1 base cur height pos floor
 ·exact edge73row8_94case2 base cur height pos floor
 ·exact edge73row8_94case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
