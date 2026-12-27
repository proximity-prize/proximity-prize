import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsEdgeRefund8x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund8x72 : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund8x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund8x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund8x72,if_neg hg]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund8x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund8x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund8x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund8x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund8x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund8x72,if_pos hg]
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
private theorem edgeRefund8x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund8x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund8x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (90) with hh2|hh2
  ·linarith only[bad,hh2,pos,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
  ·rcases t27 with t27|t27
   ·linarith only[bad,hh2,pos,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
   ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8]
theorem edgeRefund8x72_good (height:h=32) : edgeRefund8x72.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund8x72case0 base cur height pos floor
 ·exact edgeRefund8x72case1 base cur height pos floor
 ·exact edgeRefund8x72case2 base cur height pos floor
 ·exact edgeRefund8x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72

section ProofsEdgeRefund10x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund10x72 : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund10x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund10x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund10x72,if_neg hg]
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
private theorem edgeRefund10x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund10x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund10x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund10x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund10x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund10x72,if_pos hg]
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
private theorem edgeRefund10x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund10x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund10x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (90) with hh2|hh2
  ·rcases lt_or_ge i (1) with hh3|hh3
   ·linarith only[hh2,hh3,t1,t12,t13,t18,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh3,pos,t10,t11,t13,t18,t2,t24,t4,t7,t8,t9]
  ·linarith only[bad,hh2,pos,t0,t10,t11,t12,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8]
theorem edgeRefund10x72_good (height:h=64) : edgeRefund10x72.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund10x72case0 base cur height pos floor
 ·exact edgeRefund10x72case1 base cur height pos floor
 ·exact edgeRefund10x72case2 base cur height pos floor
 ·exact edgeRefund10x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72

section ProofsEdgeRefund9x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund9x72 : EdgeRate70 :=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund9x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund9x72.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,edgeRefund9x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t2,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t2,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund9x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund9x72.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,edgeRefund9x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund9x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund9x72.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,edgeRefund9x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t25,t31,t4]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t27 with t27|t27
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t31]
    ·linarith only[bad,floor,pos,t10,t17,t25,t27,t30,t31,t4,t5,t7]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,pos,t0,t10,t14,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,pos,t0,t10,t14,t16,t17,t27,t30,t31,t4]
    ·linarith only[bad,floor,t10,t14,t17,t2,t25,t27,t30,t31,t4,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund9x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund9x72.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,edgeRefund9x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRefund9x72_good (height:h=32) : edgeRefund9x72.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund9x72case0 base cur height pos floor
 ·exact edgeRefund9x72case1 base cur height pos floor
 ·exact edgeRefund9x72case2 base cur height pos floor
 ·exact edgeRefund9x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72

section ProofsMoreEdge72row9_72316
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow9_72316 : EdgeRate70 :=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem siterow9_72316case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72316.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow9_72316,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (97) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·rcases lt_or_ge k (33) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t7,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t7,t9]
    ·linarith only[bad,hh0,hh3,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow9_72316case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72316.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow9_72316,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow9_72316case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72316.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow9_72316,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t4,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t14,t16,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow9_72316case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72316.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow9_72316,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·linarith only[bad,t0,t10,t11,t13,t18,t24,t27,t28,t4,t7,t8,t9]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem auxRaterow9_72316_good70 (height:h=32) : auxRaterow9_72316.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow9_72316case0 base cur height
 ·exact siterow9_72316case1 base cur height
 ·exact siterow9_72316case2 base cur height
 ·exact siterow9_72316case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316

section ProofsEdgeRefund11x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund11x72 : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund11x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund11x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund11x72,if_neg hg]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund11x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund11x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund11x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund11x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund11x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund11x72,if_pos hg]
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
   ·linarith only[bad,hh0,pos,t0,t10,t12,t14,t16,t17,t30,t31,t4]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund11x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund11x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund11x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge k (167) with hh2|hh2
  ·rcases lt_or_ge c (1) with hh3|hh3
   ·rcases t27 with t27|t27
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[hh3,t16,t23,t28]
     ·linarith only[bad,floor,pos,t10,t13,t18,t23,t24,t25,t28,t4,t7,t8,t9]
     ·linarith only[bad,floor,pos,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·linarith only[hh2,hh6,t1,t13,t23,t24,t28,t7,t8]
      ·rcases lt_or_ge w (334) with hh7|hh7
       ·linarith only[bad,hh6,hh7,pos,t10,t11,t13,t24,t27,t28,t4,t8,t9]
       ·linarith only[bad,hh3,hh7,pos,t1,t10,t11,t16,t18,t2,t28,t4,t7]
    ·linarith only[bad,hh2,pos,t10,t11,t13,t18,t24,t27,t28,t4,t7,t9]
   ·linarith only[bad,hh2,hh3,pos,t10,t11,t13,t18,t24,t28,t4,t7,t8]
  ·rcases lt_or_ge r (180) with hh4|hh4
   ·linarith only[hh2,hh4,t13,t18,t24,t28,t8]
   ·rcases t15 with t15|t15
    ·linarith only[bad,floor,pos,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·rcases lt_or_ge ((r-e)/2) (90) with hh6|hh6
     ·linarith only[hh4,hh6,t12,t4]
     ·linarith only[bad,hh6,pos,t0,t10,t11,t12,t14,t15,t16,t28,t4]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRefund11x72_good (height:h=64) : edgeRefund11x72.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund11x72case0 base cur height pos floor
 ·exact edgeRefund11x72case1 base cur height pos floor
 ·exact edgeRefund11x72case2 base cur height pos floor
 ·exact edgeRefund11x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72

section ProofsMoreEdge72row9_72378
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow9_72378 : EdgeRate70 :=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem siterow9_72378case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72378.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,auxRaterow9_72378,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (97) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·rcases lt_or_ge k (33) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t9]
    ·linarith only[bad,hh0,hh3,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow9_72378case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72378.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,auxRaterow9_72378,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow9_72378case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72378.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,auxRaterow9_72378,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge r (53) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t26 with t26|t26
     ·rcases lt_or_ge e (1) with hh5|hh5
      ·linarith only[bad,hh5,t0,t10,t14,t16,t17,t24,t25,t5,t7]
      ·rcases lt_or_ge k (1) with hh6|hh6
       ·linarith only[bad,hh0,hh5,hh6,t10,t12,t16,t17,t2,t24,t26,t7]
       ·rcases t27 with t27|t27
        ·linarith only[bad,hh0,hh6,t0,t10,t12,t16,t17,t26,t27,t4]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·linarith only[hh8,t12,t27,t4]
         ·linarith only[bad,hh8,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·rcases t15 with t15|t15
     ·rcases t26 with t26|t26
      ·rcases t17 with t17|t17|t17
       ·rcases lt_or_ge w (1) with hh7|hh7
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t16,t17,t24,t26,t27]
        ·linarith only[bad,hh0,hh7,t10,t12,t16,t17,t24,t26,t27,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t15,t17,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t10,t15,t16,t2,t24,t25,t26,t27,t31,t4,t7]
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[bad,hh0,hh5,t10,t12,t15,t16,t24,t27,t30,t5,t7]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t15,t16,t27,t30,t4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t15 with t15|t15
      ·rcases t26 with t26|t26
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh4,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t0,t10,t14,t16,t24,t25,t31,t4,t7,t9]
private theorem siterow9_72378case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_72378.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,auxRaterow9_72378,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge r (90) with hh2|hh2
   ·linarith only[bad,hh2,t10,t11,t13,t18,t24,t27,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow9_72378_good70 (height:h=32) : auxRaterow9_72378.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow9_72378case0 base cur height
 ·exact siterow9_72378case1 base cur height
 ·exact siterow9_72378case2 base cur height
 ·exact siterow9_72378case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378
