import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsEdgeRefund6x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund6x72 : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund6x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund6x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund6x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund6x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund6x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund6x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund6x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund6x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund6x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t17 with t17|t17|t17
   ·linarith only[bad,floor,hh0,pos,t10,t12,t14,t16,t17,t2,t25,t31,t7]
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·linarith only[bad,pos,t0,t10,t16,t17,t2,t27,t30,t4]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund6x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund6x72.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,edgeRefund6x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge e (1) with hh1|hh1
  ·linarith only[bad,hh1,pos,t0,t10,t11,t13,t14,t18,t24,t7,t8,t9]
  ·rcases lt_or_ge ((r-e)/2) (22) with hh2|hh2
   ·linarith only[hh2,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh1,hh2,pos,t0,t10,t11,t12,t16,t18,t24,t27,t28,t7,t8]
    ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8]
theorem edgeRefund6x72_good (height:h=16) : edgeRefund6x72.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund6x72case0 base cur height pos floor
 ·exact edgeRefund6x72case1 base cur height pos floor
 ·exact edgeRefund6x72case2 base cur height pos floor
 ·exact edgeRefund6x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund6x72

section ProofsEdgeRefund7x72
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edgeRefund7x72 : EdgeRate70 :=⟨0,56,-56,-33,51,-68,22,0,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRefund7x72case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund7x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund7x72,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t15 with t15|t15
  ·rcases t21 with t21|t21|t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t20 with t20|t20|t20|t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·rcases t22 with t22|t22|t22
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem edgeRefund7x72case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund7x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund7x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,t10,t11,t13,t14,t2,t24,t29,t4,t7,t9]
private theorem edgeRefund7x72case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund7x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund7x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·rcases t27 with t27|t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,pos,t0,t10,t14,t16,t17,t25,t27,t31,t4]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,pos,t10,t17,t2,t25,t30,t31,t4,t5,t7]
  ·rcases t27 with t27|t27
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30]
    ·linarith only[bad,floor,pos,t10,t17,t25,t27,t30,t31,t4,t5,t7]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
    ·linarith only[hh3,t12,t27,t4]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t25,t31,t4]
     ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t30,t4]
     ·linarith only[bad,floor,pos,t10,t17,t2,t25,t27,t30,t31,t4,t7]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem edgeRefund7x72case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edgeRefund7x72.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,edgeRefund7x72,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (22) with hh1|hh1
  ·linarith only[hh1,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
  ·rcases t27 with t27|t27
   ·rcases t15 with t15|t15
    ·linarith only[bad,floor,pos,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh1,pos,t0,t10,t11,t12,t15,t16,t27,t28]
   ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8]
theorem edgeRefund7x72_good (height:h=16) : edgeRefund7x72.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRefund7x72case0 base cur height pos floor
 ·exact edgeRefund7x72case1 base cur height pos floor
 ·exact edgeRefund7x72case2 base cur height pos floor
 ·exact edgeRefund7x72case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund7x72

section ProofsTEdgeCost7x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site7case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x by
  simp only[EdgeRate70.value,edgeRate7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·linarith only[bad,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t21,t22,t5,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem site7case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,edgeRate7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site7case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,edgeRate7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh0,t0,t10,t12,t14,t16,t17,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh0,hh3,t10,t12,t16,t17,t2,t24,t26,t31,t5,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh3,t10,t12,t16,t17,t24,t27,t30,t5,t7]
      ·linarith only[bad,hh3,t10,t16,t17,t2,t24,t27,t30,t4,t7]
     ·linarith only[bad,hh3,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·rcases t27 with t27|t27
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t27,t30,t4]
      ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t27,t4]
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh5,t0,t10,t12,t14,t16,t17,t24,t26,t31,t4,t7]
       ·linarith only[bad,hh5,t0,t10,t12,t16,t17,t2,t24,t30,t4,t7]
       ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem site7case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,edgeRate7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (45) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases t23 with t23|t23|t23|t23
   ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·rcases t27 with t27|t27
     ·linarith only[bad,hh1,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
     ·rcases lt_or_ge ((r-e)/2) (23) with hh5|hh5
      ·linarith only[bad,hh5,t10,t11,t12,t13,t18,t2,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate7_good70 (height:h=16) : edgeRate7.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site7case0 base cur height
 ·exact site7case1 base cur height
 ·exact site7case2 base cur height
 ·exact site7case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost7x70

section ProofsTEdgeCost5x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site5case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate5.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate5,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (49) with hh3|hh3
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
   ·rcases lt_or_ge k (17) with hh3|hh3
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
private theorem site5case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate5.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate5,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site5case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate5.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate5,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
private theorem site5case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate5.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate5,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge k (43) with hh2|hh2
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,hh2,t0,t10,t11,t14,t16,t18,t23,t24,t28,t7,t8]
    ·linarith only[bad,t0,t10,t13,t14,t18,t23,t24,t25,t28,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t27,t28,t7,t8,t9]
    ·rcases lt_or_ge r (45) with hh4|hh4
     ·linarith only[bad,hh4,t1,t10,t11,t13,t18,t24,t28,t3,t7,t8,t9]
     ·rcases lt_or_ge c (1) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (23) with hh6|hh6
       ·linarith only[bad,hh4,hh5,hh6,t0,t10,t11,t12,t16,t23,t27,t28,t7]
       ·linarith only[bad,hh5,hh6,t0,t10,t11,t12,t14,t16,t23,t28,t3,t7]
      ·linarith only[bad,hh4,hh5,t0,t10,t11,t14,t18,t24,t27,t28,t7,t8]
   ·linarith only[bad,hh2,t0,t10,t11,t13,t14,t18,t24,t27,t28,t8,t9]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem edgeRate5_good70 (height:h=16) : edgeRate5.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site5case0 base cur height
 ·exact site5case1 base cur height
 ·exact site5case2 base cur height
 ·exact site5case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost5x70

section ProofsTEdgeCost6x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site6case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate6.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate6,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (49) with hh3|hh3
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
   ·rcases lt_or_ge k (17) with hh3|hh3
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
private theorem site6case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate6.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site6case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate6.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
private theorem site6case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate6.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,edgeRate6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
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
theorem edgeRate6_good70 (height:h=16) : edgeRate6.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site6case0 base cur height
 ·exact site6case1 base cur height
 ·exact site6case2 base cur height
 ·exact site6case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow6_11683 : EdgeRate70 :=⟨2022,13554,-15576,-9097,20000,-18899,6065,0,4549,1011⟩
private theorem siterow6_11683case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow6_11683.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,auxRaterow6_11683,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (49) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·rcases lt_or_ge k (17) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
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
private theorem siterow6_11683case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow6_11683.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,auxRaterow6_11683,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow6_11683case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow6_11683.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,auxRaterow6_11683,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge w (18) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·rcases lt_or_ge w (1) with hh5|hh5
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t24,t26,t27,t31]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh5,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t31]
      ·linarith only[bad,hh0,hh5,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t27 with t27|t27
     ·rcases t15 with t15|t15
      ·rcases t26 with t26|t26
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t24,t25,t27,t31,t4,t5,t7]
       ·linarith only[bad,hh3,t0,t10,t15,t16,t24,t25,t26,t27,t31,t4]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t16,t24,t27,t30,t31]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t27,t4]
      ·rcases t15 with t15|t15
       ·rcases t26 with t26|t26
        ·rcases t17 with t17|t17|t17
         ·linarith only[bad,hh3,hh5,t0,t10,t12,t16,t17,t2,t24,t26,t31]
         ·linarith only[t15,t17,t31]
         ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
        ·linarith only[bad,hh3,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4]
       ·linarith only[bad,hh3,hh5,t0,t10,t12,t15,t16,t2,t24,t30,t31]
    ·rcases t15 with t15|t15
     ·rcases t26 with t26|t26
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
      ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,hh0,hh3,t1,t10,t12,t15,t16,t24,t30,t31,t4,t7]
   ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem siterow6_11683case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow6_11683.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,auxRaterow6_11683,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge k (42) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t13,t18,t24,t27,t28,t4,t8,t9]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow6_11683_good70 (height:h=16) : auxRaterow6_11683.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow6_11683case0 base cur height
 ·exact siterow6_11683case1 base cur height
 ·exact siterow6_11683case2 base cur height
 ·exact siterow6_11683case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost6x70
