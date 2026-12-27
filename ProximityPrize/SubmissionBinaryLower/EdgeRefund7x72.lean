import ProximityPrize.SubmissionBinaryLower.TEdge70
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
