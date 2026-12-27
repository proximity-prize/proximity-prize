import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def edge73row0_31 : EdgeRate70 :=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edge73row0_31case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row0_31.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,edge73row0_31,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t17,t2,t21,t23,t4,t7,t9]
  ·rcases lt_or_ge k (9) with hh3|hh3
   ·rcases t20 with t20|t20|t20|t20
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh3,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,t16,t2,t20,t21,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
    ·rcases t20 with t20|t20|t20|t20
     ·linarith only[bad,hh3,t0,t10,t13,t16,t2,t20,t4,t9]
     ·linarith only[t20,t21,t23]
     ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
     ·linarith only[bad,hh3,t0,t11,t13,t16,t2,t20,t23,t4,t9]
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
private theorem edge73row0_31case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row0_31.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,edge73row0_31,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 rcases t25 with t25|t25
 ·linarith only[bad,t0,t10,t11,t13,t14,t24,t25,t29,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t13,t2,t25,t29,t4,t6,t9]
private theorem edge73row0_31case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row0_31.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,edge73row0_31,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t27 with t27|t27
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·rcases t27 with t27|t27
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t17,t24,t25,t27,t30,t31,t5,t7]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t26,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
   ·rcases t30 with t30|t30|t30|t30
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t26,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh2,t10,t12,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[hh2,t1,t12,t13,t2,t30,t31,t4]
   ·rcases lt_or_ge w (6) with hh4|hh4
    ·rcases t29 with t29|t29
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
      ·linarith only[t17,t29,t31]
      ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t29,t31,t7]
     ·rcases lt_or_ge k (5) with hh7|hh7
      ·rcases lt_or_ge v (1) with hh8|hh8
       ·rcases t30 with t30|t30|t30|t30
        ·linarith only[bad,hh2,hh8,t0,t10,t12,t16,t24,t25,t26,t30,t31,t7]
        ·rcases t15 with t15|t15
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t25,t26,t31,t7]
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t26,t30,t31,t7]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh4,hh8,t0,t10,t13,t24,t25,t30,t31,t4,t9]
       ·rcases lt_or_ge c (8) with hh9|hh9
        ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
         ·rcases t30 with t30|t30|t30|t30
          ·linarith only[hh9,t16,t30,t31]
          ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t16,t2,t24,t30,t31,t7]
          ·linarith only[bad,hh7,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
          ·linarith only[hh10,hh8,t12,t13,t2,t30,t31,t4]
         ·linarith only[hh10,hh7,hh8,t12,t14,t2,t24,t7]
        ·rcases t17 with t17|t17|t17
         ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t17,t2,t24,t25,t31,t7]
         ·linarith only[bad,hh2,t0,t10,t12,t13,t14,t17,t2,t24,t25,t31,t7]
      ·rcases lt_or_ge v (1) with hh8|hh8
       ·rcases t30 with t30|t30|t30|t30
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t30,t31,t4]
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t26,t30,t31]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh7,hh8,t0,t10,t13,t25,t30,t31,t4,t9]
       ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
        ·rcases t30 with t30|t30|t30|t30
         ·rcases t17 with t17|t17|t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[t17,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·rcases t17 with t17|t17|t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t14,t16,t17,t2,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·linarith only[bad,hh9,t0,t10,t12,t13,t24,t29,t30,t31,t4,t7,t8,t9]
         ·linarith only[hh8,hh9,t12,t13,t2,t30,t31,t4]
        ·rcases t15 with t15|t15
         ·linarith only[bad,hh9,t0,t10,t12,t14,t15,t16,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh7,hh9,t0,t10,t12,t14,t15,t16,t2,t29,t31]
    ·linarith only[bad,hh4,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem edge73row0_31case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) : 0≤edge73row0_31.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-4 ∧ 0≤4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,edge73row0_31,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (12) with hh1|hh1
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[hh1,hh2,t1,t13,t18,t24,t28,t7,t8]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,hh1,hh2,t10,t11,t16,t18,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t10,t13,t23,t24,t25,t26,t28,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t10,t11,t13,t23,t24,t28,t4,t7,t8,t9]
    ·rcases lt_or_ge w (22) with hh4|hh4
     ·linarith only[bad,hh2,hh4,t10,t11,t13,t2,t23,t24,t28,t4,t8,t9]
     ·linarith only[hh1,hh4,t1,t18,t2,t28,t7]
  ·rcases t23 with t23|t23|t23|t23
   ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t13,t18,t23,t24,t25,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·rcases lt_or_ge ((r-e)/2) (6) with hh4|hh4
     ·linarith only[hh1,hh4,t12,t4]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh1,hh4,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edge73row0_31_good (height:h=4) : edge73row0_31.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge73row0_31case0 base cur height pos floor
 ·exact edge73row0_31case1 base cur height pos floor
 ·exact edge73row0_31case2 base cur height pos floor
 ·exact edge73row0_31case3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
