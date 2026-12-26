import ProximityPrize.SubmissionBinaryLower.TEdge70

set_option Elab.async false

section
set_option linter.all false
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
end

section
set_option linter.all false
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
end

section
set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site4case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate4.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,edgeRate4,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear * - hn;omega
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
private theorem site4case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate4.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,edgeRate4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site4case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate4.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,edgeRate4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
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
private theorem site4case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤edgeRate4.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,edgeRate4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear * - hn;omega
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
theorem edgeRate4_good70 (height:h=16) : edgeRate4.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site4case0 base cur height
 ·exact site4case1 base cur height
 ·exact site4case2 base cur height
 ·exact site4case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow4_83 : EdgeRate70 :=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem siterow4_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow4_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,auxRaterow4_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear * - hn;omega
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
private theorem siterow4_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow4_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,auxRaterow4_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow4_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow4_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,auxRaterow4_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 rcases lt_or_ge w (18) with hh0|hh0
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t27 with t27|t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t15 with t15|t15
    ·rcases t17 with t17|t17|t17
     ·rcases t27 with t27|t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
    ·rcases t27 with t27|t27
     ·linarith only[bad,t0,t10,t14,t15,t16,t24,t27,t30,t5,t7]
     ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t27,t30,t7]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem siterow4_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) : 0≤auxRaterow4_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-16 ∧ 0≤16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,auxRaterow4_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (45) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge ((r-e)/2) (23) with hh2|hh2
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t3,t7,t8]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t18,t23,t24,t3,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t3,t7,t8,t9]
    ·rcases lt_or_ge k (42) with hh4|hh4
     ·linarith only[bad,hh1,hh2,hh4,t1,t10,t11,t12,t16,t23,t24,t28,t7,t8]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh1,hh2,hh4,t0,t10,t11,t12,t18,t24,t27,t28,t8,t9]
      ·linarith only[bad,hh2,hh4,t0,t10,t11,t12,t13,t18,t24,t27,t28,t7,t9]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t3,t7,t8]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t18,t23,t24,t3,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t3,t7,t8,t9]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t28,t3,t7,t8]
     ·linarith only[bad,hh2,t0,t10,t11,t12,t14,t15,t16,t23,t28,t3,t7]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow4_83_good70 (height:h=16) : auxRaterow4_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow4_83case0 base cur height
 ·exact siterow4_83case1 base cur height
 ·exact siterow4_83case2 base cur height
 ·exact siterow4_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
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
end
