import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site8case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate8.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,edgeRate8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear * - hn;omega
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
   ·linarith only[bad,t0,t11,t13,t14,t2,t20,t21,t23,t4,t5,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem site8case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate8.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,edgeRate8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site8case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate8.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,edgeRate8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 rcases lt_or_ge D (77) with hh0|hh0
 ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t24,t25,t31,t7,t9]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t27 with t27|t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
    ·linarith only[hh4,t12,t4,t5]
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t27,t30,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t27,t30,t7]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t30,t31,t4,t7,t9]
private theorem site8case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate8.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,edgeRate8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge ((r-e)/2) (45) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t12,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t12,t14,t16,t18,t24,t27,t28,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem edgeRate8_good70 (height:h=32) : edgeRate8.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site8case0 base cur height
 ·exact site8case1 base cur height
 ·exact site8case2 base cur height
 ·exact site8case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow8_29 : EdgeRate70 :=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem siterow8_29case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,auxRaterow8_29,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear * - hn;omega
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
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·rcases lt_or_ge k (33) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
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
private theorem siterow8_29case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,auxRaterow8_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow8_29case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,auxRaterow8_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 rcases lt_or_ge r (52) with hh0|hh0
 ·rcases lt_or_ge D (77) with hh2|hh2
  ·linarith only[bad,hh0,hh2,t10,t13,t14,t2,t24,t25,t31,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·rcases t27 with t27|t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
    ·linarith only[hh4,t12,t4,t5]
    ·rcases t15 with t15|t15
     ·rcases t26 with t26|t26
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
      ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
     ·linarith only[bad,hh4,t0,t10,t12,t14,t15,t16,t24,t30,t31,t5,t7]
   ·linarith only[bad,hh2,t0,t10,t13,t14,t2,t24,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,hh2,t0,t10,t13,t14,t2,t24,t30,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem siterow8_29case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,auxRaterow8_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (45) with hh1|hh1
  ·linarith only[bad,hh1,t1,t10,t11,t12,t13,t18,t24,t28,t4,t7,t8,t9]
  ·rcases t23 with t23|t23|t23|t23
   ·linarith only[bad,t0,t10,t11,t14,t16,t18,t2,t23,t24,t28,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t12,t13,t14,t18,t23,t24,t25,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t14,t2,t23,t24,t28,t7,t8,t9]
   ·rcases lt_or_ge a (1) with hh3|hh3
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,t10,t11,t12,t14,t15,t16,t23,t24,t28,t3]
    ·linarith only[bad,hh3,t0,t10,t11,t13,t14,t18,t2,t24,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow8_29_good70 (height:h=32) : auxRaterow8_29.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow8_29case0 base cur height
 ·exact siterow8_29case1 base cur height
 ·exact siterow8_29case2 base cur height
 ·exact siterow8_29case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow8_32 : EdgeRate70 :=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem siterow8_32case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_32.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,auxRaterow8_32,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear * - hn;omega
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
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·rcases lt_or_ge k (33) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t21,t22,t5,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow8_32case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_32.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,auxRaterow8_32,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow8_32case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_32.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,auxRaterow8_32,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·rcases t27 with t27|t27
   ·rcases t26 with t26|t26
    ·linarith only[bad,t10,t14,t16,t17,t24,t25,t26,t27,t31,t5,t7]
    ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t26,t27,t31,t7]
   ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t27,t31,t4,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases t15 with t15|t15
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh1,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,t0,t10,t14,t15,t17,t2,t24,t25,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t15,t16,t2,t24,t25,t26,t31,t7]
   ·linarith only[bad,hh1,t0,t10,t12,t14,t15,t16,t24,t30,t31,t5,t7]
 ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow8_32case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow8_32.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,auxRaterow8_32,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (45) with hh1|hh1
  ·linarith only[bad,hh1,t1,t10,t11,t12,t13,t18,t2,t24,t28,t7,t8,t9]
  ·rcases t23 with t23|t23|t23|t23
   ·linarith only[bad,t10,t11,t14,t16,t18,t2,t23,t24,t28,t3,t7,t8]
   ·linarith only[bad,hh1,t10,t12,t13,t14,t18,t23,t24,t25,t3,t7,t8,t9]
   ·linarith only[bad,t10,t11,t13,t14,t2,t23,t24,t28,t3,t7,t8,t9]
   ·rcases lt_or_ge a (1) with hh3|hh3
    ·rcases t15 with t15|t15
     ·linarith only[bad,t10,t11,t14,t15,t16,t18,t2,t24,t28,t3,t7,t8]
     ·linarith only[bad,hh1,hh3,t0,t10,t11,t12,t14,t15,t16,t23,t24,t28,t3]
    ·linarith only[bad,hh1,hh3,t10,t11,t12,t13,t14,t18,t2,t24,t28,t7,t9]
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t8,t9]
theorem auxRaterow8_32_good70 (height:h=32) : auxRaterow8_32.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow8_32case0 base cur height
 ·exact siterow8_32case1 base cur height
 ·exact siterow8_32case2 base cur height
 ·exact siterow8_32case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
