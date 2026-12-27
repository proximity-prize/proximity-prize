import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsMoreEdge72row13_72043
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow13_72043 : EdgeRate70 :=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem siterow13_72043case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow13_72043.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,auxRaterow13_72043,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (385) with hh3|hh3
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
   ·rcases lt_or_ge k (129) with hh3|hh3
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
    ·rcases lt_or_ge i (1) with hh4|hh4
     ·linarith only[bad,hh0,hh3,hh4,t10,t12,t13,t21,t22,t5,t7,t9]
     ·linarith only[bad,hh0,hh4,t10,t12,t13,t2,t21,t22,t4,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow13_72043case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow13_72043.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,auxRaterow13_72043,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow13_72043case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow13_72043.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,auxRaterow13_72043,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh4,t10,t12,t16,t17,t24,t26,t27,t31,t4,t7]
      ·linarith only[bad,hh4,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases lt_or_ge w (1) with hh7|hh7
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh6,hh7,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t15 with t15|t15
     ·rcases t17 with t17|t17|t17
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh3,t10,t12,t16,t17,t24,t26,t27,t31,t4,t7]
       ·linarith only[bad,hh3,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·rcases lt_or_ge i (1) with hh5|hh5
      ·linarith only[bad,hh0,hh3,hh5,t10,t12,t15,t16,t24,t30,t5,t7]
      ·linarith only[bad,hh0,hh5,t10,t12,t15,t16,t2,t24,t30,t4,t7]
    ·rcases t27 with t27|t27
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t27,t30,t4]
      ·linarith only[bad,t10,t17,t2,t24,t25,t27,t30,t31,t4,t5,t7]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t27,t4]
      ·rcases lt_or_ge w (1) with hh6|hh6
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh5,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh5,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t30]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh5,hh6,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
        ·linarith only[bad,hh5,hh6,t10,t12,t16,t17,t2,t24,t30,t4,t7]
        ·linarith only[bad,hh6,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow13_72043case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow13_72043.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,auxRaterow13_72043,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t14,t18,t2,t24,t25,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (358) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge ((r-e)/2) (179) with hh2|hh2
   ·linarith only[hh1,hh2,t12,t4]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh1,t10,t14,t2,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·rcases t27 with t27|t27
     ·rcases t15 with t15|t15
      ·linarith only[bad,t10,t11,t15,t16,t18,t2,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·rcases lt_or_ge v (1) with hh6|hh6
      ·linarith only[bad,hh2,hh6,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
      ·rcases lt_or_ge k (335) with hh7|hh7
       ·linarith only[hh6,hh7,t13,t2,t23,t24,t27,t28,t7]
       ·rcases lt_or_ge ((r-e)/2) (180) with hh8|hh8
        ·linarith only[hh7,hh8,t12,t13,t18,t24,t27,t28,t4]
        ·rcases t15 with t15|t15
         ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t27,t28,t4,t7]
         ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem auxRaterow13_72043_good70 (height:h=128) : auxRaterow13_72043.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow13_72043case0 base cur height
 ·exact siterow13_72043case1 base cur height
 ·exact siterow13_72043case2 base cur height
 ·exact siterow13_72043case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043

section ProofsTEdgeCost14x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site14case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0≤edgeRate14.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,edgeRate14,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem site14case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0≤edgeRate14.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,edgeRate14,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site14case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0≤edgeRate14.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,edgeRate14,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t27 with t27|t27
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,t10,t16,t17,t2,t24,t25,t27,t31,t4,t5,t7]
     ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t27,t30,t5,t7]
     ·linarith only[bad,t10,t17,t2,t24,t25,t27,t30,t31,t4,t5,t7]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t27,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t30,t7]
      ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t1,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem site14case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0≤edgeRate14.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,edgeRate14,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (717) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases t23 with t23|t23|t23|t23
   ·linarith only[bad,hh1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t10,t2,t23,t24,t25,t26,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·rcases t15 with t15|t15
    ·linarith only[bad,hh1,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·rcases lt_or_ge k (665) with hh5|hh5
     ·linarith only[bad,hh1,hh5,t1,t10,t11,t15,t16,t2,t23,t4,t7]
     ·rcases lt_or_ge k (666) with hh6|hh6
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·linarith only[bad,hh1,hh6,hh7,t1,t10,t11,t15,t16,t23,t4,t7]
       ·linarith only[bad,hh1,hh5,hh7,t10,t11,t15,t16,t2,t28,t4]
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh1,hh6,t0,t10,t11,t18,t24,t27,t28,t4,t8,t9]
       ·rcases lt_or_ge ((r-e)/2) (359) with hh8|hh8
        ·linarith only[hh6,hh8,t12,t13,t18,t24,t27,t28,t4]
        ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate14_good70 (height:h=256) : edgeRate14.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site14case0 base cur height
 ·exact site14case1 base cur height
 ·exact site14case2 base cur height
 ·exact site14case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow14_83 : EdgeRate70 :=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem siterow14_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0≤auxRaterow14_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,auxRaterow14_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·linarith only[bad,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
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
private theorem siterow14_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0≤auxRaterow14_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,auxRaterow14_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow14_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0≤auxRaterow14_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,auxRaterow14_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 rcases lt_or_ge w (263) with hh0|hh0
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t30,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem siterow14_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0≤auxRaterow14_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256 ∧ 0≤256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,auxRaterow14_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (359) with hh1|hh1
  ·linarith only[bad,hh1,t0,t1,t10,t11,t12,t13,t18,t24,t28,t7,t8,t9]
  ·linarith only[bad,hh1,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow14_83_good70 (height:h=256) : auxRaterow14_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow14_83case0 base cur height
 ·exact siterow14_83case1 base cur height
 ·exact siterow14_83case2 base cur height
 ·exact siterow14_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70

section ProofsTEdgeCost15x70
set_option linter.all false
set_option Elab.async false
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

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow15_29 : EdgeRate70 :=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem siterow15_29case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,auxRaterow15_29,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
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
     ·linarith only[bad,t10,t13,t14,t16,t20,t22,t23,t4,t5,t9]
     ·linarith only[t20,t22,t23]
     ·linarith only[bad,hh2,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,hh2,t11,t12,t13,t14,t16,t20,t22,t23,t4,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·rcases t20 with t20|t20|t20|t20
      ·linarith only[bad,t0,t10,t13,t14,t16,t2,t20,t22,t23,t4,t9]
      ·linarith only[t20,t22,t23]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t22,t23,t9]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases t21 with t21|t21|t21
   ·rcases t15 with t15|t15
    ·linarith only[bad,hh0,t10,t13,t15,t2,t21,t23,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,t10,t13,t15,t2,t21,t23,t4,t7,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t21,t23,t4,t5,t9]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,hh0,t10,t13,t16,t19,t21,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,t10,t12,t13,t16,t19,t21,t7,t9]
      ·linarith only[bad,hh0,t1,t10,t13,t19,t2,t21,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,hh3,t10,t12,t13,t16,t19,t21,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t16,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t13,t2,t21,t4,t7,t9]
private theorem siterow15_29case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,auxRaterow15_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow15_29case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,auxRaterow15_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·rcases t27 with t27|t27
      ·rcases lt_or_ge e (1) with hh6|hh6
       ·linarith only[bad,hh6,t10,t16,t17,t24,t26,t27,t31,t5,t7]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[hh0,hh4,hh6,hh7,t1,t12,t24,t7]
        ·rcases lt_or_ge k (0) with hh8|hh8
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh4,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t15 with t15|t15
     ·rcases t17 with t17|t17|t17
      ·rcases lt_or_ge e (1) with hh6|hh6
       ·linarith only[bad,hh6,t10,t14,t16,t17,t24,t26,t31,t5,t7]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·rcases lt_or_ge k (0) with hh8|hh8
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t2,t26,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·rcases t27 with t27|t27
      ·rcases lt_or_ge e (1) with hh6|hh6
       ·linarith only[bad,hh6,t10,t15,t16,t24,t27,t30,t31,t5,t7]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·rcases lt_or_ge k (0) with hh8|hh8
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t15,t16,t27,t30,t31,t4]
      ·linarith only[bad,hh3,t10,t15,t16,t2,t24,t27,t30,t31,t4,t7]
    ·rcases t15 with t15|t15
     ·rcases t17 with t17|t17|t17
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t16,t27,t30,t31,t4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
   ·clear * - t1 t10 t13 t2 t24 t26 t30 t31 t4 t7 t8 t9 bad; omega
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow15_29case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256≤h) : 0≤auxRaterow15_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,auxRaterow15_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (717) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge D (-256) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t2,t24,t4,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,t1,t10,t13,t18,t2,t24,t4,t7,t8,t9]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow15_29_good70 (height:256≤h) : auxRaterow15_29.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow15_29case0 base cur height
 ·exact siterow15_29case1 base cur height
 ·exact siterow15_29case2 base cur height
 ·exact siterow15_29case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70

section ProofsTEdgeCost12x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site12case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate12.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,edgeRate12,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (385) with hh3|hh3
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
   ·rcases lt_or_ge k (129) with hh3|hh3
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
private theorem site12case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate12.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,edgeRate12,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem site12case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate12.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,edgeRate12,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 rcases lt_or_ge r (199) with hh0|hh0
 ·rcases lt_or_ge w (132) with hh1|hh1
  ·rcases t26 with t26|t26
   ·rcases t30 with t30|t30|t30|t30
    ·rcases t17 with t17|t17|t17
     ·rcases t27 with t27|t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
     ·linarith only[hh4,t12,t4,t5]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
      ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
    ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
   ·rcases t30 with t30|t30|t30|t30
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·linarith only[hh0,hh1,t13,t30,t31,t8]
    ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
  ·linarith only[bad,hh1,t10,t14,t16,t2,t24,t25,t3,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem site12case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤edgeRate12.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,edgeRate12,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (358) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (359) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t27 with t27|t27
     ·rcases t15 with t15|t15
      ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t27,t28,t7,t8]
      ·linarith only[bad,hh3,t0,t10,t11,t14,t15,t16,t24,t27,t28,t7,t8]
     ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem edgeRate12_good70 (height:h=128) : edgeRate12.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site12case0 base cur height
 ·exact site12case1 base cur height
 ·exact site12case2 base cur height
 ·exact site12case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow12_29 : EdgeRate70 :=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem siterow12_29case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,auxRaterow12_29,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·rcases t16 with t16|t16
    ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·rcases t22 with t22|t22|t22
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow12_29case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,auxRaterow12_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow12_29case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,auxRaterow12_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge w (134) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·rcases t27 with t27|t27
      ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t26,t27,t5,t7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t10,t12,t14,t16,t17,t24,t26,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·rcases t27 with t27|t27
    ·rcases t15 with t15|t15
     ·rcases t26 with t26|t26
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t26,t27,t5,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t10,t15,t17,t2,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t10,t15,t16,t2,t24,t25,t26,t27,t31,t4,t7]
     ·linarith only[bad,hh0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t15 with t15|t15
      ·rcases t26 with t26|t26
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t15,t16,t2,t24,t30,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem siterow12_29case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_29.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,auxRaterow12_29,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge ((r-e)/2) (180) with hh1|hh1
  ·rcases lt_or_ge r (359) with hh2|hh2
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[bad,t1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,t10,t13,t2,t23,t24,t25,t26,t28,t4,t7,t8,t9]
     ·linarith only[bad,t1,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·rcases lt_or_ge w (667) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (179) with hh6|hh6
       ·linarith only[hh6,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
       ·linarith only[bad,hh2,hh3,hh5,hh6,t10,t11,t12,t16,t2,t23,t24,t8,t9]
      ·linarith only[hh2,hh5,t1,t18,t2,t28,t7]
   ·rcases t23 with t23|t23|t23|t23
    ·linarith only[bad,t1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t10,t2,t23,t24,t25,t26,t4,t7,t8,t9]
    ·linarith only[bad,hh2,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·rcases lt_or_ge v (1) with hh4|hh4
     ·rcases t15 with t15|t15
      ·linarith only[bad,t1,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
      ·linarith only[bad,hh2,hh4,t10,t11,t15,t16,t23,t28,t4,t7]
     ·linarith only[hh1,hh4,t12,t13,t18,t2,t24,t28,t4,t7,t8]
  ·linarith only[bad,hh1,t0,t10,t11,t12,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow12_29_good70 (height:h=128) : auxRaterow12_29.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow12_29case0 base cur height
 ·exact siterow12_29case1 base cur height
 ·exact siterow12_29case2 base cur height
 ·exact siterow12_29case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow12_83 : EdgeRate70 :=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem siterow12_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,auxRaterow12_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (385) with hh3|hh3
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
   ·rcases lt_or_ge k (129) with hh3|hh3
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
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow12_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,auxRaterow12_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow12_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,auxRaterow12_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 rcases t26 with t26|t26
 ·rcases t30 with t30|t30|t30|t30
  ·rcases t17 with t17|t17|t17
   ·rcases t27 with t27|t27
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
   ·linarith only[hh3,t12,t4,t5]
   ·rcases t17 with t17|t17|t17
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
 ·rcases t30 with t30|t30|t30|t30
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
private theorem siterow12_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0≤auxRaterow12_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-128 ∧ 0≤128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,auxRaterow12_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (358) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (359) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·rcases lt_or_ge ((r-e)/2) (180) with hh5|hh5
      ·rcases t15 with t15|t15
       ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
       ·rcases t27 with t27|t27
        ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
        ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·rcases lt_or_ge k (332) with hh3|hh3
    ·linarith only[bad,hh1,hh3,t1,t10,t11,t13,t24,t28,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,t10,t11,t14,t18,t2,t24,t28,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow12_83_good70 (height:h=128) : auxRaterow12_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow12_83case0 base cur height
 ·exact siterow12_83case1 base cur height
 ·exact siterow12_83case2 base cur height
 ·exact siterow12_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
