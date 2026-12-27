import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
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
