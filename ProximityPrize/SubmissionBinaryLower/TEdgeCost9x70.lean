import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option linter.all false
set_option Elab.async false
section ProofsTEdgeCost9x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site9case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate9.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,edgeRate9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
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
private theorem site9case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate9.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,edgeRate9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site9case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate9.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,edgeRate9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge D (76) with hh1|hh1
  ·linarith only[bad,hh1,t0,t10,t13,t14,t24,t25,t31,t4,t7,t9]
  ·rcases lt_or_ge w (34) with hh2|hh2
   ·rcases lt_or_ge ((r-e)/2) (26) with hh3|hh3
    ·rcases lt_or_ge D (77) with hh4|hh4
     ·linarith only[bad,hh2,hh3,hh4,t10,t12,t13,t2,t24,t25,t31,t4,t9]
     ·rcases t30 with t30|t30|t30|t30
      ·rcases t26 with t26|t26
       ·rcases t17 with t17|t17|t17
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·linarith only[bad,hh8,t0,t10,t14,t16,t17,t24,t25,t5,t7]
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·linarith only[bad,hh0,hh8,hh9,t1,t10,t12,t16,t17,t24,t26,t7]
          ·rcases t27 with t27|t27
           ·linarith only[bad,hh0,hh9,t0,t10,t12,t16,t17,t26,t27,t4]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[hh11,t12,t27,t4]
            ·linarith only[bad,hh11,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[t17,t30,t31]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
       ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
      ·rcases t15 with t15|t15
       ·rcases t26 with t26|t26
        ·rcases t17 with t17|t17|t17
         ·rcases lt_or_ge e (1) with hh9|hh9
          ·linarith only[bad,hh9,t0,t10,t14,t16,t17,t24,t25,t5,t7]
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·linarith only[bad,hh0,hh10,hh9,t1,t10,t12,t16,t17,t24,t26,t7]
           ·rcases t27 with t27|t27
            ·linarith only[bad,hh0,hh10,t0,t10,t12,t16,t17,t26,t27,t4]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
             ·linarith only[hh12,t12,t27,t4]
             ·linarith only[bad,hh12,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
         ·linarith only[t15,t17,t31]
         ·linarith only[bad,t0,t10,t14,t15,t17,t24,t25,t31,t4,t5,t7]
        ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
       ·rcases lt_or_ge k (1) with hh7|hh7
        ·linarith only[bad,hh0,hh7,t0,t10,t12,t15,t16,t24,t30,t5,t7]
        ·rcases t27 with t27|t27
         ·linarith only[bad,hh0,hh7,t0,t10,t12,t15,t16,t27,t30,t4]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[hh9,t12,t27,t4]
          ·linarith only[bad,hh9,t0,t10,t12,t15,t16,t2,t24,t30,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t13,t14,t24,t30,t31,t4,t7,t8,t9]
      ·linarith only[bad,hh3,hh4,t10,t12,t13,t14,t2,t24,t30,t4,t7,t9]
    ·linarith only[bad,hh1,hh2,hh3,t0,t10,t12,t16,t2,t24,t25,t31,t4]
   ·linarith only[bad,hh2,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem site9case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤edgeRate9.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,edgeRate9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge r (90) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate9_good70 (height:h=32) : edgeRate9.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site9case0 base cur height
 ·exact site9case1 base cur height
 ·exact site9case2 base cur height
 ·exact site9case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow9_83 : EdgeRate70 :=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem siterow9_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,auxRaterow9_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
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
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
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
private theorem siterow9_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,auxRaterow9_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow9_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,auxRaterow9_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge w (34) with hh1|hh1
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t26 with t26|t26
    ·rcases t17 with t17|t17|t17
     ·rcases lt_or_ge w (1) with hh5|hh5
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh5,t0,t10,t12,t16,t17,t24,t26,t27]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh5,hh7,t0,t10,t12,t16,t17,t2,t24,t26]
      ·linarith only[bad,hh0,hh5,t1,t10,t12,t16,t17,t24,t26,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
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
     ·linarith only[bad,hh0,t0,t10,t12,t15,t16,t24,t27,t30,t31,t4,t7]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[hh4,t12,t27,t4]
     ·rcases t15 with t15|t15
      ·rcases t26 with t26|t26
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh4,t0,t10,t12,t16,t17,t2,t24,t26,t4,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,t0,t10,t14,t15,t16,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
   ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t0,t10,t13,t2,t24,t25,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem siterow9_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) : 0≤auxRaterow9_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-32 ∧ 0≤32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,auxRaterow9_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases t27 with t27|t27
  ·rcases lt_or_ge r (90) with hh2|hh2
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
  ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow9_83_good70 (height:h=32) : auxRaterow9_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow9_83case0 base cur height
 ·exact siterow9_83case1 base cur height
 ·exact siterow9_83case2 base cur height
 ·exact siterow9_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70

section ProofsTEdgeCost11x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site11case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate11.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,edgeRate11,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (193) with hh3|hh3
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
   ·rcases lt_or_ge k (65) with hh3|hh3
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
private theorem site11case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate11.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,edgeRate11,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site11case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate11.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,edgeRate11,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge w (67) with hh1|hh1
  ·rcases lt_or_ge D (155) with hh2|hh2
   ·linarith only[bad,hh1,hh2,t0,t10,t13,t14,t24,t25,t31,t4,t9]
   ·rcases t30 with t30|t30|t30|t30
    ·rcases t17 with t17|t17|t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
    ·rcases lt_or_ge w (1) with hh4|hh4
     ·rcases t27 with t27|t27
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t24,t27,t30]
       ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
        ·linarith only[bad,hh4,hh6,t0,t10,t12,t16,t17,t2,t24,t30]
        ·linarith only[bad,t0,t10,t14,t17,t24,t25,t27,t30,t31,t4,t7]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh4,t10,t12,t16,t17,t2,t24,t25,t31,t4,t7]
      ·linarith only[bad,hh0,hh4,t1,t10,t12,t16,t17,t24,t30,t4,t7]
      ·linarith only[bad,hh4,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,hh2,t0,t10,t13,t2,t24,t30,t31,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t0,t10,t13,t14,t24,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem site11case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate11.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,edgeRate11,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (179) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (180) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t27 with t27|t27
     ·linarith only[bad,hh3,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
     ·rcases lt_or_ge ((r-e)/2) (90) with hh5|hh5
      ·linarith only[hh3,hh5,t12,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem edgeRate11_good70 (height:h=64) : edgeRate11.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site11case0 base cur height
 ·exact site11case1 base cur height
 ·exact site11case2 base cur height
 ·exact site11case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow11_83 : EdgeRate70 :=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem siterow11_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow11_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,auxRaterow11_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (193) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·rcases lt_or_ge k (65) with hh3|hh3
    ·rcases t16 with t16|t16
     ·rcases t19 with t19|t19|t19|t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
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
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow11_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow11_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,auxRaterow11_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem siterow11_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow11_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,auxRaterow11_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases lt_or_ge w (67) with hh1|hh1
  ·rcases t26 with t26|t26
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t30 with t30|t30|t30|t30
     ·rcases t17 with t17|t17|t17
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh3,hh7,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·rcases t27 with t27|t27
      ·rcases t17 with t17|t17|t17
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t26,t27,t31,t7]
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t24,t27,t30,t31,t7]
       ·linarith only[bad,t0,t10,t17,t24,t25,t27,t30,t31,t4,t5,t7]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[hh6,t12,t27,t4]
       ·rcases t17 with t17|t17|t17
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh3,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t30,t31]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
     ·clear * - hh3 t0 t10 t13 t2 t24 t26 t30 t31 t4 t8 t9 bad; omega
     ·linarith only[bad,hh3,t0,t10,t13,t2,t24,t26,t30,t31,t4,t9]
    ·rcases t30 with t30|t30|t30|t30
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[t17,t30,t31]
      ·linarith only[bad,hh3,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
     ·rcases t17 with t17|t17|t17
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t26,t31,t4,t7]
      ·linarith only[bad,hh0,hh3,t1,t10,t12,t16,t17,t24,t30,t31,t4,t7]
      ·linarith only[bad,hh3,t0,t10,t17,t24,t25,t30,t31,t4,t5,t7]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
   ·rcases t30 with t30|t30|t30|t30
    ·linarith only[bad,t0,t10,t16,t2,t24,t25,t26,t30,t31,t4,t7]
    ·rcases t15 with t15|t15
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t15,t16,t2,t24,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh1,t0,t10,t13,t2,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[bad,hh1,t0,t10,t13,t14,t24,t25,t30,t31,t4,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem siterow11_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow11_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,auxRaterow11_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (179) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh3|hh3
   ·rcases lt_or_ge r (180) with hh4|hh4
    ·linarith only[hh3,hh4,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·clear * - t0 t10 t11 t16 t18 t2 t23 t24 t28 t4 t7 t8 bad; omega
     ·linarith only[bad,hh4,t0,t10,t2,t23,t24,t25,t4,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·rcases t15 with t15|t15
      ·clear * - t0 t10 t11 t15 t16 t18 t2 t24 t28 t4 t7 t8 bad; omega
      ·rcases t27 with t27|t27
       ·linarith only[bad,hh4,t0,t10,t11,t15,t16,t23,t27,t28,t4,t7]
       ·rcases lt_or_ge ((r-e)/2) (90) with hh8|hh8
        ·linarith only[hh4,hh8,t12,t4]
        ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
   ·linarith only[bad,hh1,hh3,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem auxRaterow11_83_good70 (height:h=64) : auxRaterow11_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow11_83case0 base cur height
 ·exact siterow11_83case1 base cur height
 ·exact siterow11_83case2 base cur height
 ·exact siterow11_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70

section ProofsTEdgeCost10x70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem site10case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate10.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,edgeRate10,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (193) with hh3|hh3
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
   ·rcases lt_or_ge k (65) with hh3|hh3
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
private theorem site10case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate10.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,edgeRate10,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem site10case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate10.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,edgeRate10,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·linarith only[bad,t0,t10,t14,t16,t24,t25,t30,t31,t4,t5,t7]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[hh1,t12,t4,t5]
  ·rcases t27 with t27|t27
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t15,t16,t24,t25,t27,t31,t4,t5,t7]
    ·linarith only[bad,hh1,t0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
   ·rcases t15 with t15|t15
    ·linarith only[bad,t0,t10,t15,t16,t2,t24,t25,t27,t31,t4,t7]
    ·linarith only[bad,t0,t10,t15,t16,t2,t24,t27,t30,t4,t7]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t9]
private theorem site10case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤edgeRate10.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,edgeRate10,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·rcases lt_or_ge r (179) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge ((r-e)/2) (90) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t12,t13,t18,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh3,t0,t10,t11,t12,t14,t16,t2,t24,t28,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,t10,t11,t16,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem edgeRate10_good70 (height:h=64) : edgeRate10.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact site10case0 base cur height
 ·exact site10case1 base cur height
 ·exact site10case2 base cur height
 ·exact site10case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow10_30 : EdgeRate70 :=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem siterow10_30case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_30.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow10_30,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (193) with hh3|hh3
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
   ·rcases lt_or_ge k (65) with hh3|hh3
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
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases t16 with t16|t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t21,t22,t9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh3,hh5,t0,t10,t12,t13,t2,t21,t22,t9]
    ·linarith only[bad,hh0,hh3,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem siterow10_30case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_30.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow10_30,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow10_30case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_30.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow10_30,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 rcases t30 with t30|t30|t30|t30
 ·rcases t17 with t17|t17|t17
  ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t25,t31,t5,t7]
  ·linarith only[t17,t30,t31]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·rcases t17 with t17|t17|t17
  ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
  ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
 ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
 ·linarith only[bad,t0,t10,t13,t14,t24,t25,t30,t31,t4,t7,t9]
private theorem siterow10_30case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_30.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,auxRaterow10_30,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t28,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t8,t9]
theorem auxRaterow10_30_good70 (height:h=64) : auxRaterow10_30.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow10_30case0 base cur height
 ·exact siterow10_30case1 base cur height
 ·exact siterow10_30case2 base cur height
 ·exact siterow10_30case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def auxRaterow10_83 : EdgeRate70 :=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem siterow10_83case0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,auxRaterow10_83,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear * - hn;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[hh0,t12,t4,t5]
 ·rcases t21 with t21|t21|t21
  ·rcases t15 with t15|t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·rcases t20 with t20|t20|t20|t20
   ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·linarith only[t20,t21,t23]
   ·rcases lt_or_ge k (193) with hh3|hh3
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
   ·rcases lt_or_ge k (65) with hh3|hh3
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
private theorem siterow10_83case1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,auxRaterow10_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem siterow10_83case2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,auxRaterow10_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 rcases lt_or_ge r (102) with hh0|hh0
 ·rcases t26 with t26|t26
  ·rcases t30 with t30|t30|t30|t30
   ·rcases t17 with t17|t17|t17
    ·rcases t27 with t27|t27
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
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
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
  ·rcases t30 with t30|t30|t30|t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t10,t13,t14,t24,t25,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem siterow10_83case3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) : 0≤auxRaterow10_83.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0≤h-64 ∧ 0≤64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0≤5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,auxRaterow10_83,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear * - hn;omega
 rcases t18 with t18|t18|t18|t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·rcases lt_or_ge r (179) with hh1|hh1
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge r (180) with hh3|hh3
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·rcases t23 with t23|t23|t23|t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·rcases lt_or_ge k (167) with hh5|hh5
      ·linarith only[hh2,hh3,hh5,t1,t23,t28,t7]
      ·rcases lt_or_ge ((r-e)/2) (90) with hh6|hh6
       ·linarith only[hh3,hh6,t12,t4]
       ·rcases t15 with t15|t15
        ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
        ·rcases t27 with t27|t27
         ·linarith only[bad,hh3,hh5,t0,t10,t11,t14,t15,t16,t27,t28]
         ·linarith only[bad,hh6,t0,t10,t11,t12,t14,t15,t16,t23,t24,t27,t28]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem auxRaterow10_83_good70 (height:h=64) : auxRaterow10_83.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact siterow10_83case0 base cur height
 ·exact siterow10_83case1 base cur height
 ·exact siterow10_83case2 base cur height
 ·exact siterow10_83case3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70

section ProofsTEdgeCost8x70
set_option linter.all false
set_option Elab.async false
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
end ProofsTEdgeCost8x70
