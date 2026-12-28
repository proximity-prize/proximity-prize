import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE : EdgeRate70 :=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem uDOf (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain hh4|hh4:=lt_or_ge i 1
     ·linarith only[bad,hh0,hh3,hh4,t10,t12,t13,t21,t22,t5,t7,t9]
     ·linarith only[bad,hh0,hh4,t10,t12,t13,t2,t21,t22,t4,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOg (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t10,t12,t16,t17,t24,t26,t27,t31,t4,t7]
      ·linarith only[bad,hh4,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh6,hh7,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh6,hh7,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t10,t12,t16,t17,t24,t26,t27,t31,t4,t7]
       ·linarith only[bad,hh3,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·obtain hh5|hh5:=lt_or_ge i 1
      ·linarith only[bad,hh0,hh3,hh5,t10,t12,t15,t16,t24,t30,t5,t7]
      ·linarith only[bad,hh0,hh5,t10,t12,t15,t16,t2,t24,t30,t4,t7]
    ·obtain t27|t27:=t27
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t27,t30,t4]
      ·linarith only[bad,t10,t17,t2,t24,t25,t27,t30,t31,t4,t5,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·obtain hh6|hh6:=lt_or_ge w 1
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh5,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t26,t31]
        ·linarith only[bad,hh5,hh6,t0,t10,t12,t14,t16,t17,t2,t24,t30]
        ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh5,hh6,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
        ·linarith only[bad,hh5,hh6,t10,t12,t16,t17,t2,t24,t30,t4,t7]
        ·linarith only[bad,hh6,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
    ·linarith only[bad,t10,t14,t15,t16,t2,t24,t26,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDOi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t14,t18,t2,t24,t25,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 179
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh1,t10,t14,t2,t23,t24,t25,t4,t7,t8,t9]
    ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t10,t11,t15,t16,t18,t2,t24,t27,t28,t4,t7,t8]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t15,t16,t23,t27,t28,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge v 1
      ·linarith only[bad,hh2,hh6,t10,t11,t12,t16,t18,t2,t24,t27,t28,t4,t7]
      ·obtain hh7|hh7:=lt_or_ge k 335
       ·linarith only[hh6,hh7,t13,t2,t23,t24,t27,t28,t7]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 180
        ·linarith only[hh7,hh8,t12,t13,t18,t24,t27,t28,t4]
        ·obtain t15|t15:=t15
         ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t27,t28,t4,t7]
         ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t2,t24,t25,t28,t4,t8,t9]
theorem uApY (height:h=128) : uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOf base cur height
 ·exact uDOg base cur height
 ·exact uDOh base cur height
 ·exact uDOi base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043
section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256 /\ 0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDMl (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMm (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t31,t4,t5,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t10,t14,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,t10,t16,t17,t2,t24,t25,t27,t31,t4,t5,t7]
     ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t27,t30,t5,t7]
     ·linarith only[bad,t10,t17,t2,t24,t25,t27,t30,t31,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,t10,t14,t16,t17,t2,t24,t25,t27,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t30,t7]
      ·linarith only[bad,t0,t10,t17,t2,t24,t25,t27,t30,t31,t4,t7]
   ·linarith only[bad,t1,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDMn (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 717
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,hh1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t10,t2,t23,t24,t25,t26,t4,t7,t8,t9]
   ·linarith only[bad,hh1,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh1,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·obtain hh5|hh5:=lt_or_ge k 665
     ·linarith only[bad,hh1,hh5,t1,t10,t11,t15,t16,t2,t23,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge k 666
      ·obtain hh7|hh7:=lt_or_ge i 1
       ·linarith only[bad,hh1,hh6,hh7,t1,t10,t11,t15,t16,t23,t4,t7]
       ·linarith only[bad,hh1,hh5,hh7,t10,t11,t15,t16,t2,t28,t4]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh1,hh6,t0,t10,t11,t18,t24,t27,t28,t4,t8,t9]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 359
        ·linarith only[hh6,hh8,t12,t13,t18,t24,t27,t28,t4]
        ·linarith only[bad,hh8,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem uB9P (height:h=256) : uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMk base cur height
 ·exact uDMl base cur height
 ·exact uDMm base cur height
 ·exact uDMn base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk : EdgeRate70 :=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem uDOj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256 /\ 0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·linarith only[bad,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOk (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOl (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 263
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t30,t31,t4,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
   ·linarith only[bad,t0,t10,t13,t14,t24,t26,t3,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
 ·linarith only[bad,hh0,t1,t10,t16,t2,t24,t25,t3,t31,t7,t9]
private theorem uDOm (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) : 0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256 /\ 0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 359
  ·linarith only[bad,hh1,t0,t1,t10,t11,t12,t13,t18,t24,t28,t7,t8,t9]
  ·linarith only[bad,hh1,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUO (height:h=256) : uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOj base cur height
 ·exact uDOk base cur height
 ·exact uDOl base cur height
 ·exact uDOm base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70
section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMo (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain t22|t22|t22:=t22
  ·linarith only[hh0,t22]
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t20|t20|t20|t20:=t20
     ·linarith only[bad,t0,t10,t13,t14,t16,t20,t22,t23,t4,t5,t9]
     ·linarith only[t20,t22,t23]
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh2,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t22,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,t16,t19,t20,t22,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·obtain t20|t20|t20|t20:=t20
      ·linarith only[bad,t0,t10,t13,t14,t16,t2,t20,t22,t23,t4,t9]
      ·linarith only[t20,t22,t23]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t22,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t21|t21|t21:=t21
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh0,t10,t13,t15,t2,t21,t23,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,t10,t13,t15,t2,t21,t23,t4,t7,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t21,t23,t4,t5,t9]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t21,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t16,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t13,t16,t2,t21,t9]
private theorem uDMp (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDMq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 630
 ·linarith only[bad,hh0,t0,t10,t13,t2,t24,t25,t31,t4,t7,t9]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t31,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·linarith only[bad,hh2,hh4,t0,t10,t12,t16,t17,t24,t30,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh2,hh4,t0,t10,t12,t16,t17,t27,t30,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t30,t4,t7]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,hh0,t0,t10,t13,t14,t24,t25,t30,t4,t7,t9]
private theorem uDMr (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB9Q (height:256<=h) : uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMo base cur height
 ·exact uDMp base cur height
 ·exact uDMq base cur height
 ·exact uDMr base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl : EdgeRate70 :=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem uDOn (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain t22|t22|t22:=t22
  ·linarith only[hh0,t22]
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain t16|t16:=t16
    ·obtain t20|t20|t20|t20:=t20
     ·linarith only[bad,t10,t13,t14,t16,t20,t22,t23,t4,t5,t9]
     ·linarith only[t20,t22,t23]
     ·linarith only[bad,hh2,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,hh2,t11,t12,t13,t14,t16,t20,t22,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·obtain t20|t20|t20|t20:=t20
      ·linarith only[bad,t0,t10,t13,t14,t16,t2,t20,t22,t23,t4,t9]
      ·linarith only[t20,t22,t23]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t22,t23,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain t21|t21|t21:=t21
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh0,t10,t13,t15,t2,t21,t23,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,t10,t13,t15,t2,t21,t23,t4,t7,t9]
   ·linarith only[bad,hh0,t0,t10,t13,t14,t2,t21,t23,t4,t5,t9]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,hh0,t10,t13,t16,t19,t21,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,t10,t12,t13,t16,t19,t21,t7,t9]
      ·linarith only[bad,hh0,t1,t10,t13,t19,t2,t21,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,hh3,t10,t12,t13,t16,t19,t21,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh1,hh3,t0,t10,t12,t13,t16,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh0,hh5,t0,t10,t12,t13,t2,t21,t4,t7,t9]
private theorem uDOo (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOp (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t16,t17,t24,t26,t27,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh4,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t26,t27,t31,t4]
      ·linarith only[bad,hh4,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,t10,t12,t16,t17,t26,t27,t31,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t14,t16,t17,t24,t26,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t16,t17,t2,t26,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,hh3,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,t10,t15,t16,t24,t27,t30,t31,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,t24,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,t24,t7]
         ·linarith only[bad,hh0,hh7,hh8,t10,t12,t15,t16,t27,t30,t31,t4]
      ·linarith only[bad,hh3,t10,t15,t16,t2,t24,t27,t30,t31,t4,t7]
    ·obtain t15|t15:=t15
     ·obtain t17|t17|t17:=t17
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,t10,t12,t16,t17,t26,t27,t31,t4]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,t10,t12,t16,t17,t2,t24,t26,t31,t4,t7]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t31,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh3,t0,t10,t12,t15,t16,t27,t30,t31,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,t10,t12,t15,t16,t2,t24,t30,t31,t4,t7]
   ·clear * - t1 t10 t13 t2 t24 t26 t30 t31 t4 t7 t8 t9 bad; omega
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain t30|t30|t30|t30:=t30
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·linarith only[bad,t1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
private theorem uDOq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 717
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge D (-256)
   ·linarith only[bad,hh2,t1,t10,t11,t13,t18,t2,t24,t4,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,t1,t10,t13,t18,t2,t24,t4,t7,t8,t9]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem uBUP (height:256<=h) : uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOn base cur height
 ·exact uDOo base cur height
 ·exact uDOp base cur height
 ·exact uDOq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70
section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMc (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDMd (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDMe (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 199
 ·obtain hh1|hh1:=lt_or_ge w 132
  ·obtain t26|t26:=t26
   ·obtain t30|t30|t30|t30:=t30
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t5,t7]
      ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
     ·linarith only[hh4,t12,t4,t5]
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t25,t26,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
      ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
    ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
    ·linarith only[bad,t0,t10,t13,t14,t24,t26,t30,t31,t4,t7,t9]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
    ·linarith only[hh0,hh1,t13,t30,t31,t8]
    ·linarith only[bad,hh0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
  ·linarith only[bad,hh1,t10,t14,t16,t2,t24,t25,t3,t31,t7,t9]
 ·linarith only[bad,hh0,t0,t10,t14,t16,t2,t24,t25,t31,t7,t9]
private theorem uDMf (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t14,t16,t18,t24,t25,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t14,t18,t24,t25,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 359
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t24,t27,t28,t7,t8]
      ·linarith only[bad,hh3,t0,t10,t11,t14,t15,t16,t24,t27,t28,t7,t8]
     ·linarith only[bad,t0,t10,t11,t13,t14,t18,t2,t24,t27,t28,t7,t9]
   ·linarith only[bad,hh1,hh2,t10,t11,t14,t16,t18,t2,t24,t28,t7,t8]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uB9N (height:h=128) : uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMc base cur height
 ·exact uDMd base cur height
 ·exact uDMe base cur height
 ·exact uDMf base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD : EdgeRate70 :=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem uDOX (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t10,t11,t12,t13,t16,t2,t20,t23,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t16,t4]
     ·linarith only[bad,hh4,t0,t11,t12,t13,t16,t2,t20,t21,t23,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,t10,t12,t13,t16,t19,t21,t22,t7,t9]
      ·linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,t10,t12,t13,t16,t19,t21,t22,t7,t9]
     ·linarith only[hh3,t16,t21]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t2,t21,t22,t4,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOY (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t2,t24,t29,t4,t6,t9]
private theorem uDOZ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 134
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t26|t26:=t26
    ·obtain t17|t17|t17:=t17
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t26,t27,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t10,t12,t14,t16,t17,t24,t26,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t30,t31,t4,t5,t7]
    ·linarith only[bad,t10,t14,t16,t2,t24,t25,t26,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh0,t10,t12,t16,t17,t24,t26,t27,t5,t7]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,t10,t15,t17,t2,t24,t25,t27,t31,t4,t5,t7]
      ·linarith only[bad,t10,t15,t16,t2,t24,t25,t26,t27,t31,t4,t7]
     ·linarith only[bad,hh0,t10,t12,t15,t16,t24,t27,t30,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain t26|t26:=t26
       ·obtain t17|t17|t17:=t17
        ·linarith only[bad,hh4,t0,t10,t12,t14,t16,t17,t2,t24,t26,t7]
        ·linarith only[t15,t17,t31]
        ·linarith only[bad,t0,t10,t15,t17,t2,t24,t25,t27,t31,t4,t7]
       ·linarith only[bad,t10,t14,t15,t16,t2,t24,t25,t26,t31,t4,t7]
      ·linarith only[bad,hh4,t0,t10,t12,t14,t15,t16,t2,t24,t30,t7]
   ·linarith only[bad,hh1,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t9]
  ·linarith only[bad,hh1,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uDOa (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t10,t13,t18,t2,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 180
  ·obtain hh2|hh2:=lt_or_ge r 359
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,t10,t13,t2,t23,t24,t25,t26,t28,t4,t7,t8,t9]
     ·linarith only[bad,t1,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge w 667
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 179
       ·linarith only[hh6,t1,t12,t13,t18,t2,t24,t28,t4,t7,t8]
       ·linarith only[bad,hh2,hh3,hh5,hh6,t10,t11,t12,t16,t2,t23,t24,t8,t9]
      ·linarith only[hh2,hh5,t1,t18,t2,t28,t7]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,t1,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t10,t2,t23,t24,t25,t26,t4,t7,t8,t9]
    ·linarith only[bad,hh2,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge v 1
     ·obtain t15|t15:=t15
      ·linarith only[bad,t1,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
      ·linarith only[bad,hh2,hh4,t10,t11,t15,t16,t23,t28,t4,t7]
     ·linarith only[hh1,hh4,t12,t13,t18,t2,t24,t28,t4,t7,t8]
  ·linarith only[bad,hh1,t0,t10,t11,t12,t16,t18,t2,t24,t28,t4,t7,t8]
 ·linarith only[bad,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem uApX (height:h=128) : uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOX base cur height
 ·exact uDOY base cur height
 ·exact uDOZ base cur height
 ·exact uDOa base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj : EdgeRate70 :=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem uDOb (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·linarith only[bad,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
   ·linarith only[t20,t21,t23]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
      ·linarith only[bad,t0,t10,t11,t13,t14,t16,t19,t20,t4,t9]
      ·linarith only[bad,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9]
     ·linarith only[hh3,t16,t20,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t16,t2,t20,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
     ·linarith only[hh3,t16,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,t16,t20,t23,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,t16,t2,t20,t21,t9]
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t21,t22,t5,t7,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,hh3,t0,t10,t12,t13,t16,t22,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,t0,t10,t12,t13,t16,t2,t21,t22,t7,t9]
   ·linarith only[t21,t22,t23]
   ·linarith only[t21,t22,t23]
private theorem uDOc (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[bad,t0,t10,t11,t13,t14,t2,t24,t29,t6,t9]
private theorem uDOd (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain t26|t26:=t26
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t27|t27:=t27
    ·linarith only[bad,t0,t10,t14,t16,t17,t24,t25,t27,t31,t5,t7]
    ·linarith only[bad,t0,t10,t14,t16,t17,t2,t24,t26,t27,t31,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,t0,t10,t14,t17,t24,t25,t30,t31,t4,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t25,t26,t31,t7]
    ·linarith only[bad,hh3,t0,t10,t12,t14,t16,t17,t24,t30,t5,t7]
    ·linarith only[bad,t0,t10,t14,t17,t2,t24,t25,t30,t31,t5,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t26,t30,t31,t7,t9]
 ·obtain t30|t30|t30|t30:=t30
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t14,t16,t2,t24,t25,t26,t30,t31,t7]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,t0,t10,t13,t14,t2,t24,t25,t30,t31,t7,t9]
private theorem uDOe (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,t18,t2,t24,t28,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 359
    ·linarith only[hh2,hh3,t1,t13,t18,t24,t28,t7,t8]
    ·obtain t23|t23|t23|t23:=t23
     ·linarith only[bad,t0,t10,t11,t14,t16,t18,t23,t24,t28,t4,t7,t8]
     ·linarith only[bad,hh3,t0,t10,t13,t14,t18,t23,t24,t25,t7,t8,t9]
     ·linarith only[bad,t0,t10,t11,t13,t14,t23,t24,t28,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 180
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,t10,t11,t14,t15,t16,t18,t2,t24,t28,t7,t8]
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh3,hh5,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
        ·linarith only[bad,hh5,t0,t10,t11,t12,t13,t18,t24,t27,t28,t4,t7,t9]
      ·linarith only[bad,hh5,t0,t10,t11,t12,t14,t16,t18,t24,t28,t3,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 332
    ·linarith only[bad,hh1,hh3,t1,t10,t11,t13,t24,t28,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,t10,t11,t14,t18,t2,t24,t28,t8,t9]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t3,t8,t9]
theorem uBUN (height:h=128) : uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOb base cur height
 ·exact uDOc base cur height
 ·exact uDOd base cur height
 ·exact uDOe base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
