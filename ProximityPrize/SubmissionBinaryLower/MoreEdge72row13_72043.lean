import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE:EdgeRate70:=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aY,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aX,aV,aW,aZ⟩:=cur
 have aU:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aW|aW|aW:=aW
  ·obtain t15|t15:=t15
   ·linarith only[bad,aY,t11,t13,t15,t2,aW,aU,t4,t6,t7,t9]
   ·linarith only[bad,t0,aY,t11,t13,t15,t2,aW,aU,t4,t7,t9]
  ·obtain aV|aV|aV|aV:=aV
   ·linarith only[bad,t0,aY,t13,t14,t2,aV,aW,aU,t4,t5,t9]
   ·linarith only[aV,aW,aU]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain aT|aT:=aT
     ·obtain aX|aX|aX|aX:=aX
      ·linarith only[bad,t0,aY,t11,t13,t14,aT,aX,aV,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aY,t11,t12,t13,t14,aT,aX,aV,aU,t9]
      ·linarith only[bad,hh0,aY,t11,t12,t13,t14,aT,aX,aV,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aY,t11,t12,t13,t14,aT,aX,aV,aU,t9]
     ·linarith only[hh3,aT,aV,aU]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aY,t11,t12,t13,aT,aU,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aY,t11,t12,t13,aT,t2,aV,aU,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain aT|aT:=aT
     ·obtain aX|aX|aX|aX:=aX
      ·linarith only[bad,t0,t11,t13,t14,aT,aX,aV,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aX,aV,aW,aU,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,aT,aX,aV,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aX,aV,aW,aU,t9]
     ·linarith only[hh3,aT,aW,aU]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aT,aV,aU,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aT,t2,aV,aW,aU,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain hh4|hh4:=lt_or_ge i 1
     ·linarith only[bad,hh0,hh3,hh4,aY,t12,t13,aW,aZ,t5,t7,t9]
     ·linarith only[bad,hh0,hh4,aY,t12,t13,t2,aW,aZ,t4,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aT,aZ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aY,t12,t13,aT,t2,aW,aZ,t7,t9]
   ·linarith only[aW,aZ,aU]
   ·linarith only[aW,aZ,aU]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aW,a_,aY,t27,t28,t29,aV⟩:=cur
 have aX:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aY|aY:=aY
  ·obtain aV|aV|aV|aV:=aV
   ·obtain aT|aT|aT:=aT
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,aU,t12,aZ,aT,aW,aY,t27,aX,t4,t7]
      ·linarith only[bad,hh4,aU,aZ,aT,t2,aW,aY,t27,aX,t4,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,aU,t12,aZ,aT,aY,t27,aX,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh6,hh7,t0,aU,t12,t14,aZ,aT,t2,aW,aY,aX]
        ·linarith only[bad,hh6,hh7,aU,t12,aZ,aT,t2,aW,aY,aX,t4,t7]
    ·linarith only[aT,aV,aX]
    ·linarith only[bad,aU,t14,aT,t2,aW,a_,aV,aX,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t15|t15:=t15
     ·obtain aT|aT|aT:=aT
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,aU,t12,aZ,aT,aW,aY,t27,aX,t4,t7]
       ·linarith only[bad,hh3,aU,aZ,aT,t2,aW,aY,t27,aX,t4,t7]
      ·linarith only[t15,aT,aX]
      ·linarith only[bad,hh3,aU,t15,aT,t2,aW,a_,aX,t4,t5,t7]
     ·obtain hh5|hh5:=lt_or_ge i 1
      ·linarith only[bad,hh0,hh3,hh5,aU,t12,t15,aZ,aW,aV,t5,t7]
      ·linarith only[bad,hh0,hh5,aU,t12,t15,aZ,t2,aW,aV,t4,t7]
    ·obtain t27|t27:=t27
     ·obtain aT|aT|aT:=aT
      ·linarith only[bad,hh0,hh3,t0,aU,t12,aZ,aT,aY,t27,aX,t4]
      ·linarith only[bad,hh0,hh3,t0,aU,t12,aZ,aT,t27,aV,t4]
      ·linarith only[bad,aU,aT,t2,aW,a_,t27,aV,aX,t4,t5,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·obtain hh6|hh6:=lt_or_ge w 1
       ·obtain aT|aT|aT:=aT
        ·linarith only[bad,hh5,hh6,t0,aU,t12,t14,aZ,aT,t2,aW,aY,aX]
        ·linarith only[bad,hh5,hh6,t0,aU,t12,t14,aZ,aT,t2,aW,aV]
        ·linarith only[bad,t0,aU,aT,t2,aW,a_,t27,aV,aX,t4,t7]
       ·obtain aT|aT|aT:=aT
        ·linarith only[bad,hh5,hh6,aU,t12,aZ,aT,t2,aW,aY,aX,t4,t7]
        ·linarith only[bad,hh5,hh6,aU,t12,aZ,aT,t2,aW,aV,t4,t7]
        ·linarith only[bad,hh6,aU,aT,t2,aW,a_,t27,aV,aX,t4,t7]
   ·linarith only[bad,t0,aU,t13,t2,aW,aY,aV,aX,t4,t7,t8,t9]
   ·linarith only[bad,t0,aU,t13,t2,aW,aY,aV,aX,t4,t7,t9]
  ·obtain aV|aV|aV|aV:=aV
   ·linarith only[bad,aU,t14,aZ,t2,aW,a_,aY,aV,aX,t4,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,aU,t14,t15,aZ,t2,aW,a_,aY,aX,t4,t7]
    ·linarith only[bad,aU,t14,t15,aZ,t2,aW,aY,aV,aX,t4,t7]
   ·linarith only[bad,t0,aU,t13,t2,aW,a_,aV,aX,t4,t7,t8,t9]
   ·linarith only[bad,t0,aU,t13,t2,aW,a_,aV,aX,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aW,aV,aZ,t26,t27⟩:=cur
 have aU:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aX,t11,aY,aT,t2,aV,aZ,aU,t4,t7,t8]
 ·linarith only[bad,aX,t13,t14,aT,t2,aV,aZ,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 179
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain aW|aW|aW|aW:=aW
    ·linarith only[bad,t0,aX,t11,aY,aT,t2,aW,aV,aU,t4,t7,t8]
    ·linarith only[bad,hh1,aX,t14,t2,aW,aV,aZ,t4,t7,t8,t9]
    ·linarith only[bad,t0,aX,t11,t13,t2,aW,aV,aU,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,aX,t11,t15,aY,aT,t2,aV,t27,aU,t4,t7,t8]
      ·linarith only[bad,hh2,t0,aX,t11,t12,t15,aY,aW,t27,aU,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge v 1
      ·linarith only[bad,hh2,hh6,aX,t11,t12,aY,aT,t2,aV,t27,aU,t4,t7]
      ·obtain hh7|hh7:=lt_or_ge k 335
       ·linarith only[hh6,hh7,t13,t2,aW,aV,t27,aU,t7]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 180
        ·linarith only[hh7,hh8,t12,t13,aT,aV,t27,aU,t4]
        ·obtain t15|t15:=t15
         ·linarith only[bad,t0,aX,t11,t15,aY,aT,t2,aV,t27,aU,t4,t7]
         ·linarith only[bad,hh8,t0,aX,t11,t12,t14,t15,aY,t2,aW,aV,t27,aU]
 ·linarith only[bad,t0,aX,t11,aY,aT,t2,aV,aZ,aU,t4,t8,t9]
theorem K0z (height:h=128):uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height
 ·exact a8 base cur height
 ·exact a9 base cur height
 ·exact ab base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043
section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aU,t17,t18,aY,aX,aT,aV⟩:=cur
 have aZ:0<=h-256/\0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aT|aT|aT:=aT
  ·obtain t15|t15:=t15
   ·linarith only[bad,aW,t11,t13,t15,t2,aT,aZ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aW,t11,t13,t15,t2,aT,aZ,t4,t7,t9]
  ·obtain aX|aX|aX|aX:=aX
   ·linarith only[bad,t0,aW,t13,t14,t2,aX,aT,aZ,t4,t5,t9]
   ·linarith only[aX,aT,aZ]
   ·linarith only[bad,hh0,t0,aW,t11,t12,t13,t14,t2,aX,aZ,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,aX,aT,aZ,t4,t9]
  ·obtain aV|aV|aV:=aV
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain aU|aU:=aU
     ·obtain aY|aY|aY|aY:=aY
      ·linarith only[bad,aW,t13,aU,aY,aT,aV,t4,t7,t9]
      ·linarith only[bad,hh0,aW,t12,t13,aU,aY,aT,aV,t7,t9]
      ·linarith only[bad,t1,aW,t13,aY,t2,aT,aV,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,aW,t12,t13,aU,aY,aT,aV,t7,t9]
     ·linarith only[hh3,aU,aT]
    ·obtain aU|aU:=aU
     ·linarith only[bad,hh0,hh3,t0,aW,t12,t13,aU,aV,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aU,t4]
      ·linarith only[bad,hh5,t0,aW,t12,t13,aU,t2,aT,aV,t9]
   ·linarith only[aT,aV,aZ]
   ·linarith only[aT,aV,aZ]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aV,aY,aZ,t27,t28,t29,aT⟩:=cur
 have aX:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aZ|aZ:=aZ
  ·obtain aT|aT|aT|aT:=aT
   ·obtain aU|aU|aU:=aU
    ·linarith only[bad,aW,t14,a_,aU,t2,aV,aY,aX,t4,t5,t7]
    ·linarith only[aU,aT,aX]
    ·linarith only[bad,aW,t14,aU,t2,aV,aY,aT,aX,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain aU|aU|aU:=aU
     ·linarith only[bad,aW,a_,aU,t2,aV,aY,t27,aX,t4,t5,t7]
     ·linarith only[bad,hh0,aW,t12,a_,aU,aV,t27,aT,t5,t7]
     ·linarith only[bad,aW,aU,t2,aV,aY,t27,aT,aX,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain aU|aU|aU:=aU
      ·linarith only[bad,aW,t14,a_,aU,t2,aV,aY,t27,aX,t4,t7]
      ·linarith only[bad,hh4,t0,aW,t12,t14,a_,aU,t2,aV,aT,t7]
      ·linarith only[bad,t0,aW,aU,t2,aV,aY,t27,aT,aX,t4,t7]
   ·linarith only[bad,t1,aW,t13,t2,aV,aZ,aT,aX,t4,t7,t8,t9]
   ·linarith only[bad,t0,aW,t13,t2,aV,aZ,aT,aX,t4,t7,t9]
  ·obtain aT|aT|aT|aT:=aT
   ·linarith only[bad,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t4,t7]
   ·linarith only[bad,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t4,t7]
   ·linarith only[bad,aW,t13,t14,t2,aV,aY,aT,aX,t4,t7,t8,t9]
   ·linarith only[bad,t0,aW,t13,t2,aV,aY,aT,aX,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aV,aX,aZ,a_,t27⟩:=cur
 have aW:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,aU,t11,aY,aT,t2,aX,aZ,a_,aW,t4,t7,t8]
 ·linarith only[bad,aU,t13,aT,t2,aX,aZ,a_,aW,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 717
  ·linarith only[hh1,t1,t13,aT,t2,aX,aW,t7,t8]
  ·obtain aV|aV|aV|aV:=aV
   ·linarith only[bad,hh1,aU,t11,aY,aT,t2,aV,aX,aW,t4,t7,t8]
   ·linarith only[bad,hh1,aU,t2,aV,aX,aZ,a_,t4,t7,t8,t9]
   ·linarith only[bad,hh1,aU,t11,t13,t2,aV,aX,aW,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh1,aU,t11,t15,aY,aT,t2,aX,aW,t4,t7,t8]
    ·obtain hh5|hh5:=lt_or_ge k 665
     ·linarith only[bad,hh1,hh5,t1,aU,t11,t15,aY,t2,aV,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge k 666
      ·obtain hh7|hh7:=lt_or_ge i 1
       ·linarith only[bad,hh1,hh6,hh7,t1,aU,t11,t15,aY,aV,t4,t7]
       ·linarith only[bad,hh1,hh5,hh7,aU,t11,t15,aY,t2,aW,t4]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh1,hh6,t0,aU,t11,aT,aX,t27,aW,t4,t8,t9]
       ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 359
        ·linarith only[hh6,hh8,t12,t13,aT,aX,t27,aW,t4]
        ·linarith only[bad,hh8,t0,aU,t11,t12,t14,t15,aY,t2,aV,aX,t27,aW]
 ·linarith only[bad,aU,t11,aY,aT,t2,aX,aZ,a_,aW,t4,t8,t9]
theorem K0B (height:h=256):uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height
 ·exact aj base cur height
 ·exact ak base cur height
 ·exact al base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk:EdgeRate70:=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aY,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,t19,aV,aU,aX⟩:=cur
 have aW:0<=h-256/\0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aU|aU|aU:=aU
  ·obtain t15|t15:=t15
   ·linarith only[bad,aY,t11,t13,t15,t2,aU,aW,t4,t6,t7,t9]
   ·linarith only[bad,t0,aY,t11,t13,t15,t2,aU,aW,t4,t7,t9]
  ·obtain aV|aV|aV|aV:=aV
   ·linarith only[bad,t0,aY,t13,t14,t2,aV,aU,aW,t4,t5,t9]
   ·linarith only[aV,aU,aW]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aY,t11,t12,t13,t14,aT,aV,aW,t4,t9]
    ·linarith only[bad,t0,aY,t11,t13,aT,t2,aV,aW,t4,t9]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,t4,t9]
    ·linarith only[bad,t0,t11,t13,aT,t2,aV,aU,aW,t4,t9]
  ·obtain aX|aX|aX:=aX
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aU,aX,t5,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aT,aX,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aY,t12,t13,aT,t2,aU,aX,t9]
   ·linarith only[aU,aX,aW]
   ·linarith only[aU,aX,aW]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aW,aY,aZ,t27,t28,t29,aT⟩:=cur
 have aV:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 263
 ·obtain aZ|aZ:=aZ
  ·obtain aT|aT|aT|aT:=aT
   ·obtain aU|aU|aU:=aU
    ·linarith only[bad,t0,aX,t14,a_,aU,aW,aY,aV,t4,t5,t7]
    ·linarith only[aU,aT,aV]
    ·linarith only[bad,t0,aX,t14,aU,aW,aY,aT,aV,t4,t5,t7]
   ·obtain aU|aU|aU:=aU
    ·linarith only[bad,t0,aX,t14,a_,aU,aW,aY,aV,t4,t5,t7]
    ·linarith only[bad,t0,aX,t14,a_,aU,aW,aT,aV,t4,t5,t7]
    ·linarith only[bad,t0,aX,t14,aU,aW,aY,aT,aV,t4,t5,t7]
   ·linarith only[bad,t0,aX,t13,t14,aW,aZ,t3,aT,aV,t7,t8,t9]
   ·linarith only[bad,t0,aX,t13,t14,t2,aW,aZ,aT,aV,t7,t9]
  ·obtain aT|aT|aT|aT:=aT
   ·linarith only[bad,t0,aX,t14,a_,t2,aW,aY,aZ,aT,aV,t7]
   ·linarith only[bad,t0,aX,t14,a_,t2,aW,aY,aZ,aT,aV,t7]
   ·linarith only[bad,hh0,t0,aX,t13,t14,aW,aY,aT,aV,t7,t8,t9]
   ·linarith only[bad,t0,aX,t13,t14,t2,aW,aY,aT,aV,t7,t9]
 ·linarith only[bad,hh0,t1,aX,a_,t2,aW,aY,t3,aV,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,t17,aT,t19,t20,t21,t22,t23,aV,aX,aY,t27⟩:=cur
 have aU:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aZ,aT,aV,aX,aY,aU,t3,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aX,aY,aU,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 359
  ·linarith only[bad,hh1,t0,t1,aW,t11,t12,t13,aT,aV,aU,t7,t8,t9]
  ·linarith only[bad,hh1,t0,aW,t11,t12,t14,aZ,aT,aV,aU,t3,t7,t8]
 ·linarith only[bad,t0,aW,t11,aZ,aT,aV,aX,aY,aU,t3,t8,t9]
theorem K0C (height:h=256):uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70
section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aU,t17,t18,aV,aT,aZ,aW⟩:=cur
 have aY:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain aW|aW|aW:=aW
  ·linarith only[hh0,aW]
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aW,aY,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aW,aY,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain aU|aU:=aU
    ·obtain aT|aT|aT|aT:=aT
     ·linarith only[bad,t0,aX,t13,t14,aU,aT,aW,aY,t4,t5,t9]
     ·linarith only[aT,aW,aY]
     ·obtain aV|aV|aV|aV:=aV
      ·linarith only[bad,t0,aX,t11,t13,t14,aU,aV,aT,t4,t9]
      ·linarith only[bad,hh2,t0,aX,t11,t12,t13,t14,aU,aV,aT,t9]
      ·linarith only[bad,t0,aX,t11,t13,t14,aU,aV,aT,t4,t9]
      ·linarith only[bad,hh2,t0,aX,t11,t12,t13,aU,aV,aT,t9]
     ·obtain aV|aV|aV|aV:=aV
      ·linarith only[bad,t0,t11,t13,t14,aU,aV,aT,aW,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,t14,aU,aV,aT,aW,t9]
      ·linarith only[bad,t0,t11,t13,t14,aU,aV,aT,aW,t4,t9]
      ·linarith only[bad,hh2,t0,t11,t12,t13,aU,aV,aT,aW,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aU,t4]
     ·obtain aT|aT|aT|aT:=aT
      ·linarith only[bad,t0,aX,t13,t14,aU,t2,aT,aW,aY,t4,t9]
      ·linarith only[aT,aW,aY]
      ·linarith only[bad,hh4,t0,aX,t11,t12,t13,aU,t2,aT,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,aU,t2,aT,aW,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh0,aX,t13,t15,t2,aZ,aY,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,aX,t13,t15,t2,aZ,aY,t4,t7,t9]
   ·linarith only[bad,hh0,t0,aX,t13,t14,t2,aZ,aY,t4,t5,t9]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh1,hh3,t0,aX,t12,t13,aZ,t5,t7,t9]
    ·obtain aU|aU:=aU
     ·linarith only[bad,hh0,hh1,hh3,t0,aX,t12,t13,aU,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aU,t4]
      ·linarith only[bad,hh0,hh5,t0,aX,t12,t13,aU,t2,aZ,t9]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aW,aY,t26,t27,t28,t29,aU⟩:=cur
 have aX:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 630
 ·linarith only[bad,hh0,t0,aV,t13,t2,aW,aY,aX,t4,t7,t9]
 ·obtain aU|aU|aU|aU:=aU
  ·obtain aT|aT|aT:=aT
   ·linarith only[bad,t0,aV,t14,aZ,aT,aW,aY,aX,t4,t5,t7]
   ·linarith only[aT,aU,aX]
   ·linarith only[bad,t0,aV,t14,aT,aW,aY,aU,aX,t4,t5,t7]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain aT|aT|aT:=aT
    ·linarith only[bad,t0,aV,t14,aZ,aT,aW,aY,aX,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·linarith only[bad,hh2,hh4,t0,aV,t12,aZ,aT,aW,aU,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh2,hh4,t0,aV,t12,aZ,aT,t27,aU,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,aV,t12,aZ,aT,t2,aW,aU,t4,t7]
    ·linarith only[bad,t0,aV,aT,t2,aW,aY,aU,aX,t4,t5,t7]
  ·linarith only[bad,hh0,t0,aV,t13,t14,aW,aU,aX,t4,t7,t8,t9]
  ·linarith only[bad,hh0,t0,aV,t13,t14,aW,aY,aU,t4,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,t17,aT,t19,t20,t21,t22,t23,aV,aX,aY,t27⟩:=cur
 have aU:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aZ,aT,aV,aX,aY,aU,t4,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aX,aY,aU,t4,t7,t8,t9]
 ·linarith only[bad,t0,aW,t11,t13,aT,t2,aV,aU,t4,t7,t8,t9]
 ·linarith only[bad,t0,aW,t11,aZ,aT,aV,aX,aY,aU,t4,t8,t9]
theorem K0D (height:256<=h):uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height
 ·exact aw base cur height
 ·exact aA base cur height
 ·exact aB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl:EdgeRate70:=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aZ,aU,aY,aX⟩:=cur
 have aW:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain aX|aX|aX:=aX
  ·linarith only[hh0,aX]
  ·obtain t15|t15:=t15
   ·linarith only[bad,aV,t11,t13,t15,t2,aX,aW,t4,t6,t7,t9]
   ·linarith only[bad,t0,aV,t11,t13,t15,t2,aX,aW,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh2,t12,t4,t5]
   ·obtain aT|aT:=aT
    ·obtain aU|aU|aU|aU:=aU
     ·linarith only[bad,aV,t13,t14,aT,aU,aX,aW,t4,t5,t9]
     ·linarith only[aU,aX,aW]
     ·linarith only[bad,hh2,aV,t11,t12,t13,t14,aT,aU,aW,t4,t9]
     ·linarith only[bad,hh2,t11,t12,t13,t14,aT,aU,aX,aW,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·obtain aU|aU|aU|aU:=aU
      ·linarith only[bad,t0,aV,t13,t14,aT,t2,aU,aX,aW,t4,t9]
      ·linarith only[aU,aX,aW]
      ·linarith only[bad,hh4,t0,aV,t11,t12,t13,aT,t2,aU,aW,t9]
      ·linarith only[bad,hh4,t0,t11,t12,t13,aT,t2,aU,aX,aW,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain aY|aY|aY:=aY
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh0,aV,t13,t15,t2,aY,aW,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,aV,t13,t15,t2,aY,aW,t4,t7,t9]
   ·linarith only[bad,hh0,t0,aV,t13,t14,t2,aY,aW,t4,t5,t9]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain aT|aT:=aT
     ·obtain aZ|aZ|aZ|aZ:=aZ
      ·linarith only[bad,hh0,aV,t13,aT,aZ,aY,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,aV,t12,t13,aT,aZ,aY,t7,t9]
      ·linarith only[bad,hh0,t1,aV,t13,aZ,t2,aY,t4,t7,t9]
      ·linarith only[bad,hh0,hh1,hh3,aV,t12,t13,aT,aZ,aY,t7,t9]
     ·linarith only[hh3,aT,aY]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh1,hh3,t0,aV,t12,t13,aT,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh0,hh5,t0,aV,t12,t13,t2,aY,t4,t7,t9]
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aV,a_,aY,t27,t28,t29,aX⟩:=cur
 have aU:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aY|aY:=aY
  ·obtain aX|aX|aX|aX:=aX
   ·obtain aT|aT|aT:=aT
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,aW,aZ,aT,aV,aY,t27,aU,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh4,hh6,hh7,t1,t12,aV,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,aV,t7]
         ·linarith only[bad,hh0,hh7,hh8,aW,t12,aZ,aT,aY,t27,aU,t4]
      ·linarith only[bad,hh4,aW,aZ,aT,t2,aV,aY,t27,aU,t4,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,aW,t12,aZ,aT,aY,t27,aU,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,aW,t12,aZ,aT,t2,aV,aY,aU,t4,t7]
    ·linarith only[aT,aX,aU]
    ·linarith only[bad,t0,aW,aT,t2,aV,a_,aX,aU,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain t15|t15:=t15
     ·obtain aT|aT|aT:=aT
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,aW,t14,aZ,aT,aV,aY,aU,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,aV,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,aV,t7]
         ·linarith only[bad,hh0,hh7,hh8,aW,t12,aZ,aT,t2,aY,aU,t4]
      ·linarith only[t15,aT,aU]
      ·linarith only[bad,hh3,aW,t15,aT,t2,aV,a_,aU,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·obtain hh6|hh6:=lt_or_ge e 1
       ·linarith only[bad,hh6,aW,t15,aZ,aV,t27,aX,aU,t5,t7]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[hh0,hh3,hh6,hh7,t1,t12,aV,t7]
        ·obtain hh8|hh8:=lt_or_ge k 0
         ·linarith only[hh0,hh6,hh8,t1,t12,t2,aV,t7]
         ·linarith only[bad,hh0,hh7,hh8,aW,t12,t15,aZ,t27,aX,aU,t4]
      ·linarith only[bad,hh3,aW,t15,aZ,t2,aV,t27,aX,aU,t4,t7]
    ·obtain t15|t15:=t15
     ·obtain aT|aT|aT:=aT
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh3,t0,aW,t12,aZ,aT,aY,t27,aU,t4]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,aW,t12,aZ,aT,t2,aV,aY,aU,t4,t7]
      ·linarith only[t15,aT,aU]
      ·linarith only[bad,t0,aW,t15,aT,t2,aV,a_,aU,t4,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh3,t0,aW,t12,t15,aZ,t27,aX,aU,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,t0,aW,t12,t15,aZ,t2,aV,aX,aU,t4,t7]
   ·clear * - t1 aW t13 t2 aV aY aX aU t4 t7 t8 t9 bad;omega
   ·linarith only[bad,t0,aW,t13,t2,aV,aY,aX,aU,t4,t7,t9]
  ·obtain aX|aX|aX|aX:=aX
   ·linarith only[bad,aW,t14,aZ,t2,aV,a_,aY,aX,aU,t4,t7]
   ·linarith only[bad,aW,t14,aZ,t2,aV,a_,aY,aX,aU,t4,t7]
   ·linarith only[bad,t1,aW,t13,t2,aV,a_,aX,aU,t4,t7,t8,t9]
   ·linarith only[bad,t0,aW,t13,t2,aV,a_,aX,aU,t4,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,t17,aT,t19,t20,t21,t22,t23,aU,aX,aY,t27⟩:=cur
 have aW:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,aV,t11,aZ,aT,t2,aU,aX,aY,aW,t4,t7,t8]
 ·linarith only[bad,aV,t13,aT,t2,aU,aX,aY,aW,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 717
  ·linarith only[hh1,t1,t13,aT,t2,aU,aW,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge D (-256)
   ·linarith only[bad,hh2,t1,aV,t11,t13,aT,t2,aU,t4,t7,t8,t9]
   ·linarith only[bad,hh1,hh2,t1,aV,t13,aT,t2,aU,t4,t7,t8,t9]
 ·linarith only[bad,aV,t11,aZ,aT,t2,aU,aX,aY,aW,t4,t8,t9]
theorem K0E (height:256<=h):uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aC base cur height
 ·exact aD base cur height
 ·exact aF base cur height
 ·exact aG base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70
section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aW,aU,aV,aZ⟩:=cur
 have aY:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aV|aV|aV:=aV
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aV,aY,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aV,aY,t4,t7,t9]
  ·obtain aU|aU|aU|aU:=aU
   ·linarith only[bad,t0,aX,t13,t14,t2,aU,aV,aY,t4,t5,t9]
   ·linarith only[aU,aV,aY]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain aT|aT:=aT
     ·obtain aW|aW|aW|aW:=aW
      ·linarith only[bad,t0,aX,t11,t13,t14,aT,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,t14,aT,aW,aU,t9]
      ·linarith only[bad,t0,aX,t11,t13,t14,aT,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,aT,aW,aU,t9]
     ·linarith only[hh3,aT,aU,aY]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aX,t11,t12,t13,aT,aY,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aX,t11,t12,t13,aT,t2,aU,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain aT|aT:=aT
     ·obtain aW|aW|aW|aW:=aW
      ·linarith only[bad,t0,t11,t13,t14,aT,aW,aU,aV,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aW,aU,aV,t9]
      ·linarith only[bad,t0,t11,t13,t14,aT,aW,aU,aV,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,aT,aW,aU,aV,t9]
     ·linarith only[hh3,aT,aV,aY]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aT,aU,aY,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aT,t2,aU,aV,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aX,t12,t13,aV,aZ,t5,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aX,t12,t13,aT,aZ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aX,t12,t13,aT,t2,aV,aZ,t9]
   ·linarith only[aV,aZ,aY]
   ·linarith only[aV,aZ,aY]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aV,aY,aZ,t27,t28,t29,aT⟩:=cur
 have aX:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 199
 ·obtain hh1|hh1:=lt_or_ge w 132
  ·obtain aZ|aZ:=aZ
   ·obtain aT|aT|aT|aT:=aT
    ·obtain aU|aU|aU:=aU
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,aW,t14,a_,aU,aV,aY,t27,t5,t7]
      ·linarith only[bad,t0,aW,t14,a_,aU,t2,aV,aZ,t27,t7]
     ·linarith only[aU,aT,aX]
     ·linarith only[bad,t0,aW,t14,aU,t2,aV,aY,aT,aX,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
     ·linarith only[hh4,t12,t4,t5]
     ·obtain aU|aU|aU:=aU
      ·linarith only[bad,hh4,t0,aW,t12,t14,a_,aU,aV,aY,aZ,t7]
      ·linarith only[bad,hh4,t0,aW,t12,t14,a_,aU,aV,aT,t5,t7]
      ·linarith only[bad,t0,aW,t14,aU,t2,aV,aY,aT,aX,t5,t7]
    ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t8,t9]
    ·linarith only[bad,t0,aW,t13,t14,aV,aZ,aT,aX,t4,t7,t9]
   ·obtain aT|aT|aT|aT:=aT
    ·linarith only[bad,t0,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t7]
    ·linarith only[bad,t0,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t7]
    ·linarith only[hh0,hh1,t13,aT,aX,t8]
    ·linarith only[bad,hh0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t9]
  ·linarith only[bad,hh1,aW,t14,a_,t2,aV,aY,t3,aX,t7,t9]
 ·linarith only[bad,hh0,t0,aW,t14,a_,t2,aV,aY,aX,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aX,t17,aT,t19,t20,t21,t22,t23,aV,aY,aZ,t27⟩:=cur
 have aU:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,t14,aX,aT,aV,aY,aU,t3,t7,t8]
 ·linarith only[bad,t0,aW,t13,t14,aT,aV,aY,aU,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 359
    ·linarith only[hh2,hh3,t1,t13,aT,aV,aU,t7,t8]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,aW,t11,t14,t15,aX,aT,aV,t27,aU,t7,t8]
      ·linarith only[bad,hh3,t0,aW,t11,t14,t15,aX,aV,t27,aU,t7,t8]
     ·linarith only[bad,t0,aW,t11,t13,t14,aT,t2,aV,t27,aU,t7,t9]
   ·linarith only[bad,hh1,hh2,aW,t11,t14,aX,aT,t2,aV,aU,t7,t8]
 ·linarith only[bad,t0,aW,t11,aX,aT,aV,aY,aZ,aU,t3,t8,t9]
theorem K0F (height:h=128):uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD:EdgeRate70:=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem aL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aZ,aW,aU,aV⟩:=cur
 have aY:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aU|aU|aU:=aU
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aU,aY,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aU,aY,t4,t7,t9]
  ·obtain aW|aW|aW|aW:=aW
   ·linarith only[bad,t0,aX,t13,t14,t2,aW,aU,aY,t4,t5,t9]
   ·linarith only[aW,aU,aY]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,aX,t11,t12,t13,t14,aT,aW,aY,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·linarith only[bad,hh4,t0,aX,t11,t12,t13,aT,t2,aW,aY,t9]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t11,t12,t13,t14,aT,aW,aU,aY,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·linarith only[bad,hh4,t0,t11,t12,t13,aT,t2,aW,aU,aY,t9]
  ·obtain aV|aV|aV:=aV
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain aT|aT:=aT
     ·obtain aZ|aZ|aZ|aZ:=aZ
      ·linarith only[bad,aX,t13,aT,aZ,aU,aV,t4,t7,t9]
      ·linarith only[bad,hh0,aX,t12,t13,aT,aZ,aU,aV,t7,t9]
      ·linarith only[bad,t1,aX,t13,aZ,t2,aU,aV,t4,t7,t9]
      ·linarith only[bad,hh0,hh3,aX,t12,t13,aT,aZ,aU,aV,t7,t9]
     ·linarith only[hh3,aT,aU]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aX,t12,t13,aT,aV,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aX,t12,t13,t2,aU,aV,t4,t7,t9]
   ·linarith only[aU,aV,aY]
   ·linarith only[aU,aV,aY]
private theorem aM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aN (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aV,a_,aU,t27,t28,t29,aY⟩:=cur
 have aX:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 134
  ·obtain aY|aY|aY|aY:=aY
   ·obtain aU|aU:=aU
    ·obtain aT|aT|aT:=aT
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,aW,t12,aZ,aT,aV,aU,t27,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·linarith only[bad,hh6,aW,t12,t14,aZ,aT,aV,aU,t4,t7]
     ·linarith only[aT,aY,aX]
     ·linarith only[bad,t0,aW,aT,t2,aV,a_,aY,aX,t4,t5,t7]
    ·linarith only[bad,aW,t14,aZ,t2,aV,a_,aU,aY,aX,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain aU|aU:=aU
      ·obtain aT|aT|aT:=aT
       ·linarith only[bad,hh0,aW,t12,aZ,aT,aV,aU,t27,t5,t7]
       ·linarith only[t15,aT,aX]
       ·linarith only[bad,aW,t15,aT,t2,aV,a_,t27,aX,t4,t5,t7]
      ·linarith only[bad,aW,t15,aZ,t2,aV,a_,aU,t27,aX,t4,t7]
     ·linarith only[bad,hh0,aW,t12,t15,aZ,aV,t27,aY,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain aU|aU:=aU
       ·obtain aT|aT|aT:=aT
        ·linarith only[bad,hh4,t0,aW,t12,t14,aZ,aT,t2,aV,aU,t7]
        ·linarith only[t15,aT,aX]
        ·linarith only[bad,t0,aW,t15,aT,t2,aV,a_,t27,aX,t4,t7]
       ·linarith only[bad,aW,t14,t15,aZ,t2,aV,a_,aU,aX,t4,t7]
      ·linarith only[bad,hh4,t0,aW,t12,t14,t15,aZ,t2,aV,aY,t7]
   ·linarith only[bad,hh1,aW,t13,t2,aV,a_,aY,aX,t4,t7,t8,t9]
   ·linarith only[bad,t0,aW,t13,t2,aV,a_,aY,aX,t4,t7,t9]
  ·linarith only[bad,hh1,t1,aW,aZ,t2,aV,a_,aX,t4,t7,t9]
private theorem aO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aU,t19,t20,t21,t22,aT,aW,aZ,a_,t27⟩:=cur
 have aV:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear * - hn;omega
 obtain aU|aU|aU|aU:=aU
 ·linarith only[bad,aX,t11,aY,aU,t2,aW,aZ,a_,aV,t4,t7,t8]
 ·linarith only[bad,aX,t13,aU,t2,aW,aZ,a_,aV,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 180
  ·obtain hh2|hh2:=lt_or_ge r 359
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·linarith only[hh2,hh3,t1,t13,aU,aW,aV,t7,t8]
    ·obtain aT|aT|aT|aT:=aT
     ·linarith only[bad,t1,aX,t11,aY,aU,t2,aT,aW,aV,t4,t7,t8]
     ·linarith only[bad,aX,t13,t2,aT,aW,aZ,a_,aV,t4,t7,t8,t9]
     ·linarith only[bad,t1,aX,t11,t13,t2,aT,aW,aV,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge w 667
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 179
       ·linarith only[hh6,t1,t12,t13,aU,t2,aW,aV,t4,t7,t8]
       ·linarith only[bad,hh2,hh3,hh5,hh6,aX,t11,t12,aY,t2,aT,aW,t8,t9]
      ·linarith only[hh2,hh5,t1,aU,t2,aV,t7]
   ·obtain aT|aT|aT|aT:=aT
    ·linarith only[bad,t1,aX,t11,aY,aU,t2,aT,aW,aV,t4,t7,t8]
    ·linarith only[bad,hh2,aX,t2,aT,aW,aZ,a_,t4,t7,t8,t9]
    ·linarith only[bad,hh2,aX,t11,t13,t2,aT,aW,aV,t4,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge v 1
     ·obtain t15|t15:=t15
      ·linarith only[bad,t1,aX,t11,t15,aY,aU,t2,aW,aV,t4,t7,t8]
      ·linarith only[bad,hh2,hh4,aX,t11,t15,aY,aT,aV,t4,t7]
     ·linarith only[hh1,hh4,t12,t13,aU,t2,aW,aV,t4,t7,t8]
  ·linarith only[bad,hh1,t0,aX,t11,t12,aY,aU,t2,aW,aV,t4,t7,t8]
 ·linarith only[bad,aX,t11,aY,aU,t2,aW,aZ,a_,aV,t4,t8,t9]
theorem K0A (height:h=128):uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aL base cur height
 ·exact aM base cur height
 ·exact aN base cur height
 ·exact aO base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj:EdgeRate70:=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem aP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aW,aU,aV,aZ⟩:=cur
 have aY:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aV|aV|aV:=aV
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aV,aY,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aV,aY,t4,t7,t9]
  ·obtain aU|aU|aU|aU:=aU
   ·linarith only[bad,t0,aX,t13,t14,t2,aU,aV,aY,t4,t5,t9]
   ·linarith only[aU,aV,aY]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain aT|aT:=aT
     ·obtain aW|aW|aW|aW:=aW
      ·linarith only[bad,t0,aX,t11,t13,t14,aT,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,t14,aT,aW,aU,t9]
      ·linarith only[bad,t0,aX,t11,t13,t14,aT,aW,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,t14,aT,aW,aU,t9]
     ·linarith only[hh3,aT,aU,aY]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aX,t11,t12,t13,aT,aY,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aX,t11,t12,t13,aT,t2,aU,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain aT|aT:=aT
     ·obtain aW|aW|aW|aW:=aW
      ·linarith only[bad,t0,t11,t13,t14,aT,aW,aU,aV,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aW,aU,aV,t9]
      ·linarith only[bad,t0,t11,t13,t14,aT,aW,aU,aV,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aW,aU,aV,t9]
     ·linarith only[hh3,aT,aV,aY]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aT,aU,aY,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aT,t2,aU,aV,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aX,t12,t13,aV,aZ,t5,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aX,t12,t13,aT,aZ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aX,t12,t13,aT,t2,aV,aZ,t7,t9]
   ·linarith only[aV,aZ,aY]
   ·linarith only[aV,aZ,aY]
private theorem aQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem aR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aV,aZ,aY,t27,t28,t29,aT⟩:=cur
 have aX:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain aY|aY:=aY
 ·obtain aT|aT|aT|aT:=aT
  ·obtain aU|aU|aU:=aU
   ·obtain t27|t27:=t27
    ·linarith only[bad,t0,aW,t14,a_,aU,aV,aZ,t27,aX,t5,t7]
    ·linarith only[bad,t0,aW,t14,a_,aU,t2,aV,aY,t27,aX,t7]
   ·linarith only[aU,aT,aX]
   ·linarith only[bad,t0,aW,t14,aU,aV,aZ,aT,aX,t4,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain aU|aU|aU:=aU
    ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aU,aV,aZ,aY,aX,t7]
    ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aU,aV,aT,t5,t7]
    ·linarith only[bad,t0,aW,t14,aU,t2,aV,aZ,aT,aX,t5,t7]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t8,t9]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t9]
 ·obtain aT|aT|aT|aT:=aT
  ·linarith only[bad,t0,aW,t14,a_,t2,aV,aZ,aY,aT,aX,t7]
  ·linarith only[bad,t0,aW,t14,a_,t2,aV,aZ,aY,aT,aX,t7]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t8,t9]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t9]
private theorem aS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aV,aZ,a_,t27⟩:=cur
 have aU:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t3,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aZ,a_,aU,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 358
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 359
    ·linarith only[hh2,hh3,t1,t13,aT,aV,aU,t7,t8]
    ·obtain aX|aX|aX|aX:=aX
     ·linarith only[bad,t0,aW,t11,t14,aY,aT,aX,aV,aU,t4,t7,t8]
     ·linarith only[bad,hh3,t0,aW,t13,t14,aT,aX,aV,aZ,t7,t8,t9]
     ·linarith only[bad,t0,aW,t11,t13,t14,aX,aV,aU,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 180
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,aW,t11,t14,t15,aY,aT,t2,aV,aU,t7,t8]
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh3,hh5,t0,aW,t11,t12,t15,aY,aX,t27,aU,t7]
        ·linarith only[bad,hh5,t0,aW,t11,t12,t13,aT,aV,t27,aU,t4,t7,t9]
      ·linarith only[bad,hh5,t0,aW,t11,t12,t14,aY,aT,aV,aU,t3,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 332
    ·linarith only[bad,hh1,hh3,t1,aW,t11,t13,aV,aU,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,aW,t11,t14,aT,t2,aV,aU,t8,t9]
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t3,t8,t9]
theorem K0G (height:h=128):uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aP base cur height
 ·exact aQ base cur height
 ·exact aR base cur height
 ·exact aS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
