import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm:EdgeRate70:=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,aM,t21,aL⟩:=cur
 have aN:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain aL|aL|aL:=aL
 ·omega
 ·obtain t15|t15:=t15
  ·linarith only[bad,aO,t11,t13,t15,t2,aL,aN,t4,t6,t7,t9]
  ·linarith only[bad,t0,aO,t11,t13,t15,t2,aL,aN,t4,t7,t9]
 ·obtain aM|aM|aM|aM:=aM
  ·linarith only[bad,t0,aO,t13,t14,t2,aM,aL,aN,t4,t5,t9]
  ·linarith only[aM,aL,aN]
  ·omega
  ·omega
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aQ,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,aM,t18,t19,t20,t21,t22,t23,aP,aO,t26,t27,t28,t29,aL⟩:=cur
 have aN:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·obtain aM|aM|aM:=aM
  ·omega
  ·linarith only[aM,aL,aN]
  ·linarith only[bad,t0,aQ,t14,aM,aP,aO,aL,aN,t4,t5,t7]
 ·obtain t15|t15:=t15
  ·omega
  ·omega
 ·linarith only[bad,t0,aQ,t13,t2,aP,aO,aL,aN,t4,t7,t8,t9]
 ·linarith only[bad,aQ,t13,t14,t2,aP,aO,aL,aN,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aO,aP,aQ,t27⟩:=cur
 have aM:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aN,t11,aR,aL,aO,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,t0,aN,t13,aL,aO,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·have hr:6*g-10*h<=5*r+3*i:=by clear * - t7 aL aO t8 t1;omega
   have hk:2*g-r<=2*k+3*i:=by clear * - t7 aO t8 t1;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·linarith only[lo,hr,hk,bad,aN,t11,t13,t27,aM,t4,t9]
   rcases le_or_gt e (0:ℤ) with low|low
   ·linarith only[low,hr,hk,bad,t0,aN,t11,t13,t27,aM,t9]
   have rplus:6*g-10*h+1<=5*r:=by clear * - hr lo low t4 t12;omega
   have kplus:2*g-r+1<=2*k:=by clear * - hk lo low t4 t12;omega
   linarith only[rplus,kplus,bad,t0,aN,t11,t13,t27,aM,t4,t9]
  ·linarith only[bad,t0,aN,t11,t13,aL,t2,aO,t27,aM,t4,t7,t9]
 ·linarith only[bad,t0,aN,t11,aR,aL,aO,aP,aQ,aM,t4,t8,t9]
theorem K4N (height:256<=h):uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height
 ·exact a8 base cur height
 ·exact a9 base cur height
 ·exact ab base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275
section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU:EdgeRate70:=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aP,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,t0,aP,t11,t13,t15,t2,aL,aO,t4,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,aM,t11,t13,t14,t2,aL,aN,t4,t7,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aN:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aO,aQ,aL,t2,aP,aN,t4,t5,t7]
   ·linarith only[aL,aM,aN]
   ·linarith only[bad,floor,pos,aO,aL,t2,aP,aM,aN,t4,t5,t7]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aO,aQ,aL,t2,aP,aN,t4,t5,t7]
   ·linarith only[bad,floor,hh0,aO,t12,t14,aQ,aL,t2,aM,aN,t4,t7]
   ·linarith only[bad,floor,pos,aO,aL,t2,aP,aM,aN,t4,t5,t7]
  ·linarith only[bad,floor,pos,aO,t13,t2,aR,aP,aM,aN,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aO,t13,t2,aP,aM,aN,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aN,aP,aQ,t27⟩:=cur
 have aM:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,floor,pos,aO,t13,aL,aN,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,aO,t11,t13,aL,aN,t27,aM,t4,t7,t8,t9]
  ·linarith only[bad,pos,t0,aO,t11,t13,t14,aL,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,floor,aO,t11,aR,aL,t2,aN,aP,aQ,aM,t4,t8,t9]
theorem K4O (height:h=128):uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72
section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aO,aM,aN,aR⟩:=cur
 have aQ:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aN|aN|aN:=aN
  ·obtain t15|t15:=t15
   ·linarith only[bad,aP,t11,t13,t15,t2,aN,aQ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aP,t11,t13,t15,t2,aN,aQ,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,t0,aP,t13,t14,t2,aM,aN,aQ,t4,t5,t9]
   ·linarith only[aM,aN,aQ]
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,aP,t11,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,t14,aL,aO,aM,t9]
      ·linarith only[bad,t0,aP,t11,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,aL,aO,aM,t9]
     ·linarith only[hh3,aL,aM,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t11,t12,t13,aL,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aP,t11,t12,t13,aL,t2,aM,t9]
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,t11,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aO,aM,aN,t9]
      ·linarith only[bad,t0,t11,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,aL,aO,aM,aN,t9]
     ·linarith only[hh3,aL,aN,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aL,aM,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aL,t2,aM,aN,t9]
  ·obtain aR|aR|aR:=aR
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aP,t12,t13,aN,aR,t5,t7,t9]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t12,t13,aL,aR,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aP,t12,t13,aL,t2,aN,aR,t9]
   ·linarith only[aN,aR,aQ]
   ·linarith only[aN,aR,aQ]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aO,t17,t18,t19,t20,t21,t22,t23,aN,aP,t26,t27,t28,t29,aL⟩:=cur
 have aQ:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aM,t14,aO,aN,aP,aL,aQ,t4,t5,t7]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain hh2|hh2:=lt_or_ge k 1
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh2,aM,t15,aO,t2,aN,aP,aQ,t4,t5,t7]
    ·linarith only[bad,hh1,hh2,t0,aM,t12,t15,aO,aN,aL,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aM,t15,aO,aN,aP,t27,aQ,t4,t5,t7]
     ·linarith only[bad,hh1,hh2,t0,aM,t12,t15,aO,t27,aL,t4]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·linarith only[bad,hh4,t0,aM,t12,t15,aO,t2,aN,aP,aQ,t4,t7]
      ·linarith only[bad,hh4,t0,aM,t12,t15,aO,t2,aN,aL,t4,t7]
 ·linarith only[bad,t0,aM,t13,t14,aN,aP,aL,aQ,t4,t7,t8,t9]
 ·linarith only[bad,t0,aM,t13,t14,aN,aP,aL,aQ,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aN,aP,aQ,t27⟩:=cur
 have aM:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,t0,aO,t13,aL,aN,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,t0,aO,t11,t13,aL,aN,t27,aM,t4,t7,t8,t9]
  ·linarith only[bad,t0,aO,t11,t13,aL,t2,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t8,t9]
theorem K4P (height:h=128):uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70
section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aP,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aP,t11,t13,t15,t2,aL,aO,t4,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,aM,t11,t13,t2,aL,aN,t4,t7,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aN,aQ,aL,t2,aP,aO,t4,t5,t7]
   ·linarith only[aL,aM,aO]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aN,aQ,aL,t2,aP,aO,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,t27,aM,t5]
    ·linarith only[bad,pos,t0,aN,aQ,aL,t2,t27,aM,t4]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·linarith only[bad,floor,pos,aN,t13,t2,aR,aP,aM,aO,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aN,t13,t2,aP,aM,aO,t4,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aM,aP,aQ,t27⟩:=cur
 have aO:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,aM,aP,aQ,aO,t4,t7,t8]
 ·linarith only[bad,floor,pos,aN,t13,aL,aM,aP,aQ,aO,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge r 359
  ·linarith only[bad,hh2,pos,t1,aN,t11,t13,aL,aM,aO,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh2,pos,t0,aN,t11,aR,aL,aM,t27,aO,t4,t7,t8]
   ·linarith only[bad,pos,t0,aN,t11,t13,aL,t2,aM,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,t2,aM,aP,aQ,aO,t3,t8]
theorem K4Q (height:h=128):uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height pos floor
 ·exact aw base cur height pos floor
 ·exact aA base cur height pos floor
 ·exact aB base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72
section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-256/\0<=256-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aP,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aP,t11,t13,t15,t2,aL,aO,t4,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,t0,aP,t13,t14,t2,aM,aL,aO,t4,t5,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,t0,aP,t11,t13,t14,t2,aM,aO,t4,t5,t9]
    ·linarith only[bad,floor,t0,t11,t13,t14,t2,aM,aL,aO,t4,t5,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-256/\0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,aM,t11,t13,t2,aL,aN,t4,t7,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-256/\0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aN,aQ,aL,t2,aP,aO,t4,t5,t7]
   ·linarith only[aL,aM,aO]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,pos,aN,aQ,aL,t2,aP,aO,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,t27,aM,t5]
    ·linarith only[bad,pos,t0,aN,aQ,aL,t2,t27,aM,t4]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·linarith only[bad,floor,pos,aN,t13,t2,aR,aP,aM,aO,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aN,t13,t2,aP,aM,aO,t4,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aM,aP,aQ,t27⟩:=cur
 have aO:0<=h-256/\0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,aM,aP,aQ,aO,t4,t7,t8]
 ·linarith only[bad,floor,pos,aN,t13,aL,aM,aP,aQ,aO,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge e 1
  ·linarith only[bad,hh1,pos,t0,aN,t11,t13,t14,aL,aM,t7,t8,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 358
   ·linarith only[hh2,t1,t12,t13,aL,t2,aM,aO,t4,t7,t8]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh1,hh2,pos,t0,aN,t11,t12,aR,aL,aM,t27,aO,t7,t8]
    ·linarith only[bad,pos,t0,aN,t11,t13,aL,t2,aM,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,t2,aM,aP,aQ,aO,t3,t8]
theorem K4R (height:h=256):uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aC base cur height pos floor
 ·exact aD base cur height pos floor
 ·exact aF base cur height pos floor
 ·exact aG base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72
section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn:EdgeRate70:=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aP,aM,aL⟩:=cur
 have aO:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain aL|aL|aL:=aL
  ·linarith only[hh0,aL]
  ·obtain t15|t15:=t15
   ·linarith only[bad,aN,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·linarith only[bad,t0,aN,t11,t13,t15,t2,aL,aO,t4,t7,t9]
  ·obtain aP|aP|aP|aP:=aP
   ·linarith only[bad,t0,aN,t13,t14,t2,aP,aL,aO,t4,t5,t9]
   ·linarith only[aP,aL,aO]
   ·linarith only[bad,t0,aN,t11,t13,t14,t2,aP,aO,t4,t5,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,aP,aL,aO,t4,t5,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh1,t12,t4,t5]
  ·obtain aM|aM|aM:=aM
   ·obtain t15|t15:=t15
    ·linarith only[bad,hh0,aN,t13,t15,t2,aM,aO,t4,t6,t7,t9]
    ·linarith only[bad,hh0,t0,aN,t13,t15,t2,aM,aO,t4,t7,t9]
   ·linarith only[bad,hh0,t0,aN,t13,t14,t2,aM,aO,t4,t5,t9]
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,hh1,hh3,t0,aN,t12,t13,aQ,aM,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh0,hh3,hh5,t0,aN,t12,t13,t2,aM,t7,t9]
    ·linarith only[bad,hh0,hh1,hh3,aN,t12,t13,t2,aM,t4,t7,t9]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aN,t18,t19,t20,t21,t22,t23,aO,aS,aP,t27,t28,t29,aL⟩:=cur
 have aR:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aP|aP:=aP
  ·obtain aL|aL|aL|aL:=aL
   ·obtain aN|aN|aN:=aN
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·linarith only[bad,hh0,hh4,aM,t12,t14,aQ,aN,aO,aP,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,aM,t12,aQ,aN,aP,t27,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge k 3
        ·linarith only[bad,hh6,hh7,t0,aM,t12,t14,aQ,aN,aO,aP,t7]
        ·linarith only[bad,hh6,hh7,t0,aM,t12,aQ,aN,t2,aP,t4]
    ·linarith only[aN,aL,aR]
    ·linarith only[bad,t0,aM,aN,t2,aO,aS,aL,aR,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain aN|aN|aN:=aN
     ·obtain hh5|hh5:=lt_or_ge e 1
      ·linarith only[bad,hh5,t0,aM,t14,aQ,aN,aO,aS,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge w 1
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh0,hh5,hh6,t0,aM,t12,aQ,aN,aO,aP,t27]
        ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1
         ·linarith only[hh8,t12,t27,t4]
         ·linarith only[bad,hh6,hh8,t0,aM,t12,t14,aQ,aN,t2,aO,aP]
       ·linarith only[bad,hh0,hh6,aM,t12,aQ,aN,t2,aO,aP,t4,t7]
     ·linarith only[t15,aN,aR]
     ·linarith only[bad,t0,aM,t14,t15,aN,aO,aS,aR,t4,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·linarith only[bad,hh0,hh4,aM,t12,t14,t15,aQ,aO,aL,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh4,t0,aM,t12,t15,aQ,t27,aL,t4]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge k 3
        ·linarith only[bad,hh6,hh7,t0,aM,t12,t14,t15,aQ,aO,aL,t7]
        ·linarith only[bad,hh6,hh7,t0,aM,t12,t15,aQ,t2,aL,t4]
   ·linarith only[bad,t0,aM,t13,t14,aO,aP,aL,aR,t4,t7,t8,t9]
   ·linarith only[bad,t0,aM,t13,t14,aO,aP,aL,aR,t4,t7,t9]
  ·obtain aL|aL|aL|aL:=aL
   ·linarith only[bad,t0,aM,t14,aQ,aO,aS,aP,aL,aR,t4,t7]
   ·linarith only[bad,t0,aM,t14,aQ,aO,aS,aP,aL,aR,t4,t7]
   ·linarith only[bad,t0,aM,t13,t14,aO,aS,aL,aR,t4,t7,t8,t9]
   ·linarith only[bad,t0,aM,t13,t2,aO,aS,aL,aR,t4,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aL,t19,t20,t21,t22,t23,aN,aP,t26,t27⟩:=cur
 have aM:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aO,t11,aQ,aL,t2,aN,aP,aM,t4,t7,t8]
 ·linarith only[bad,t0,aO,t13,aL,t2,aN,aP,aM,t4,t7,t8,t9]
 ·linarith only[bad,t0,aO,t11,t13,aL,t2,aN,aM,t4,t7,t8,t9]
 ·linarith only[bad,t0,aO,t11,aQ,aL,t2,aN,aP,aM,t4,t8,t9]
theorem K4S (height:256<=h):uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
