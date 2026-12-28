import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgeCost3x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,t19,aV,t21,aU⟩:=cur
 have aX:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain aU|aU|aU:=aU
 ·obtain aT|aT:=aT
  ·linarith only[bad,t0,aW,t13,aT,aU,t3,t5,t6,t9]
  ·linarith only[bad,t0,aW,t13,aT,t2,aU,t3,t6,t9]
 ·obtain t15|t15:=t15
  ·linarith only[bad,aW,t11,t13,t15,t2,aU,aX,t3,t6,t7,t9]
  ·linarith only[bad,t0,aW,t11,t13,t15,t2,aU,aX,t3,t7,t9]
 ·obtain aV|aV|aV|aV:=aV
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aU,aX,t3,t5,t9]
  ·linarith only[aV,aU,aX]
  ·obtain aT|aT:=aT
   ·linarith only[bad,t0,aW,t11,t13,t14,aT,aV,t3,t5,t9]
   ·linarith only[bad,t0,aW,t11,t13,aT,t2,aV,t3,t9]
  ·obtain aT|aT:=aT
   ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,t3,t5,t9]
   ·linarith only[bad,t0,t11,t13,aT,t2,aV,aU,t3,t9]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aV,aY,aZ,t27,t28,t29,aT⟩:=cur
 have aX:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain aZ|aZ:=aZ
 ·obtain aT|aT|aT|aT:=aT
  ·obtain aU|aU|aU:=aU
   ·linarith only[bad,t0,aW,t14,a_,aU,t2,aV,aY,aX,t5,t7]
   ·linarith only[aU,aT,aX]
   ·linarith only[bad,t0,aW,t14,aU,t2,aV,aY,aT,aX,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain aU|aU|aU:=aU
    ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aU,t2,aV,aY,aX,t7]
    ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aU,aV,aT,t5,t7]
    ·linarith only[bad,t0,aW,t14,aU,t2,aV,aY,aT,aX,t5,t7]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t8,t9]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t9]
 ·obtain aT|aT|aT|aT:=aT
  ·linarith only[bad,t0,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t7]
  ·linarith only[bad,t0,aW,t14,a_,t2,aV,aY,aZ,aT,aX,t7]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t8,t9]
  ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aV,aX,aZ,a_,t27⟩:=cur
 have aW:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aU,t11,aY,aT,aX,aZ,a_,aW,t3,t7,t8]
 ·linarith only[bad,t0,aU,t13,aT,aX,aZ,a_,aW,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 45
   ·linarith only[bad,hh2,t1,aU,t11,t13,aT,aX,aW,t3,t7,t8,t9]
   ·obtain aV|aV|aV|aV:=aV
    ·linarith only[bad,t0,aU,t11,t14,aY,aT,aV,aX,t27,aW,t7,t8]
    ·linarith only[bad,hh2,t0,aU,t13,t14,aT,aV,aX,aZ,t7,t8,t9]
    ·linarith only[bad,t0,aU,t11,t13,t14,aV,aX,t27,aW,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aU,t11,t14,t15,aY,aT,aX,t27,aW,t7,t8]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh2,hh6,t0,aU,t11,t12,t15,aY,aV,t27,aW,t7]
      ·linarith only[bad,hh6,t0,aU,t11,t12,t14,t15,aY,aV,aW,t3,t7]
  ·linarith only[bad,t0,aU,t11,t13,t14,aT,t2,aX,t27,aW,t7,t9]
 ·linarith only[bad,t0,aU,t11,aY,aT,aX,aZ,a_,aW,t3,t8,t9]
theorem K0M (height:h=16):uyL.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height
 ·exact a8 base cur height
 ·exact a9 base cur height
 ·exact ab base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost3x70
section ProofsTEdgeCost0x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,t19,aV,t21,aU⟩:=cur
 have aX:0<=h-4/\0<=4-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aU|aU|aU:=aU
  ·obtain aT|aT:=aT
   ·linarith only[bad,hh0,t0,aW,t12,t13,aT,aU,t5,t6,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aW,t13,t15,aT,t2,aU,t4,t7,t9]
    ·linarith only[bad,t0,aW,t13,t15,aT,t2,aU,t4,t7,t9]
  ·obtain t15|t15:=t15
   ·linarith only[bad,aW,t11,t13,t15,t2,aU,aX,t4,t6,t7,t9]
   ·linarith only[bad,t0,aW,t11,t13,t15,t2,aU,aX,t4,t7,t9]
  ·obtain aV|aV|aV|aV:=aV
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aW,t12,t13,t14,aT,aV,aU,aX,t5,t9]
    ·linarith only[bad,t0,aW,t13,aT,t2,aV,aU,aX,t4,t9]
   ·linarith only[aV,aU,aX]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aW,t11,t12,t13,t14,aT,aV,aX,t5,t9]
    ·linarith only[bad,t0,aW,t11,t13,aT,t2,aV,aX,t4,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,aV,aU,aX,t5,t9]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aW,aT,t26,t27,t28⟩:=cur
 have aV:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain aT|aT:=aT
 ·linarith only[bad,t0,aU,t11,t13,t14,aW,aT,aV,t4,t7,t9]
 ·linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aX,a_,t18,t19,t20,t21,t22,t23,aU,aZ,aY,t27,b9,b7,aT⟩:=cur
 have aW:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aY|aY:=aY
  ·obtain aT|aT|aT|aT:=aT
   ·obtain a_|a_|a_:=a_
    ·linarith only[bad,hh0,t0,aV,t12,t14,aX,a_,aU,aZ,aW,t4,t7]
    ·linarith only[a_,aT,aW]
    ·linarith only[bad,hh0,t0,aV,t12,t14,a_,aU,aZ,aT,aW,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·linarith only[bad,hh0,t0,aV,t12,t15,aX,aU,aZ,aY,t27,t7]
     ·linarith only[bad,hh0,t0,aV,t12,t15,aX,aU,t27,aT,t5,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aV,t15,aX,t2,aU,aY,t27,t4,t7]
     ·linarith only[bad,t0,aV,t15,aX,t2,aU,t27,aT,t4,t7]
   ·linarith only[bad,t0,aV,t13,t2,aU,aY,aT,aW,t4,t7,t8,t9]
   ·linarith only[bad,t0,aV,t13,t2,aU,aY,aT,aW,t4,t7,t9]
  ·obtain aT|aT|aT|aT:=aT
   ·linarith only[bad,t0,aV,t14,aX,aU,aZ,aY,aT,aW,t4,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aV,t14,t15,aX,aU,aZ,aY,aW,t4,t7]
    ·linarith only[bad,t0,aV,t14,t15,aX,aU,aY,aT,aW,t4,t7]
   ·linarith only[bad,t0,aV,t13,t2,aU,aZ,aT,aW,t4,t7,t8,t9]
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·obtain b7|b7:=b7
     ·linarith only[bad,t0,aV,aX,t2,aU,b9,b7,aT,aW,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 4
      ·linarith only[hh3,hh5,t12,t13,aT,aW,t4]
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,aV,t15,aX,t2,aU,b7,aT,aW,t4,t7]
       ·linarith only[bad,hh5,t0,aV,t12,t14,t15,aX,t2,aU,b7,aW,t7]
    ·linarith only[bad,hh3,aV,t13,t2,aU,aZ,aT,aW,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aW,aV,aZ,a_,t27⟩:=cur
 have aU:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aX,t11,aY,aT,aV,aZ,a_,aU,t4,t7,t8]
 ·linarith only[bad,t0,aX,t13,aT,aV,aZ,a_,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 11
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 12
    ·linarith only[hh2,hh3,t1,t13,aT,aV,aU,t7,t8]
    ·obtain aW|aW|aW|aW:=aW
     ·linarith only[bad,t0,aX,t11,t14,aY,aT,aW,aV,aU,t4,t7,t8]
     ·linarith only[bad,hh3,t0,aX,aW,aV,aZ,t4,t7,t8,t9]
     ·linarith only[bad,t0,aX,t11,t13,t14,aW,aV,aU,t4,t7,t8,t9]
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,aX,t11,t15,aY,aT,t2,aV,aU,t4,t7,t8]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 6
       ·linarith only[hh3,hh6,t12,t4]
       ·linarith only[bad,hh6,t0,aX,t11,t12,t14,t15,aY,t2,aW,aU,t7]
   ·linarith only[bad,hh1,hh2,aX,t11,aY,t2,aV,aU,t4,t7,t8]
 ·linarith only[bad,t0,aX,t11,aY,aT,aV,aZ,a_,aU,t4,t8,t9]
theorem K0N (height:h=4):uyC.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height
 ·exact aj base cur height
 ·exact ak base cur height
 ·exact al base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost0x70
section ProofsMoreEdge72row1_72315
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxo:EdgeRate70:=⟨30,185,-194,-132,270,-259,88,250,66,15⟩
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,t19,aW,aU,aY⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aU|aU|aU:=aU
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aU,aV,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aU,aV,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain aW|aW|aW|aW:=aW
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,aX,t12,t13,t14,aT,aW,aU,aV,t4,t9]
     ·linarith only[bad,t0,aX,t13,aT,t2,aW,aU,aV,t4,t9]
    ·linarith only[aW,aU,aV]
    ·linarith only[bad,hh0,hh2,aX,t11,t12,t13,t14,t2,aW,aV,t4,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aW,aU,aV,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aT,t2,aW,aU,aV,t9]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,hh2,t0,aX,t11,t12,t13,aT,aV,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·linarith only[bad,hh2,hh4,t0,aX,t11,t12,t13,t2,aV,t4,t9]
  ·obtain aY|aY|aY:=aY
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aX,t12,t13,aT,aU,aY,t5,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·linarith only[bad,hh4,t0,aX,t12,t13,aT,t2,aU,aY,t7,t9]
   ·linarith only[aU,aY,aV]
   ·linarith only[aU,aY,aV]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aT,t18,t19,t20,t21,t22,t23,aV,aY,aZ,t27,t28,t29,aU⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge w 9
 ·obtain aZ|aZ:=aZ
  ·obtain aU|aU|aU|aU:=aU
   ·obtain aT|aT|aT:=aT
    ·obtain t27|t27:=t27
     ·linarith only[bad,t0,aW,t14,a_,aT,aV,aY,t27,t5,t7]
     ·linarith only[bad,t0,aW,t14,a_,aT,t2,aV,aZ,t27,t7]
    ·linarith only[aT,aU,aX]
    ·linarith only[bad,t0,aW,t14,aT,t2,aV,aY,aU,aX,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
    ·linarith only[hh3,t12,t4,t5]
    ·obtain aT|aT|aT:=aT
     ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aT,aV,aY,aZ,t7]
     ·linarith only[bad,hh3,t0,aW,t12,t14,a_,aT,aV,aU,t5,t7]
     ·linarith only[bad,hh3,t0,aW,t12,t14,aT,t2,aV,aY,aU,aX,t7]
   ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aU,aX,t7,t8,t9]
   ·linarith only[bad,t0,aW,t13,t14,t2,aV,aZ,aU,aX,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge r 15
   ·obtain hh3|hh3:=lt_or_ge D 18
    ·linarith only[bad,hh0,hh2,hh3,aW,t13,t14,t2,aV,aY,aX,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 7
     ·obtain aU|aU|aU|aU:=aU
      ·obtain aT|aT|aT:=aT
       ·linarith only[bad,t0,aW,t14,a_,aT,t2,aV,aY,aZ,aX,t7]
       ·linarith only[aT,aU,aX]
       ·linarith only[bad,t0,aW,t14,aT,t2,aV,aY,aZ,aU,aX,t7]
      ·obtain aT|aT|aT:=aT
       ·linarith only[bad,t0,aW,t14,a_,aT,t2,aV,aY,aZ,aX,t7]
       ·linarith only[bad,t0,aW,t14,a_,aT,t2,aV,aZ,aU,aX,t7]
       ·linarith only[bad,t0,aW,t14,aT,t2,aV,aY,aZ,aU,aX,t7]
      ·linarith only[bad,hh3,t0,aW,t13,t14,t2,aV,aU,aX,t7,t8,t9]
      ·linarith only[bad,hh2,hh3,hh4,aW,t12,t13,t2,aV,aU,aX,t7,t9]
     ·linarith only[bad,hh0,hh2,hh4,t0,aW,t12,t14,a_,aV,aY,aX,t9]
   ·linarith only[bad,hh0,hh2,t0,aW,t14,a_,t2,aV,aY,aX,t9]
 ·linarith only[bad,hh0,t1,aW,a_,t2,aV,aY,t3,aX,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aU,aZ,a_,t27⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,aU,aZ,a_,aV,t3,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aU,aZ,a_,aV,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,aT,t2,aU,aV,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 23
    ·linarith only[hh2,hh3,t1,t13,aT,aU,aV,t7,t8]
    ·obtain aX|aX|aX|aX:=aX
     ·linarith only[bad,t0,aW,t11,t14,aY,aT,aX,aU,aV,t4,t7,t8]
     ·linarith only[bad,hh3,t0,aW,t13,t14,aT,aX,aU,aZ,t7,t8,t9]
     ·linarith only[bad,t0,aW,t11,t13,t14,aX,aU,aV,t4,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 12
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,aW,t11,t14,t15,aY,aT,t2,aU,aV,t7,t8]
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh3,hh5,t0,aW,t11,t12,t15,aY,aX,t27,aV,t7]
        ·linarith only[bad,hh5,t0,aW,t11,t12,t13,aT,aU,t27,aV,t4,t7,t9]
      ·linarith only[bad,hh5,t0,aW,t11,t12,t14,aY,aT,aU,aV,t3,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 20
    ·linarith only[bad,hh1,hh2,hh3,t1,aW,t11,t13,aU,t3,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,hh3,aW,t11,t14,aT,t2,aU,aV,t8,t9]
 ·linarith only[bad,t0,aW,t11,aY,aT,aU,aZ,a_,aV,t3,t8,t9]
theorem K0O (height:h=8):uxo.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row1_72315
section ProofsMoreEdge72row2_72046
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvG:EdgeRate70:=⟨18,118,-135,-79,270,-270,53,0,39,9⟩
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aY,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aV,aU,aW,aZ⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aW|aW|aW:=aW
  ·obtain t15|t15:=t15
   ·linarith only[bad,t0,aY,t11,t13,t15,aW,aX,t4,t6,t7,t9]
   ·linarith only[bad,t0,aY,t11,t13,t15,t2,aW,aX,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain aU|aU|aU|aU:=aU
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,aY,t12,t13,t14,aT,aU,aW,aX,t4,t9]
     ·linarith only[bad,t0,aY,t13,aT,t2,aU,aW,aX,t4,t9]
    ·linarith only[aU,aW,aX]
    ·linarith only[bad,hh0,hh2,aY,t11,t12,t13,t14,t2,aU,aX,t4,t9]
    ·obtain aT|aT:=aT
     ·obtain aV|aV|aV|aV:=aV
      ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,aW,aX,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,aX,t9]
      ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,aW,aX,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,aX,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh6,t12,aT,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,aT,t2,aU,aW,aX,t9]
   ·obtain aU|aU|aU|aU:=aU
    ·linarith only[bad,hh0,hh2,t0,aY,t12,t13,t2,aU,t4,t9]
    ·linarith only[aU,aW,aX]
    ·obtain aV|aV|aV|aV:=aV
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh2,t0,aY,t11,t13,t14,aT,aV,aU,t4,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,aV,t4]
       ·linarith only[bad,hh6,t0,aY,t11,t12,t13,aT,aV,t2,aU,aX,t9]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,hh2,t0,aY,t11,t12,t13,t14,aT,aV,aU,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh2,t0,aY,t11,t13,t14,aT,aV,aU,t4,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,hh2,t0,aY,t11,t12,t13,t14,aT,aV,aU,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,aT,t4]
       ·linarith only[bad,hh6,t0,aY,t11,t12,t13,aT,aV,t2,aU,aX,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,aU,aX,t4,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aT,aW,aZ,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh3,hh5,t0,aY,t12,t13,t2,aW,aZ,t7,t9]
    ·linarith only[bad,hh3,t0,t1,aY,t13,aW,aZ,t4,t7,t9]
   ·linarith only[aW,aZ,aX]
   ·linarith only[aW,aZ,aX]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,aT,t18,t19,t20,t21,t22,t23,aW,a_,aZ,t27,t28,b7,aX⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 18
  ·obtain hh2|hh2:=lt_or_ge w 11
   ·obtain hh3|hh3:=lt_or_ge c 22
    ·obtain aX|aX|aX|aX:=aX
     ·linarith only[hh3,aY,aX,aU]
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·linarith only[hh3,t15,aY,aU]
       ·linarith only[bad,hh0,t0,aV,t12,t15,aY,aW,t27,aX,aU,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t15|t15:=t15
        ·linarith only[hh3,t15,aY,aU]
        ·linarith only[bad,hh6,t0,aV,t12,t15,aY,t2,aW,aX,aU,t4,t7]
     ·linarith only[hh1,hh2,t13,aX,aU,t8]
     ·obtain hh5|hh5:=lt_or_ge k 7
      ·linarith only[bad,hh5,aV,t13,t2,aW,a_,aX,aU,t4,t7,t9]
      ·obtain hh6|hh6:=lt_or_ge v 1
       ·linarith only[bad,hh5,hh6,t0,aV,t13,a_,aX,aU,t4,t9]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 8
        ·linarith only[hh6,hh7,t12,t13,t2,aX,aU,t4]
        ·obtain b7|b7:=b7
         ·linarith only[bad,hh1,aV,aY,t2,aW,a_,b7,aX,aU,t4,t7]
         ·linarith only[bad,hh7,t0,aV,t12,aY,t2,aW,b7,aX,aU,t4,t7]
    ·obtain aZ|aZ:=aZ
     ·obtain t27|t27:=t27
      ·obtain t15|t15:=t15
       ·obtain aT|aT|aT:=aT
        ·obtain hh8|hh8:=lt_or_ge w 1
         ·linarith only[bad,hh0,hh8,t0,aV,t12,aY,aT,aW,aZ,t27,t7]
         ·linarith only[bad,hh8,t0,t1,aV,aY,aT,aW,aZ,t4,t7]
        ·linarith only[t15,aT,aU]
        ·linarith only[bad,hh0,t0,aV,t12,t15,aT,aW,a_,t27,aU,t4,t7]
       ·linarith only[bad,hh0,hh3,t0,aV,t12,t15,aW,aZ,t27,aU,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,t27,t4]
       ·obtain t15|t15:=t15
        ·obtain aT|aT|aT:=aT
         ·obtain hh9|hh9:=lt_or_ge w 1
          ·linarith only[bad,hh6,hh9,t0,aV,t12,t14,aY,aT,aW,aZ,t4]
          ·linarith only[bad,hh6,hh9,t0,aV,t12,aY,aT,aW,aZ,t4,t7]
         ·linarith only[t15,aT,aU]
         ·linarith only[bad,hh6,t0,aV,t12,t15,aT,t2,aW,aZ,aU,t4,t7]
        ·linarith only[bad,hh3,hh6,t0,aV,t12,t15,t2,aW,aZ,aU,t4,t7]
     ·obtain aT|aT|aT:=aT
      ·linarith only[bad,t0,aV,aY,aT,t2,aW,a_,aZ,aU,t4,t7]
      ·linarith only[bad,hh3,t0,aV,aT,t2,aW,a_,aZ,aU,t4,t7]
      ·linarith only[bad,t0,aV,t13,aT,t2,aW,a_,aZ,aU,t4,t7]
   ·linarith only[bad,hh1,hh2,t0,aV,aY,aW,a_,aU,t4,t7,t9]
  ·linarith only[bad,hh1,t0,aV,t14,aY,aW,a_,aU,t4,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aV,aZ,t26,t27⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,t2,aV,aZ,aU,t4,t7,t8]
 ·linarith only[bad,t0,aW,t13,t14,aT,aV,aZ,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge i 1
  ·obtain hh2|hh2:=lt_or_ge r 23
   ·linarith only[hh1,hh2,t1,t13,aT,aV,aU,t7,t8]
   ·obtain aX|aX|aX|aX:=aX
    ·linarith only[bad,t0,aW,t11,aY,aT,t2,aX,aV,aU,t4,t7,t8]
    ·linarith only[bad,hh2,t0,aW,t13,t14,aT,aX,aV,t4,t7,t8,t9]
    ·linarith only[bad,t0,aW,t11,t13,t2,aX,aV,aU,t4,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aW,t11,t14,t15,aY,aT,aV,aU,t4,t7,t8]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh2,t0,aW,t11,t15,aY,aX,t27,aU,t4,t7]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 12
       ·linarith only[bad,hh6,t0,aW,t11,t12,t13,aT,aV,t27,aU,t4,t7,t9]
       ·linarith only[bad,hh6,t0,aW,t11,t12,t14,t15,aY,t2,aX,aV,t27,aU]
  ·linarith only[bad,hh1,aW,t11,t13,aT,t2,aV,aU,t4,t7,t8,t9]
 ·linarith only[bad,t0,aW,t11,aY,aT,t2,aV,aZ,aU,t4,t8,t9]
theorem K0K (height:h=8):uvG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height
 ·exact aw base cur height
 ·exact aA base cur height
 ·exact aB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row2_72046
section ProofsTEdgeCost1x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,t19,aU,t21,aV⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aV|aV|aV:=aV
  ·obtain aT|aT:=aT
   ·linarith only[bad,hh0,t0,aW,t12,t13,aT,aV,t5,t6,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aW,t13,t15,aT,t2,aV,t4,t7,t9]
    ·linarith only[bad,t0,aW,t13,t15,aT,t2,aV,t4,t7,t9]
  ·obtain t15|t15:=t15
   ·linarith only[bad,aW,t11,t13,t15,t2,aV,aX,t4,t6,t7,t9]
   ·linarith only[bad,t0,aW,t11,t13,t15,t2,aV,aX,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain aU|aU|aU|aU:=aU
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,aW,t12,t13,t14,aT,aU,aV,aX,t5,t9]
     ·linarith only[bad,t0,aW,t13,aT,t2,aU,aV,aX,t4,t9]
    ·linarith only[aU,aV,aX]
    ·linarith only[bad,hh0,hh2,aW,t11,t12,t13,t14,t2,aU,aX,t5,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aU,aV,t5,t9]
     ·linarith only[bad,t0,t11,t13,aT,t2,aU,aV,t4,t9]
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,hh2,t0,aW,t11,t12,t13,aT,aX,t5,t9]
    ·obtain aU|aU|aU|aU:=aU
     ·linarith only[bad,hh2,t0,aW,t13,aT,t2,aU,t4,t9]
     ·linarith only[aU,aV,aX]
     ·linarith only[bad,t0,aW,t11,t13,aT,t2,aU,t4,t9]
     ·linarith only[bad,hh2,t0,t11,t13,aT,t2,aU,aX,t4,t9]
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aV,aY,t26,t27,t28,t29,aU⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 16
  ·obtain aU|aU|aU|aU:=aU
   ·obtain aT|aT|aT:=aT
    ·linarith only[bad,hh0,t0,aW,t12,t14,aZ,aT,t2,aV,aY,aX,t7]
    ·linarith only[aT,aU,aX]
    ·linarith only[bad,t0,aW,aT,t2,aV,aY,aU,aX,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain aT|aT|aT:=aT
     ·linarith only[bad,hh0,t0,aW,t12,aZ,aT,aV,aY,t27,aX,t5,t7]
     ·linarith only[bad,hh0,t0,aW,t12,aZ,aT,aV,t27,aU,t5,t7]
     ·linarith only[bad,t0,aW,aT,aV,aY,t27,aU,aX,t4,t5,t7]
    ·obtain aT|aT|aT:=aT
     ·linarith only[bad,t0,aW,aZ,aT,t2,aV,aY,t27,aX,t4,t7]
     ·linarith only[bad,t0,aW,aZ,aT,t2,aV,t27,aU,t4,t7]
     ·linarith only[bad,t0,aW,aT,t2,aV,aY,t27,aU,aX,t4,t7]
   ·linarith only[bad,hh1,aW,t13,t2,aV,aY,aU,aX,t4,t7,t8,t9]
   ·linarith only[bad,hh1,aW,t13,t2,aV,aY,aU,aX,t4,t7,t9]
  ·linarith only[bad,hh1,t0,aW,t14,aZ,aV,aY,aX,t4,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aV,aZ,a_,t27⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,aU,t4,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aZ,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain hh3|hh3:=lt_or_ge i 1
    ·obtain hh4|hh4:=lt_or_ge r 23
     ·linarith only[hh3,hh4,t1,t13,aT,aV,aU,t7,t8]
     ·obtain aX|aX|aX|aX:=aX
      ·linarith only[bad,t0,aW,t11,aY,aT,t2,aX,aV,aU,t4,t7,t8]
      ·linarith only[bad,hh4,t0,aW,t2,aX,aV,aZ,t4,t7,t8,t9]
      ·linarith only[bad,t0,aW,t11,t13,t2,aX,aV,aU,t4,t7,t8,t9]
      ·obtain t27|t27:=t27
       ·obtain t15|t15:=t15
        ·linarith only[bad,t0,aW,t11,t15,aY,aT,aV,t27,aU,t4,t7,t8]
        ·linarith only[bad,hh4,t0,aW,t11,t15,aY,aX,t27,aU,t4,t7]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 12
        ·linarith only[bad,hh7,t0,aW,t11,t12,t13,aT,aV,t27,aU,t4,t7,t9]
        ·linarith only[bad,hh7,t0,aW,t11,t12,t14,aY,aT,t2,aV,t27,aU,t7]
    ·linarith only[bad,hh2,hh3,aW,t11,t12,t13,aT,t2,aV,aU,t7,t8,t9]
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t4,t8,t9]
theorem K0P (height:h=8):uyD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aC base cur height
 ·exact aD base cur height
 ·exact aF base cur height
 ·exact aG base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxp:EdgeRate70:=⟨8,51,-54,-36,75,-71,24,70,18,4⟩
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aV,aU,aW,aZ⟩:=cur
 have aY:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aW|aW|aW:=aW
  ·obtain t15|t15:=t15
   ·linarith only[bad,aX,t11,t13,t15,t2,aW,aY,t4,t6,t7,t9]
   ·linarith only[bad,t0,aX,t11,t13,t15,t2,aW,aY,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain aU|aU|aU|aU:=aU
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,aX,t12,t13,t14,aT,aU,aW,aY,t4,t9]
     ·linarith only[bad,t0,aX,t13,aT,t2,aU,aW,aY,t4,t9]
    ·linarith only[aU,aW,aY]
    ·linarith only[bad,hh0,hh2,aX,t11,t12,t13,t14,t2,aU,aY,t4,t9]
    ·obtain aT|aT:=aT
     ·obtain aV|aV|aV|aV:=aV
      ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,aW,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,t9]
      ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,aW,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,t9]
     ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh7,t12,aT,t4]
      ·linarith only[bad,hh7,t0,t11,t12,t13,aT,t2,aU,aW,t9]
   ·obtain aU|aU|aU|aU:=aU
    ·linarith only[bad,hh0,hh2,t0,aX,t12,t13,t2,aU,t4,t9]
    ·linarith only[aU,aW,aY]
    ·obtain aV|aV|aV|aV:=aV
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aV,t4]
      ·linarith only[bad,hh5,t0,aX,t11,t12,t13,t14,t2,aU,t4,t9]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,t14,aT,aV,aU,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,t0,aX,t11,t13,t14,aT,aV,aU,t4,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,t0,aX,t11,t12,t13,t14,aT,aV,aU,t9]
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·linarith only[hh6,t12,aT,t4]
       ·linarith only[bad,hh6,t0,aX,t11,t12,t13,aT,aV,t2,aU,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,aU,aY,t4,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aX,t12,t13,aT,aW,aZ,t4,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aT,t4]
     ·linarith only[bad,hh4,t0,aX,t12,t13,t2,aW,aZ,t4,t7,t9]
   ·linarith only[aW,aZ,aY]
   ·linarith only[aW,aZ,aY]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t14,t2,aT,aV,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,a_,aU,t18,t19,t20,t21,t22,t23,aV,aZ,aY,t27,t28,t29,aT⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 15
 ·obtain hh1|hh1:=lt_or_ge w 9
  ·obtain aY|aY:=aY
   ·obtain aT|aT|aT|aT:=aT
    ·obtain aU|aU|aU:=aU
     ·obtain t27|t27:=t27
      ·linarith only[bad,t0,aW,t14,a_,aU,aV,aZ,t27,t5,t7]
      ·linarith only[bad,t0,aW,t14,a_,aU,t2,aV,aY,t27,t7]
     ·linarith only[aU,aT,aX]
     ·linarith only[bad,t0,aW,t14,aU,t2,aV,aZ,aT,aX,t5,t7]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 0
     ·linarith only[hh4,t12,t4,t5]
     ·obtain aU|aU|aU:=aU
      ·linarith only[bad,hh4,t0,aW,t12,t14,a_,aU,aV,aZ,aY,t7]
      ·linarith only[bad,hh4,t0,aW,t12,t14,a_,aU,aV,aT,t5,t7]
      ·linarith only[bad,hh4,t0,aW,t12,t14,aU,t2,aV,aZ,aT,aX,t7]
    ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t8,t9]
    ·linarith only[bad,t0,aW,t13,t14,t2,aV,aY,aT,aX,t7,t9]
   ·obtain aT|aT|aT|aT:=aT
    ·linarith only[bad,t0,aW,t14,a_,t2,aV,aZ,aY,aT,aX,t7]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aW,t14,t15,a_,t2,aV,aZ,aY,aX,t7]
     ·linarith only[bad,t0,aW,t14,t15,a_,t2,aV,aY,aT,aX,t7]
    ·linarith only[hh0,hh1,t13,aT,aX,t8]
    ·linarith only[bad,hh0,aW,t13,t14,t2,aV,aZ,aT,aX,t7,t9]
  ·linarith only[bad,hh1,t1,aW,a_,t2,aV,aZ,t3,aX,t7,t9]
 ·linarith only[bad,hh0,t0,aW,t14,a_,t2,aV,aZ,aX,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aX,t17,aT,t19,t20,t21,t22,t23,aV,aY,aZ,t27⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aX,aT,aV,aY,aZ,aU,t3,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aY,aZ,aU,t3,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·obtain hh3|hh3:=lt_or_ge r 23
    ·linarith only[hh2,hh3,t1,t13,aT,aV,aU,t7,t8]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 12
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh3,hh5,t0,aW,t11,t12,aX,aT,aV,t27,aU,t7,t8]
      ·linarith only[bad,hh5,t0,aW,t11,t12,t13,aT,aV,t27,aU,t4,t7,t9]
     ·linarith only[bad,hh5,t0,aW,t11,t12,t14,aX,aT,aV,aU,t3,t7,t8]
   ·linarith only[bad,hh1,hh2,aW,t11,t14,aX,aT,t2,aV,aU,t7,t8]
 ·linarith only[bad,t0,aW,t11,aX,aT,aV,aY,aZ,aU,t3,t8,t9]
theorem K0Q (height:h=8):uxp.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost1x70
section ProofsTEdgeCost2x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aL (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aZ,aU,aV,aY⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aV|aV|aV:=aV
  ·obtain t15|t15:=t15
   ·linarith only[bad,aW,t11,t13,t15,t2,aV,aX,t4,t6,t7,t9]
   ·linarith only[bad,t0,aW,t11,t13,t15,t2,aV,aX,t4,t7,t9]
  ·obtain aU|aU|aU|aU:=aU
   ·obtain aT|aT:=aT
    ·linarith only[bad,hh0,t0,aW,t12,t13,t14,aT,aU,aV,aX,t4,t9]
    ·linarith only[bad,t0,aW,t13,aT,t2,aU,aV,aX,t4,t9]
   ·linarith only[aU,aV,aX]
   ·obtain hh3|hh3:=lt_or_ge k 25
    ·obtain aT|aT:=aT
     ·obtain aZ|aZ|aZ|aZ:=aZ
      ·linarith only[bad,t0,aW,t11,t13,t14,aT,aZ,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aW,t11,t12,t13,t14,aT,aZ,aU,t9]
      ·linarith only[bad,t0,aW,t11,t13,t14,aT,aZ,aU,t4,t9]
      ·linarith only[bad,hh0,t0,aW,t11,t12,t13,aT,aZ,aU,t9]
     ·linarith only[hh3,aT,aU,aX]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aW,t11,t12,t13,aT,aX,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aW,t11,t12,t13,aT,t2,aU,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,aU,aV,aX,t4,t9]
  ·obtain aY|aY|aY:=aY
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aW,t12,t13,aV,aY,t5,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aW,t12,t13,aT,aY,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aT,t4]
      ·linarith only[bad,hh5,t0,aW,t12,t13,aT,t2,aV,aY,t9]
   ·linarith only[aV,aY,aX]
   ·linarith only[aV,aY,aX]
private theorem aM (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aN (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aV,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aX,aT,t18,t19,t20,t21,t22,t23,aW,a_,aU,t27,t28,t29,aZ⟩:=cur
 have aY:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 16
  ·obtain aZ|aZ|aZ|aZ:=aZ
   ·obtain aT|aT|aT:=aT
    ·obtain aU|aU:=aU
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·linarith only[bad,hh0,hh5,aV,t12,aX,aT,aW,a_,aU,t7]
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh5,t0,aV,t12,aX,aT,aU,t27,t4]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh7,t0,aV,t12,aX,aT,t2,aW,aU,t4,t7]
     ·linarith only[bad,t0,aV,aX,aT,t2,aW,a_,aU,aY,t4,t7]
    ·linarith only[aT,aZ,aY]
    ·linarith only[bad,hh0,t0,aV,t12,t14,aT,aW,a_,aZ,aY,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain aU|aU:=aU
      ·obtain aT|aT|aT:=aT
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh0,hh7,t0,aV,t12,aX,aT,aW,aU,t27]
        ·linarith only[bad,hh0,hh7,t1,aV,t12,aX,aT,aW,aU,t4,t7]
       ·linarith only[t15,aT,aY]
       ·linarith only[bad,t0,aV,t15,aT,aW,a_,t27,aY,t4,t5,t7]
      ·linarith only[bad,t0,aV,t15,aX,aW,a_,aU,t27,aY,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·linarith only[bad,hh0,hh5,t0,aV,t12,t15,aX,aW,aZ,t5,t7]
      ·linarith only[bad,hh0,hh5,t0,aV,t12,t15,aX,t27,aZ,t4]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain aT|aT|aT:=aT
       ·obtain aU|aU:=aU
        ·linarith only[bad,hh4,t0,aV,t12,aX,aT,t2,aW,aU,t4,t7]
        ·linarith only[bad,t0,aV,aX,aT,t2,aW,a_,aU,aY,t4,t7]
       ·linarith only[t15,aT,aY]
       ·linarith only[bad,hh4,t0,aV,t12,t15,aT,t2,aW,a_,aY,t4,t7]
      ·linarith only[bad,hh4,t0,aV,t12,t15,aX,t2,aW,aZ,t4,t7]
   ·linarith only[bad,hh1,aV,t13,t2,aW,a_,aZ,aY,t4,t7,t8,t9]
   ·linarith only[bad,hh1,aV,t13,t2,aW,a_,aZ,aY,t4,t7,t9]
  ·linarith only[bad,hh1,t0,aV,t14,aX,aW,a_,aY,t4,t7,t9]
private theorem aO (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aV,aZ,a_,t27⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t4,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aZ,a_,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain aX|aX|aX|aX:=aX
    ·linarith only[bad,t0,aW,t11,aY,aT,t2,aX,aV,aU,t4,t7,t8]
    ·linarith only[bad,hh2,t0,aW,t12,t14,aX,aV,aZ,t4,t7,t8,t9]
    ·linarith only[bad,t0,aW,t11,t13,t2,aX,aV,aU,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,aW,t11,t15,aY,aT,aV,t27,aU,t4,t7,t8]
      ·linarith only[bad,hh2,t0,aW,t11,t12,t15,aY,aX,t27,aU,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 12
      ·linarith only[bad,hh6,t0,aW,t11,t12,t13,aT,aV,t27,aU,t4,t7,t9]
      ·linarith only[bad,hh6,t0,aW,t11,t12,aY,aT,t2,aV,t27,aU,t4,t7]
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t4,t8,t9]
theorem K0R (height:h=8):uyK.Good h:=by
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
def uvF:EdgeRate70:=⟨518,3482,-4000,-2329,4000,-4000,1553,0,1165,259⟩
private theorem aP (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aY,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aT,t17,t18,aV,aU,aW,aZ⟩:=cur
 have aX:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aW|aW|aW:=aW
  ·obtain t15|t15:=t15
   ·linarith only[bad,aY,t11,t13,t15,t2,aW,aX,t4,t6,t7,t9]
   ·linarith only[bad,t0,aY,t11,t13,t15,t2,aW,aX,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge k 24
   ·obtain aU|aU|aU|aU:=aU
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,t0,aY,t12,t13,t14,aT,aU,aW,aX,t4,t9]
     ·linarith only[bad,t0,aY,t13,aT,t2,aU,aW,aX,t4,t9]
    ·linarith only[aU,aW,aX]
    ·linarith only[bad,hh0,hh2,aY,t11,t12,t13,t14,t2,aU,aX,t4,t9]
    ·obtain aT|aT:=aT
     ·obtain aV|aV|aV|aV:=aV
      ·linarith only[bad,t0,t11,t13,t14,aT,aV,aU,aW,aX,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aT,aV,aU,aW,aX,t9]
      ·linarith only[bad,t11,t13,t14,aT,aV,aU,aW,aX,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,aT,aV,aU,aW,aX,t9]
     ·linarith only[bad,t0,t11,t13,aT,t2,aU,aW,aX,t4,t9]
   ·obtain aU|aU|aU|aU:=aU
    ·linarith only[bad,hh0,hh2,t0,aY,t12,t13,t2,aU,t4,t9]
    ·linarith only[aU,aW,aX]
    ·obtain aV|aV|aV|aV:=aV
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh2,t0,aY,t11,t13,t14,aT,aV,aU,t4,t9]
      ·linarith only[bad,t0,aY,t11,t13,aT,aV,t2,aU,aX,t4,t9]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,hh2,t0,aY,t11,t12,t13,t14,aT,aV,aU,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh2,t0,aY,t11,t13,t14,aT,aV,aU,t4,t9]
      ·linarith only[aT,aV]
     ·obtain aT|aT:=aT
      ·linarith only[bad,hh0,t0,aY,t11,t12,t13,aT,aV,aU,aX,t9]
      ·linarith only[bad,t0,aY,t11,t13,aT,aV,t2,aU,aX,t4,t9]
    ·linarith only[bad,hh0,hh2,t0,t11,t12,t13,t2,aU,aX,t4,t9]
  ·obtain aZ|aZ|aZ:=aZ
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aW,aZ,t5,t7,t9]
    ·obtain aT|aT:=aT
     ·linarith only[bad,hh0,hh3,t0,aY,t12,t13,aT,aZ,t4,t9]
     ·linarith only[bad,t0,aY,t13,aT,t2,aW,aZ,t4,t7,t9]
   ·linarith only[aW,aZ,aX]
   ·linarith only[aW,aZ,aX]
private theorem aQ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aU,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aT,t25,t26,t27,t28⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 linarith only[bad,t0,aU,t11,t13,t2,aT,aV,t4,t6,t9]
private theorem aR (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aX,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aZ,aT,t18,t19,t20,t21,t22,t23,aW,a_,aU,t27,t28,t29,aY⟩:=cur
 have aV:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aY|aY|aY|aY:=aY
  ·obtain aT|aT|aT:=aT
   ·obtain aU|aU:=aU
    ·obtain hh5|hh5:=lt_or_ge w 1
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh5,t0,aX,t12,aZ,aT,aW,aU,t27,aV]
      ·linarith only[bad,t0,aX,aZ,aT,t2,aW,aU,t27,aV,t4,t7]
     ·linarith only[bad,hh0,hh5,t1,aX,t12,aZ,aT,aW,aU,aV,t4,t7]
    ·linarith only[bad,t0,aX,aZ,aT,t2,aW,a_,aU,aV,t4,t7]
   ·linarith only[aT,aY,aV]
   ·linarith only[bad,hh0,t0,aX,t12,aT,t2,aW,a_,aY,aV,t4,t7]
  ·obtain hh3|hh3:=lt_or_ge w 1
   ·obtain t27|t27:=t27
    ·obtain aU|aU:=aU
     ·obtain aT|aT|aT:=aT
      ·linarith only[bad,hh0,hh3,t0,aX,t12,aZ,aT,aW,aU,t27,aV]
      ·linarith only[bad,hh0,hh3,t0,aX,t12,aZ,aT,aW,t27,aY,aV]
      ·linarith only[bad,hh0,t0,aX,t12,aT,aW,a_,t27,aY,aV,t4,t7]
     ·linarith only[bad,hh3,aX,aZ,aW,a_,aU,t27,aY,aV,t4]
    ·obtain t15|t15:=t15
     ·obtain aT|aT|aT:=aT
      ·obtain aU|aU:=aU
       ·linarith only[bad,t0,aX,aZ,aT,t2,aW,aU,t27,aV,t4,t7]
       ·linarith only[bad,hh3,t0,aX,aZ,aT,t2,aW,a_,aU,aV,t4]
      ·linarith only[t15,aT,aV]
      ·linarith only[bad,t0,aX,t15,aT,t2,aW,a_,t27,aV,t4,t7]
     ·linarith only[bad,t0,aX,t15,aZ,t2,aW,t27,aY,aV,t4,t7]
   ·obtain t15|t15:=t15
    ·obtain aT|aT|aT:=aT
     ·obtain aU|aU:=aU
      ·linarith only[bad,hh0,hh3,t1,aX,t12,aZ,aT,aW,aU,aV,t4,t7]
      ·linarith only[bad,t0,aX,aZ,aT,t2,aW,a_,aU,aV,t4,t7]
     ·linarith only[t15,aT,aV]
     ·linarith only[bad,hh3,aX,t15,aT,t2,aW,a_,aV,t4,t5,t7]
    ·linarith only[bad,hh0,hh3,t1,aX,t12,t15,aZ,aW,aY,aV,t4,t7]
  ·linarith only[bad,t0,aX,t13,t2,aW,a_,aY,aV,t4,t7,t8,t9]
  ·linarith only[bad,t0,aX,t13,t2,aW,a_,aY,aV,t4,t7,t9]
private theorem aS (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aW,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aY,t17,aT,t19,t20,t21,t22,aX,aV,aZ,a_,t27⟩:=cur
 have aU:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear * - hn;omega
 obtain aT|aT|aT|aT:=aT
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t4,t7,t8]
 ·linarith only[bad,t0,aW,t13,aT,aV,aZ,a_,aU,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 22
  ·linarith only[hh1,t1,t13,aT,t2,aV,aU,t7,t8]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 11
   ·linarith only[hh1,hh2,t12,t4]
   ·obtain aX|aX|aX|aX:=aX
    ·linarith only[bad,t0,aW,t11,aY,aT,t2,aX,aV,aU,t4,t7,t8]
    ·linarith only[bad,hh2,t0,aW,t12,t13,aT,aX,aV,aZ,t4,t7,t8,t9]
    ·linarith only[bad,t0,aW,t11,t13,t2,aX,aV,aU,t4,t7,t8,t9]
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·linarith only[bad,t0,aW,t11,t15,aY,aT,aV,t27,aU,t4,t7,t8]
      ·linarith only[bad,hh2,t0,aW,t11,t12,t15,aY,aX,t27,aU,t4,t7]
     ·obtain hh6|hh6:=lt_or_ge r 24
      ·linarith only[bad,hh6,t0,aW,t11,t13,aT,aV,t27,aU,t4,t7,t9]
      ·linarith only[bad,hh6,t0,aW,t11,aY,aT,t2,aV,t27,aU,t4,t7]
 ·linarith only[bad,t0,aW,t11,aY,aT,aV,aZ,a_,aU,t4,t8,t9]
theorem K0L (height:h=8):uvF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aP base cur height
 ·exact aQ base cur height
 ·exact aR base cur height
 ·exact aS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost2x70
