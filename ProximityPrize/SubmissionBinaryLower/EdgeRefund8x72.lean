import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aM,aL,aO,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aM,aL,aO,t4,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,aM,t11,t13,t2,aL,aN,t4,t7,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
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
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aM,aP,aQ,t27⟩:=cur
 have aO:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,aM,aP,aQ,aO,t4,t7,t8]
 ·linarith only[bad,floor,pos,aN,t13,aL,aM,aP,aQ,aO,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge r 90
  ·linarith only[bad,hh2,pos,t1,aN,t11,t13,aL,aM,aO,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh2,pos,t0,aN,t11,aR,aL,aM,t27,aO,t4,t7,t8]
   ·linarith only[bad,pos,t0,aN,t11,t13,aL,t2,aM,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,t2,aM,aP,aQ,aO,t3,t8]
theorem K3b (height:h=32):uyY.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height pos floor
 ·exact a8 base cur height pos floor
 ·exact a9 base cur height pos floor
 ·exact ab base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72
section ProofsEdgeRefund10x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyR:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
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
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,aM,t11,t13,t2,aL,aN,t4,t7,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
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
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aM,aP,aQ,t27⟩:=cur
 have aN:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aO,t11,aR,aL,aM,aP,aQ,aN,t4,t7,t8]
 ·linarith only[bad,floor,pos,aO,t13,aL,aM,aP,aQ,aN,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 90
  ·obtain hh3|hh3:=lt_or_ge i 1
   ·linarith only[hh2,hh3,t1,t12,t13,aL,aM,aN,t4,t7,t8]
   ·linarith only[bad,hh3,pos,aO,t11,t13,aL,t2,aM,t4,t7,t8,t9]
  ·linarith only[bad,hh2,pos,t0,aO,t11,t12,t14,aR,aL,t2,aM,aN,t7,t8]
 ·linarith only[bad,floor,pos,aO,t11,aR,aL,t2,aM,aP,aQ,aN,t3,t8]
theorem K3c (height:h=64):uyR.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72
section ProofsEdgeRefund9x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyZ:EdgeRate70:=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aQ,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aN,t17,t18,t19,aM,aL,aP⟩:=cur
 have aO:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aQ,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,hh0,t0,aQ,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aQ,t11,t12,t13,t14,t2,aM,aO,t4,t9]
    ·obtain aN|aN:=aN
     ·linarith only[bad,floor,hh0,t11,t12,t13,t14,aN,t2,aM,aL,aO,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,aN,t2,aM,aL,aO,t4,t9]
   ·obtain aP|aP|aP:=aP
    ·obtain aN|aN:=aN
     ·linarith only[bad,hh0,pos,t0,aQ,t12,t13,aN,aP,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aN,t4]
      ·linarith only[bad,hh5,pos,t0,aQ,t12,t13,t2,aP,t9]
    ·linarith only[aL,aP,aO]
    ·linarith only[aL,aP,aO]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,t0,aQ,t11,t13,t15,t2,aL,aO,t4,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,hh0,t0,aQ,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aQ,t11,t12,t13,t14,t2,aM,aO,t4,t9]
    ·obtain aN|aN:=aN
     ·linarith only[bad,floor,hh0,t11,t12,t13,t14,aN,t2,aM,aL,aO,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,aN,t2,aM,aL,aO,t4,t9]
   ·obtain aP|aP|aP:=aP
    ·obtain aN|aN:=aN
     ·linarith only[bad,hh0,pos,t0,aQ,t12,t13,aN,aP,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aN,t4]
      ·linarith only[bad,hh5,pos,t0,aQ,t12,t13,t2,aP,t9]
    ·linarith only[aL,aP,aO]
    ·linarith only[aL,aP,aO]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,aM,t11,t13,t14,t2,aL,aN,t4,t7,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,hh0,pos,t0,aO,t12,t14,aQ,aL,aP,aN,t4]
   ·linarith only[aL,aM,aN]
   ·linarith only[bad,floor,aO,t14,aL,t2,aP,aM,aN,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain aL|aL|aL:=aL
    ·linarith only[bad,hh0,pos,t0,aO,t12,aQ,aL,aP,t27,aN,t4]
    ·linarith only[bad,hh0,pos,t0,aO,t12,aQ,aL,t27,aM,aN]
    ·linarith only[bad,floor,pos,aO,aL,aP,t27,aM,aN,t4,t5,t7]
   ·obtain aL|aL|aL:=aL
    ·linarith only[bad,pos,t0,aO,t14,aQ,aL,aP,t27,aN,t4]
    ·linarith only[bad,pos,t0,aO,t14,aQ,aL,t27,aM,aN,t4]
    ·linarith only[bad,floor,aO,t14,aL,t2,aP,t27,aM,aN,t4,t7]
  ·linarith only[bad,floor,pos,aO,t13,t2,aR,aP,aM,aN,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aO,t13,t2,aP,aM,aN,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aN,aP,aQ,t27⟩:=cur
 have aM:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,floor,pos,aO,t13,aL,aN,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,aO,t11,t13,aL,aN,t27,aM,t4,t7,t8,t9]
  ·linarith only[bad,pos,t0,aO,t11,t13,t14,aL,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,floor,aO,t11,aR,aL,t2,aN,aP,aQ,aM,t4,t8,t9]
theorem K3d (height:h=32):uyZ.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height pos floor
 ·exact ao base cur height pos floor
 ·exact ap base cur height pos floor
 ·exact aq base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72
section ProofsMoreEdge72row9_72316
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvJ:EdgeRate70:=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aO,aM,aN,aR⟩:=cur
 have aQ:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aN|aN|aN:=aN
  ·obtain t15|t15:=t15
   ·linarith only[bad,aP,t11,t13,t15,t2,aN,aQ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aP,t11,t13,t15,t2,aN,aQ,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,hh0,t0,aP,t12,t13,t14,t2,aM,aN,aQ,t4,t9]
   ·linarith only[aM,aN,aQ]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,aP,t11,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,t14,aL,aO,aM,t9]
      ·linarith only[bad,t0,aP,t11,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,t14,aL,aO,aM,t9]
     ·linarith only[hh3,aL,aM,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t11,t12,t13,aL,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aP,t11,t12,t13,aL,t2,aM,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,t11,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aO,aM,aN,t9]
      ·linarith only[bad,t0,t11,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aO,aM,aN,t9]
     ·linarith only[hh3,aL,aN,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aL,aM,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aL,t2,aM,aN,t9]
  ·obtain aR|aR|aR:=aR
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t12,t13,aL,aN,aR,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh3,hh5,t0,aP,t12,t13,t2,aN,aR,t7,t9]
    ·linarith only[bad,hh0,hh3,aP,t12,t13,t2,aN,aR,t4,t7,t9]
   ·linarith only[aN,aR,aQ]
   ·linarith only[aN,aR,aQ]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aS,aM,t18,t19,t20,t21,t22,t23,aO,aR,aQ,t27,t28,t29,aL⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aQ|aQ:=aQ
  ·obtain aL|aL|aL|aL:=aL
   ·obtain aM|aM|aM:=aM
    ·linarith only[bad,hh0,t0,aP,t12,t14,aS,aM,aO,aQ,aN,t4,t7]
    ·linarith only[aM,aL,aN]
    ·linarith only[bad,t0,aP,t14,aM,aO,aR,aL,aN,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain aM|aM|aM:=aM
     ·linarith only[bad,hh0,t0,aP,t12,aS,aM,aO,aR,t27,aN,t4,t7]
     ·linarith only[bad,hh0,t0,aP,t12,aS,aM,aO,t27,aL,aN,t4,t7]
     ·linarith only[bad,t0,aP,aM,aO,aR,t27,aL,aN,t4,t5,t7]
    ·obtain aM|aM|aM:=aM
     ·linarith only[bad,t0,aP,aS,aM,t2,aO,aQ,t27,aN,t4,t7]
     ·linarith only[bad,t0,aP,aS,aM,t2,aO,t27,aL,aN,t4,t7]
     ·linarith only[bad,t0,aP,aM,t2,aO,aR,t27,aL,aN,t4,t7]
   ·linarith only[bad,t0,aP,t13,t2,aO,aQ,aL,aN,t4,t7,t8,t9]
   ·linarith only[bad,t0,aP,t13,t2,aO,aQ,aL,aN,t4,t7,t9]
  ·obtain aL|aL|aL|aL:=aL
   ·linarith only[bad,t0,aP,t14,aS,aO,aR,aQ,aL,aN,t4,t7]
   ·linarith only[bad,t0,aP,t14,aS,aO,aR,aQ,aL,aN,t4,t7]
   ·linarith only[bad,t0,aP,t13,t2,aO,aR,aL,aN,t4,t7,t8,t9]
   ·linarith only[bad,t0,aP,t13,t2,aO,aR,aL,aN,t4,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aL,t19,t20,t21,t22,t23,aN,aP,t26,t27⟩:=cur
 have aM:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aO,t11,aQ,aL,t2,aN,aP,aM,t4,t7,t8]
 ·linarith only[bad,t0,aO,t13,t14,aL,aN,aP,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,t0,aO,t11,t13,aL,aN,t27,aM,t4,t7,t8,t9]
  ·linarith only[bad,t0,aO,t11,t13,aL,t2,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,t0,aO,t11,aQ,aL,t2,aN,aP,aM,t4,t8,t9]
theorem K39 (height:h=32):uvJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height
 ·exact aw base cur height
 ·exact aA base cur height
 ·exact aB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316
section ProofsEdgeRefund11x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyS:EdgeRate70:=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aM,aL,aO,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aM,aL,aO,t4,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,aM,t11,t13,t14,t2,aL,aN,t4,t7,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aN:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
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
   ·linarith only[bad,hh0,pos,t0,aO,t12,t14,aQ,aL,aM,aN,t4]
   ·linarith only[bad,floor,pos,aO,aL,t2,aP,aM,aN,t4,t5,t7]
  ·linarith only[bad,floor,pos,aO,t13,t2,aR,aP,aM,aN,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aO,t13,t2,aP,aM,aN,t4,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aM,t19,t20,t21,t22,aP,aN,aR,aS,t27⟩:=cur
 have aL:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain aM|aM|aM|aM:=aM
 ·linarith only[bad,floor,pos,aO,t11,aQ,aM,aN,aR,aS,aL,t4,t7,t8]
 ·linarith only[bad,floor,pos,aO,t13,aM,aN,aR,aS,aL,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge k 167
  ·obtain hh3|hh3:=lt_or_ge c 1
   ·obtain t27|t27:=t27
    ·obtain aP|aP|aP|aP:=aP
     ·linarith only[hh3,aQ,aP,aL]
     ·linarith only[bad,floor,pos,aO,t13,aM,aP,aN,aR,aL,t4,t7,t8,t9]
     ·linarith only[bad,floor,pos,aO,t11,t13,t2,aP,aN,aL,t4,t7,t8,t9]
     ·obtain hh6|hh6:=lt_or_ge i 1
      ·linarith only[hh2,hh6,t1,t13,aP,aN,aL,t7,t8]
      ·obtain hh7|hh7:=lt_or_ge w 334
       ·linarith only[bad,hh6,hh7,pos,aO,t11,t13,aN,t27,aL,t4,t8,t9]
       ·linarith only[bad,hh3,hh7,pos,t1,aO,t11,aQ,aM,t2,aL,t4,t7]
    ·linarith only[bad,hh2,pos,aO,t11,t13,aM,aN,t27,aL,t4,t7,t9]
   ·linarith only[bad,hh2,hh3,pos,aO,t11,t13,aM,aN,aL,t4,t7,t8]
  ·obtain hh4|hh4:=lt_or_ge r 180
   ·linarith only[hh2,hh4,t13,aM,aN,aL,t8]
   ·obtain t15|t15:=t15
    ·linarith only[bad,floor,pos,aO,t11,t15,aQ,aM,t2,aN,aL,t4,t7,t8]
    ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 90
     ·linarith only[hh4,hh6,t12,t4]
     ·linarith only[bad,hh6,pos,t0,aO,t11,t12,t14,t15,aQ,aL,t4]
 ·linarith only[bad,floor,aO,t11,aQ,aM,t2,aN,aR,aS,aL,t4,t8,t9]
theorem K3e (height:h=64):uyS.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aC base cur height pos floor
 ·exact aD base cur height pos floor
 ·exact aF base cur height pos floor
 ·exact aG base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72
section ProofsMoreEdge72row9_72378
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvK:EdgeRate70:=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32):0<=uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aO,aM,aN,aR⟩:=cur
 have aQ:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aN|aN|aN:=aN
  ·obtain t15|t15:=t15
   ·linarith only[bad,aP,t11,t13,t15,t2,aN,aQ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aP,t11,t13,t15,t2,aN,aQ,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,hh0,t0,aP,t12,t13,t14,t2,aM,aN,aQ,t4,t9]
   ·linarith only[aM,aN,aQ]
   ·obtain hh3|hh3:=lt_or_ge k 97
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,aP,t11,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,t14,aL,aO,aM,t9]
      ·linarith only[bad,hh0,aP,t11,t12,t13,t14,aL,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aP,t11,t12,t13,aL,aO,aM,t9]
     ·linarith only[hh3,aL,aM,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t11,t12,t13,aL,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aP,t11,t12,t13,aL,t2,aM,t9]
   ·obtain hh3|hh3:=lt_or_ge k 33
    ·obtain aL|aL:=aL
     ·obtain aO|aO|aO|aO:=aO
      ·linarith only[bad,t0,t11,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aO,aM,aN,t9]
      ·linarith only[bad,hh0,t11,t12,t13,t14,aL,aO,aM,aN,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,aL,aO,aM,aN,t9]
     ·linarith only[hh3,aL,aN,aQ]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aL,aM,aQ,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aL,t2,aM,aN,t9]
  ·obtain aR|aR|aR:=aR
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aP,t12,t13,aL,aN,aR,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh3,hh5,t0,aP,t12,t13,t2,aN,aR,t9]
    ·linarith only[bad,hh0,hh3,aP,t12,t13,t2,aN,aR,t4,t7,t9]
   ·linarith only[aN,aR,aQ]
   ·linarith only[aN,aR,aQ]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32):0<=uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32):0<=uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aP,aL,t18,t19,t20,t21,t22,t23,aO,aS,aN,t27,t28,t29,aR⟩:=cur
 have aQ:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge r 53
  ·obtain aR|aR|aR|aR:=aR
   ·obtain aL|aL|aL:=aL
    ·obtain aN|aN:=aN
     ·obtain hh5|hh5:=lt_or_ge e 1
      ·linarith only[bad,hh5,t0,aM,t14,aP,aL,aO,aS,t5,t7]
      ·obtain hh6|hh6:=lt_or_ge k 1
       ·linarith only[bad,hh0,hh5,hh6,aM,t12,aP,aL,t2,aO,aN,t7]
       ·obtain t27|t27:=t27
        ·linarith only[bad,hh0,hh6,t0,aM,t12,aP,aL,aN,t27,t4]
        ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1
         ·linarith only[hh8,t12,t27,t4]
         ·linarith only[bad,hh8,t0,aM,t12,aP,aL,t2,aO,aN,t4,t7]
     ·linarith only[bad,t0,aM,aP,aL,t2,aO,aS,aN,aQ,t4,t7]
    ·linarith only[aL,aR,aQ]
    ·linarith only[bad,t0,aM,aL,t2,aO,aS,aR,aQ,t4,t5,t7]
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·obtain aN|aN:=aN
      ·obtain aL|aL|aL:=aL
       ·obtain hh7|hh7:=lt_or_ge w 1
        ·linarith only[bad,hh0,hh7,t0,aM,t12,aP,aL,aO,aN,t27]
        ·linarith only[bad,hh0,hh7,aM,t12,aP,aL,aO,aN,t27,t4,t7]
       ·linarith only[t15,aL,aQ]
       ·linarith only[bad,t0,aM,t15,aL,aO,aS,t27,aQ,t4,t5,t7]
      ·linarith only[bad,aM,t15,aP,t2,aO,aS,aN,t27,aQ,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·linarith only[bad,hh0,hh5,aM,t12,t15,aP,aO,t27,aR,t5,t7]
      ·linarith only[bad,hh0,hh5,t0,aM,t12,t15,aP,t27,aR,t4]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·obtain t15|t15:=t15
      ·obtain aN|aN:=aN
       ·obtain aL|aL|aL:=aL
        ·linarith only[bad,hh4,t0,aM,t12,aP,aL,t2,aO,aN,t4,t7]
        ·linarith only[t15,aL,aQ]
        ·linarith only[bad,t0,aM,t15,aL,t2,aO,aS,t27,aQ,t4,t7]
       ·linarith only[bad,aM,t14,t15,aP,t2,aO,aS,aN,aQ,t4,t7]
      ·linarith only[bad,hh4,t0,aM,t12,t15,aP,t2,aO,aR,t4,t7]
   ·linarith only[bad,hh1,aM,t13,t2,aO,aS,aR,aQ,t4,t7,t8,t9]
   ·linarith only[bad,hh1,aM,t13,t2,aO,aS,aR,aQ,t4,t7,t9]
  ·linarith only[bad,hh1,t0,aM,t14,aP,aO,aS,aQ,t4,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32):0<=uvK.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aN,aP,aQ,t27⟩:=cur
 have aM:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,t0,aO,t13,aL,aN,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 90
   ·linarith only[bad,hh2,aO,t11,t13,aL,aN,t27,aM,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,aO,t11,aR,aL,aN,t27,aM,t4,t7,t8]
  ·linarith only[bad,t0,aO,t11,t13,aL,t2,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t8,t9]
theorem K3a (height:h=32):uvK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378
