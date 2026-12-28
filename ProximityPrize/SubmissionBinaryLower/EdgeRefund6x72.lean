import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdgeRefund6x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyW:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aP,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,hh0,t0,aP,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aP,t11,t12,t13,t14,t2,aM,aO,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,aP,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aP,t11,t12,t13,t14,t2,aM,aO,t4,t9]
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
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,pos,aM,t11,t13,t2,aL,aN,t4,t7,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,hh0,pos,aN,t12,t14,aQ,aL,t2,aP,aO,t7]
   ·linarith only[aL,aM,aO]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,floor,hh0,pos,aN,t12,t14,aQ,aL,t2,aP,aO,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,t27,aM,t5]
    ·linarith only[bad,pos,t0,aN,aQ,aL,t2,t27,aM,t4]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·linarith only[bad,floor,pos,aN,t13,t2,aR,aP,aM,aO,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aN,t13,t2,aP,aM,aO,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aM,aP,aQ,t27⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,aM,aP,aQ,aO,t4,t7,t8]
 ·linarith only[bad,floor,pos,aN,t13,aL,aM,aP,aQ,aO,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge e 1
  ·linarith only[bad,hh1,pos,t0,aN,t11,t13,t14,aL,aM,t7,t8,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 22
   ·linarith only[hh2,t1,t12,t13,aL,t2,aM,aO,t4,t7,t8]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh1,hh2,pos,t0,aN,t11,t12,aR,aL,aM,t27,aO,t7,t8]
    ·linarith only[bad,pos,t0,aN,t11,t13,aL,t2,aM,t27,t4,t7,t9]
 ·linarith only[bad,floor,pos,aN,t11,aR,aL,t2,aM,aP,aQ,aO,t3,t8]
theorem K29 (height:h=16):uyW.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height pos floor
 ·exact a8 base cur height pos floor
 ·exact a9 base cur height pos floor
 ·exact ab base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund6x72
section ProofsEdgeRefund7x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyX:EdgeRate70:=⟨0,56,-56,-33,51,-68,22,0,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,t18,t19,aM,aL,aN⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aL|aL|aL:=aL
   ·linarith only[bad,pos,aP,t11,t13,t15,t2,aL,aO,t4,t6,t7,t9]
   ·obtain aM|aM|aM|aM:=aM
    ·linarith only[bad,floor,hh0,t0,aP,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aP,t11,t12,t13,t14,t2,aM,aO,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,aP,t12,t13,t14,t2,aM,aL,aO,t4,t9]
    ·linarith only[aM,aL,aO]
    ·linarith only[bad,floor,hh0,t0,aP,t11,t12,t13,t14,t2,aM,aO,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aM,aL,aO,t4,t9]
   ·obtain aN|aN|aN:=aN
    ·obtain aQ|aQ:=aQ
     ·linarith only[bad,hh0,pos,t0,aP,t12,t13,aQ,aN,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aQ,t4]
      ·linarith only[bad,hh5,pos,t0,aP,t12,t13,t2,aN,t9]
    ·linarith only[aL,aN,aO]
    ·linarith only[aL,aN,aO]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[bad,floor,aM,t11,t13,t14,t2,aL,aN,t4,t7,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aR,aP,t26,t27,t28,t29,aM⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM|aM:=aM
  ·obtain aL|aL|aL:=aL
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,aP,t27,aO,t4]
    ·linarith only[bad,pos,t0,aN,t14,aQ,aL,aP,t27,aO,t4]
   ·linarith only[aL,aM,aO]
   ·linarith only[bad,floor,pos,aN,aL,t2,aP,aM,aO,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain aL|aL|aL:=aL
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,aP,t27,aO,t4]
    ·linarith only[bad,hh0,pos,t0,aN,t12,aQ,aL,t27,aM]
    ·linarith only[bad,floor,pos,aN,aL,aP,t27,aM,aO,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh3,t12,t27,t4]
    ·obtain aL|aL|aL:=aL
     ·linarith only[bad,hh3,pos,t0,aN,t12,t14,aQ,aL,aP,aO,t4]
     ·linarith only[bad,hh3,pos,t0,aN,t12,t14,aQ,aL,aM,t4]
     ·linarith only[bad,floor,pos,aN,aL,t2,aP,t27,aM,aO,t4,t7]
  ·linarith only[bad,floor,pos,aN,t13,t2,aR,aP,aM,aO,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aN,t13,t2,aP,aM,aO,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aP,t17,aL,t19,t20,t21,t22,t23,aN,aQ,aR,t27⟩:=cur
 have aM:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,floor,pos,aO,t11,aP,aL,aN,aQ,aR,aM,t4,t7,t8]
 ·linarith only[bad,floor,pos,aO,t13,aL,aN,aQ,aR,aM,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 22
  ·linarith only[hh1,t1,t12,t13,aL,t2,aN,aM,t4,t7,t8]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·linarith only[bad,floor,pos,aO,t11,t15,aP,aL,t2,aN,aM,t4,t7,t8]
    ·linarith only[bad,hh1,pos,t0,aO,t11,t12,t15,aP,t27,aM]
   ·linarith only[bad,pos,t0,aO,t11,t13,aL,t2,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,floor,aO,t11,aP,aL,t2,aN,aQ,aR,aM,t4,t8]
theorem K2a (height:h=16):uyX.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund7x72
section ProofsTEdgeCost7x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aQ,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,t19,aN,aM,aP⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aM|aM|aM:=aM
  ·obtain t15|t15:=t15
   ·linarith only[bad,aQ,t11,t13,t15,t2,aM,aO,t4,t6,t7,t9]
   ·linarith only[bad,t0,aQ,t11,t13,t15,t2,aM,aO,t4,t7,t9]
  ·obtain aN|aN|aN|aN:=aN
   ·linarith only[bad,hh0,t0,aQ,t12,t13,t14,t2,aN,aM,aO,t4,t9]
   ·linarith only[aN,aM,aO]
   ·obtain aL|aL:=aL
    ·linarith only[bad,hh0,t0,aQ,t11,t12,t13,t14,aL,aN,aO,t4,t9]
    ·linarith only[bad,t0,aQ,t11,t13,aL,t2,aN,aO,t4,t9]
   ·obtain aL|aL:=aL
    ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aN,aM,aO,t4,t9]
    ·linarith only[bad,t0,t11,t13,aL,t2,aN,aM,aO,t4,t9]
  ·obtain aP|aP|aP:=aP
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,aQ,t12,t13,aL,aM,aP,t5,t7,t9]
     ·linarith only[hh3,aL,aM]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aQ,t12,t13,aL,aP,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aQ,t12,t13,aL,t2,aM,aP,t9]
   ·linarith only[aM,aP,aO]
   ·linarith only[aM,aP,aO]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,aL,t18,t19,t20,t21,t22,t23,aO,aS,aQ,t27,t28,t29,aM⟩:=cur
 have aP:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aQ|aQ:=aQ
  ·obtain aM|aM|aM|aM:=aM
   ·obtain aL|aL|aL:=aL
    ·linarith only[bad,hh0,t0,aN,t12,t14,aR,aL,aO,aQ,aP,t4,t7]
    ·linarith only[aL,aM,aP]
    ·linarith only[bad,aN,t14,aL,aO,aS,aM,aP,t4,t5,t7]
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·obtain aL|aL|aL:=aL
     ·linarith only[bad,hh0,hh3,aN,t12,aR,aL,t2,aO,aQ,aP,t5,t7]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh0,hh3,aN,t12,aR,aL,aO,t27,aM,t5,t7]
      ·linarith only[bad,hh3,aN,aR,aL,t2,aO,t27,aM,t4,t7]
     ·linarith only[bad,hh3,aN,aL,t2,aO,aS,aM,aP,t4,t5,t7]
    ·obtain t27|t27:=t27
     ·obtain aL|aL|aL:=aL
      ·linarith only[bad,hh0,hh3,t0,aN,t12,aR,aL,aQ,t27,aP,t4]
      ·linarith only[bad,hh0,hh3,t0,aN,t12,aR,aL,t27,aM,t4]
      ·linarith only[bad,t0,aN,aL,aO,aS,t27,aM,aP,t4,t5,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·obtain aL|aL|aL:=aL
       ·linarith only[bad,hh5,t0,aN,t12,t14,aR,aL,aO,aQ,aP,t4,t7]
       ·linarith only[bad,hh5,t0,aN,t12,aR,aL,t2,aO,aM,t4,t7]
       ·linarith only[bad,t0,aN,aL,t2,aO,aS,t27,aM,aP,t4,t7]
   ·linarith only[bad,t0,aN,t13,t2,aO,aQ,aM,aP,t4,t7,t8,t9]
   ·linarith only[bad,t0,aN,t13,t2,aO,aQ,aM,aP,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,aN,t14,aR,t2,aO,aS,aQ,aM,aP,t4,t7]
   ·obtain t15|t15:=t15
    ·linarith only[bad,aN,t14,t15,aR,t2,aO,aS,aQ,aP,t4,t7]
    ·linarith only[bad,aN,t14,t15,aR,t2,aO,aQ,aM,aP,t4,t7]
   ·linarith only[bad,t0,aN,t13,t2,aO,aS,aM,aP,t4,t7,t8,t9]
   ·linarith only[bad,t0,aN,t13,t2,aO,aS,aM,aP,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=ur7.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aL,t19,t20,t21,t22,aM,aO,aR,aS,t27⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aP,t11,aQ,aL,t2,aO,aR,aN,t4,t7,t8]
 ·linarith only[bad,t0,aP,t13,t14,aL,aO,aR,aN,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[hh1,t1,t13,aL,t2,aO,aN,t7,t8]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,t0,aP,t11,aQ,aL,t2,aM,aO,aN,t4,t7,t8]
   ·linarith only[bad,hh1,t0,aP,t2,aM,aO,aR,t4,t7,t8,t9]
   ·linarith only[bad,t0,aP,t11,t13,t2,aM,aO,aN,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aP,t11,t15,aQ,aL,t2,aO,aN,t4,t7,t8]
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh1,t0,aP,t11,t15,aQ,aM,t27,aN,t4,t7]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh5,aP,t11,t12,t13,aL,t2,aO,t27,aN,t4,t7,t9]
      ·linarith only[bad,hh5,t0,aP,t11,t12,t14,t15,aQ,t2,aM,aO,t27,aN]
 ·linarith only[bad,t0,aP,t11,aQ,aL,aO,aR,aS,aN,t4,t8,t9]
theorem K27 (height:h=16):ur7.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height
 ·exact ao base cur height
 ·exact ap base cur height
 ·exact aq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost7x70
section ProofsTEdgeCost5x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aO,aM,aN,aR⟩:=cur
 have aQ:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aN|aN|aN:=aN
  ·obtain t15|t15:=t15
   ·linarith only[bad,aP,t11,t13,t15,t2,aN,aQ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aP,t11,t13,t15,t2,aN,aQ,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,hh0,t0,aP,t12,t13,t14,t2,aM,aN,aQ,t4,t9]
   ·linarith only[aM,aN,aQ]
   ·obtain hh3|hh3:=lt_or_ge k 49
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
   ·obtain hh3|hh3:=lt_or_ge k 17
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
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t14,t2,aL,aN,t6,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aS,aM,t18,t19,t20,t21,t22,t23,aN,aQ,aR,t27,t28,t29,aL⟩:=cur
 have aP:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain aR|aR:=aR
 ·obtain aL|aL|aL|aL:=aL
  ·obtain aM|aM|aM:=aM
   ·linarith only[bad,t0,aO,t14,aS,aM,t2,aN,aQ,aP,t5,t7]
   ·linarith only[aM,aL,aP]
   ·linarith only[bad,t0,aO,t14,aM,t2,aN,aQ,aL,aP,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain aM|aM|aM:=aM
    ·linarith only[bad,hh3,t0,aO,t12,t14,aS,aM,t2,aN,aQ,aP,t7]
    ·linarith only[bad,hh3,t0,aO,t12,t14,aS,aM,aN,aL,t5,t7]
    ·linarith only[bad,t0,aO,t14,aM,t2,aN,aQ,aL,aP,t5,t7]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aR,aL,aP,t7,t8,t9]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aR,aL,aP,t7,t9]
 ·obtain aL|aL|aL|aL:=aL
  ·linarith only[bad,t0,aO,t14,aS,t2,aN,aQ,aR,aL,aP,t7]
  ·linarith only[bad,t0,aO,t14,aS,t2,aN,aQ,aR,aL,aP,t7]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aQ,aL,aP,t7,t8,t9]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aQ,aL,aP,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=uyN.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aN,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aL,t19,t20,t21,t22,aO,aP,aR,aS,t27⟩:=cur
 have aM:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aN,t11,aQ,aL,aP,aR,aS,aM,t3,t7,t8]
 ·linarith only[bad,t0,aN,t13,aL,aP,aR,aS,aM,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge k 43
   ·obtain aO|aO|aO|aO:=aO
    ·linarith only[bad,hh2,t0,aN,t11,t14,aQ,aL,aO,aP,aM,t7,t8]
    ·linarith only[bad,t0,aN,t13,t14,aL,aO,aP,aR,aM,t7,t8,t9]
    ·linarith only[bad,t0,aN,t11,t13,t14,aO,aP,t27,aM,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge r 45
     ·linarith only[bad,hh4,t1,aN,t11,t13,aL,aP,aM,t3,t7,t8,t9]
     ·obtain hh5|hh5:=lt_or_ge c 1
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
       ·linarith only[bad,hh4,hh5,hh6,t0,aN,t11,t12,aQ,aO,t27,aM,t7]
       ·linarith only[bad,hh5,hh6,t0,aN,t11,t12,t14,aQ,aO,aM,t3,t7]
      ·linarith only[bad,hh4,hh5,t0,aN,t11,t14,aL,aP,t27,aM,t7,t8]
   ·linarith only[bad,hh2,t0,aN,t11,t13,t14,aL,aP,t27,aM,t8,t9]
  ·linarith only[bad,t0,aN,t11,t13,t14,aL,t2,aP,t27,aM,t7,t9]
 ·linarith only[bad,t0,aN,t11,aQ,aL,aP,aR,aS,aM,t3,t8,t9]
theorem K2d (height:h=16):uyN.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height
 ·exact aw base cur height
 ·exact aA base cur height
 ·exact aB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost5x70
section ProofsTEdgeCost6x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem aC (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aP,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aO,aM,aN,aR⟩:=cur
 have aQ:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aN|aN|aN:=aN
  ·obtain t15|t15:=t15
   ·linarith only[bad,aP,t11,t13,t15,t2,aN,aQ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aP,t11,t13,t15,t2,aN,aQ,t4,t7,t9]
  ·obtain aM|aM|aM|aM:=aM
   ·linarith only[bad,hh0,t0,aP,t12,t13,t14,t2,aM,aN,aQ,t4,t9]
   ·linarith only[aM,aN,aQ]
   ·obtain hh3|hh3:=lt_or_ge k 49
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
   ·obtain hh3|hh3:=lt_or_ge k 17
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
private theorem aD (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t14,t2,aL,aN,t6,t9]
private theorem aF (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aS,aM,t18,t19,t20,t21,t22,t23,aN,aQ,aR,t27,t28,t29,aL⟩:=cur
 have aP:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain aR|aR:=aR
 ·obtain aL|aL|aL|aL:=aL
  ·obtain aM|aM|aM:=aM
   ·linarith only[bad,t0,aO,t14,aS,aM,t2,aN,aQ,aP,t5,t7]
   ·linarith only[aM,aL,aP]
   ·linarith only[bad,t0,aO,t14,aM,t2,aN,aQ,aL,aP,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain aM|aM|aM:=aM
    ·linarith only[bad,hh3,t0,aO,t12,t14,aS,aM,t2,aN,aQ,aP,t7]
    ·linarith only[bad,hh3,t0,aO,t12,t14,aS,aM,aN,aL,t5,t7]
    ·linarith only[bad,t0,aO,t14,aM,t2,aN,aQ,aL,aP,t5,t7]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aR,aL,aP,t7,t8,t9]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aR,aL,aP,t7,t9]
 ·obtain aL|aL|aL|aL:=aL
  ·linarith only[bad,t0,aO,t14,aS,t2,aN,aQ,aR,aL,aP,t7]
  ·linarith only[bad,t0,aO,t14,aS,t2,aN,aQ,aR,aL,aP,t7]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aQ,aL,aP,t7,t8,t9]
  ·linarith only[bad,t0,aO,t13,t14,t2,aN,aQ,aL,aP,t7,t9]
private theorem aG (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=uyO.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,t17,aL,t19,t20,t21,t22,aN,aP,aR,aS,t27⟩:=cur
 have aO:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aM,t11,aQ,aL,aP,aR,aS,aO,t3,t7,t8]
 ·linarith only[bad,t0,aM,t13,aL,aP,aR,aS,aO,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge r 45
   ·linarith only[bad,hh2,t1,aM,t11,t13,aL,aP,aO,t3,t7,t8,t9]
   ·obtain aN|aN|aN|aN:=aN
    ·linarith only[bad,t0,aM,t11,t14,aQ,aL,aN,aP,t27,aO,t7,t8]
    ·linarith only[bad,hh2,t0,aM,t13,t14,aL,aN,aP,aR,t7,t8,t9]
    ·linarith only[bad,t0,aM,t11,t13,t14,aN,aP,t27,aO,t7,t8,t9]
    ·obtain t15|t15:=t15
     ·linarith only[bad,t0,aM,t11,t14,t15,aQ,aL,aP,t27,aO,t7,t8]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 23
      ·linarith only[bad,hh2,hh6,t0,aM,t11,t12,t15,aQ,aN,t27,aO,t7]
      ·linarith only[bad,hh6,t0,aM,t11,t12,t14,t15,aQ,aN,aO,t3,t7]
  ·linarith only[bad,t0,aM,t11,t13,t14,aL,t2,aP,t27,aO,t7,t9]
 ·linarith only[bad,t0,aM,t11,aQ,aL,aP,aR,aS,aO,t3,t8,t9]
theorem K2f (height:h=16):uyO.Good h:=by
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
def uvH:EdgeRate70:=⟨2022,13554,-15576,-9097,20000,-18899,6065,0,4549,1011⟩
private theorem aH (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aQ,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aL,t17,t18,aP,aN,aO,aR⟩:=cur
 have aM:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aO|aO|aO:=aO
  ·obtain t15|t15:=t15
   ·linarith only[bad,aQ,t11,t13,t15,t2,aO,aM,t4,t6,t7,t9]
   ·linarith only[bad,t0,aQ,t11,t13,t15,t2,aO,aM,t4,t7,t9]
  ·obtain aN|aN|aN|aN:=aN
   ·linarith only[bad,hh0,t0,aQ,t12,t13,t14,t2,aN,aO,aM,t4,t9]
   ·linarith only[aN,aO,aM]
   ·obtain hh3|hh3:=lt_or_ge k 49
    ·obtain aL|aL:=aL
     ·obtain aP|aP|aP|aP:=aP
      ·linarith only[bad,t0,aQ,t11,t13,t14,aL,aP,aN,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aQ,t11,t12,t13,t14,aL,aP,aN,aM,t9]
      ·linarith only[bad,t0,aQ,t11,t13,t14,aL,aP,aN,aM,t4,t9]
      ·linarith only[bad,hh0,t0,aQ,t11,t12,t13,aL,aP,aN,aM,t9]
     ·linarith only[hh3,aL,aN,aM]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aQ,t11,t12,t13,aL,aM,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aQ,t11,t12,t13,aL,t2,aN,aM,t9]
   ·obtain hh3|hh3:=lt_or_ge k 17
    ·obtain aL|aL:=aL
     ·obtain aP|aP|aP|aP:=aP
      ·linarith only[bad,t0,t11,t13,t14,aL,aP,aN,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,aL,aP,aN,aO,aM,t9]
      ·linarith only[bad,t0,t11,t13,t14,aL,aP,aN,aO,aM,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,aL,aP,aN,aO,aM,t9]
     ·linarith only[hh3,aL,aO,aM]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,t11,t12,t13,aL,aN,aM,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,t11,t12,t13,aL,t2,aN,aO,aM,t9]
  ·obtain aR|aR|aR:=aR
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aQ,t12,t13,aO,aR,t5,t7,t9]
    ·obtain aL|aL:=aL
     ·linarith only[bad,hh0,hh3,t0,aQ,t12,t13,aL,aR,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aL,t4]
      ·linarith only[bad,hh5,t0,aQ,t12,t13,aL,t2,aO,aR,t9]
   ·linarith only[aO,aR,aM]
   ·linarith only[aO,aR,aM]
private theorem aI (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aM,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aL,t25,t26,t27,t28⟩:=cur
 have aN:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 linarith only[bad,t0,aM,t11,t13,t2,aL,aN,t4,t6,t9]
private theorem aJ (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aQ,aL,t18,t19,t20,t21,t22,t23,aP,aS,aN,t27,t28,t29,aR⟩:=cur
 have aM:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain hh1|hh1:=lt_or_ge w 18
  ·obtain aR|aR|aR|aR:=aR
   ·obtain aN|aN:=aN
    ·obtain aL|aL|aL:=aL
     ·obtain hh5|hh5:=lt_or_ge w 1
      ·obtain t27|t27:=t27
       ·linarith only[bad,hh0,hh5,t0,aO,t12,aQ,aL,aP,aN,t27,aM]
       ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
        ·linarith only[hh7,t12,t27,t4]
        ·linarith only[bad,hh5,hh7,t0,aO,t12,aQ,aL,t2,aP,aN,aM]
      ·linarith only[bad,hh0,hh5,t1,aO,t12,aQ,aL,aP,aN,aM,t4,t7]
     ·linarith only[aL,aR,aM]
     ·linarith only[bad,t0,aO,aL,t2,aP,aS,aR,aM,t4,t5,t7]
    ·linarith only[bad,t0,aO,aQ,t2,aP,aS,aN,aR,aM,t4,t7]
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t27|t27:=t27
     ·obtain t15|t15:=t15
      ·obtain aN|aN:=aN
       ·obtain aL|aL|aL:=aL
        ·linarith only[bad,hh0,hh3,t0,aO,t12,aQ,aL,aP,aN,t27,aM]
        ·linarith only[t15,aL,aM]
        ·linarith only[bad,t0,aO,t15,aL,aP,aS,t27,aM,t4,t5,t7]
       ·linarith only[bad,hh3,t0,aO,t15,aQ,aP,aS,aN,t27,aM,t4]
      ·linarith only[bad,hh0,hh3,t0,aO,t12,t15,aQ,aP,t27,aR,aM]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·obtain t15|t15:=t15
       ·obtain aN|aN:=aN
        ·obtain aL|aL|aL:=aL
         ·linarith only[bad,hh3,hh5,t0,aO,t12,aQ,aL,t2,aP,aN,aM]
         ·linarith only[t15,aL,aM]
         ·linarith only[bad,t0,aO,t15,aL,t2,aP,aS,t27,aM,t4,t7]
        ·linarith only[bad,hh3,t0,aO,t15,aQ,t2,aP,aS,aN,aM,t4]
       ·linarith only[bad,hh3,hh5,t0,aO,t12,t15,aQ,t2,aP,aR,aM]
    ·obtain t15|t15:=t15
     ·obtain aN|aN:=aN
      ·obtain aL|aL|aL:=aL
       ·linarith only[bad,hh0,hh3,t1,aO,t12,aQ,aL,aP,aN,aM,t4,t7]
       ·linarith only[t15,aL,aM]
       ·linarith only[bad,hh3,aO,t15,aL,t2,aP,aS,aM,t4,t5,t7]
      ·linarith only[bad,t0,aO,t15,aQ,t2,aP,aS,aN,aM,t4,t7]
     ·linarith only[bad,hh0,hh3,t1,aO,t12,t15,aQ,aP,aR,aM,t4,t7]
   ·linarith only[bad,hh1,t0,aO,t13,t2,aS,aR,aM,t4,t7,t8,t9]
   ·linarith only[bad,t0,aO,t13,t2,aP,aS,aR,aM,t4,t7,t9]
  ·linarith only[bad,hh1,t1,aO,aQ,t2,aP,aS,aM,t4,t7,t9]
private theorem aK (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16):0<=uvH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aO,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aR,t17,aL,t19,t20,t21,t22,t23,aN,aP,aQ,t27⟩:=cur
 have aM:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain aL|aL|aL|aL:=aL
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t7,t8]
 ·linarith only[bad,t0,aO,t13,aL,aN,aP,aQ,aM,t4,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·obtain hh2|hh2:=lt_or_ge k 42
   ·linarith only[bad,hh2,t1,aO,t11,t13,aL,aN,aM,t4,t7,t8,t9]
   ·linarith only[bad,hh2,t0,aO,t11,t13,aL,aN,t27,aM,t4,t8,t9]
  ·linarith only[bad,t0,aO,t11,t13,aL,t2,aN,t27,aM,t4,t7,t9]
 ·linarith only[bad,t0,aO,t11,aR,aL,aN,aP,aQ,aM,t4,t8,t9]
theorem K28 (height:h=16):uvH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact aH base cur height
 ·exact aI base cur height
 ·exact aJ base cur height
 ·exact aK base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost6x70
