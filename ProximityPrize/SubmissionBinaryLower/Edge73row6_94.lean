import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn:EdgeRate70:=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aI,t17,t18,t19,aD,aC,aF⟩:=cur
 have aG:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,pos,aH,t11,t13,t15,t2,aC,aG,t4,t6,t7,t9]
   ·obtain aD|aD|aD|aD:=aD
    ·linarith only[bad,floor,hh0,t0,aH,t12,t13,t14,t2,aD,aC,aG,t4,t9]
    ·linarith only[aD,aC,aG]
    ·linarith only[bad,floor,hh0,t0,aH,t11,t12,t13,t14,t2,aD,aG,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aD,aC,aG,t4,t9]
   ·obtain aF|aF|aF:=aF
    ·obtain aI|aI:=aI
     ·linarith only[bad,hh0,pos,t0,aH,t12,t13,aI,aF,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aI,t4]
      ·linarith only[bad,hh5,pos,t0,aH,t12,t13,t2,aF,t9]
    ·linarith only[aC,aF,aG]
    ·linarith only[aC,aF,aG]
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,floor,t0,aH,t11,t13,t15,t2,aC,aG,t4,t7,t9]
   ·obtain aD|aD|aD|aD:=aD
    ·linarith only[bad,floor,hh0,t0,aH,t12,t13,t14,t2,aD,aC,aG,t4,t9]
    ·linarith only[aD,aC,aG]
    ·linarith only[bad,floor,hh0,t0,aH,t11,t12,t13,t14,t2,aD,aG,t4,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aD,aC,aG,t4,t9]
   ·obtain aF|aF|aF:=aF
    ·obtain aI|aI:=aI
     ·linarith only[bad,hh0,pos,t0,aH,t12,t13,aI,aF,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aI,t4]
      ·linarith only[bad,hh5,pos,t0,aH,t12,t13,t2,aF,t9]
    ·linarith only[aC,aF,aG]
    ·linarith only[aC,aF,aG]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aD,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aC,t25,t26,t27,t28⟩:=cur
 have aF:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,aD,t11,t13,t14,t2,aC,aF,t4,t7,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aF,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aI,aC,t18,t19,t20,t21,t22,t23,aJ,aH,t26,t27,t28,t29,aD⟩:=cur
 have aG:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aD|aD|aD|aD:=aD
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,hh0,pos,t0,aF,t12,t14,aI,aC,aH,aG,t4]
   ·linarith only[aC,aD,aG]
   ·linarith only[bad,floor,aF,t14,aC,t2,aH,aD,aG,t4,t5,t7]
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,hh0,pos,t0,aF,t12,t14,aI,aC,aH,aG,t4]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aF,t12,aI,aC,t27,aD,t5]
    ·linarith only[bad,pos,t0,aF,aI,aC,t2,t27,aD,t4]
   ·linarith only[bad,floor,aF,t14,aC,t2,aH,aD,aG,t4,t5,t7]
  ·linarith only[bad,floor,pos,aF,t13,t2,aJ,aH,aD,aG,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aF,t13,t2,aH,aD,aG,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aF,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aJ,t17,aC,t19,t20,t21,t22,t23,aD,aH,aI,t27⟩:=cur
 have aG:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear * - hn;omega
 obtain aC|aC|aC|aC:=aC
 ·linarith only[bad,floor,pos,aF,t11,aJ,aC,aD,aH,aI,aG,t4,t7,t8]
 ·linarith only[bad,floor,pos,aF,t13,aC,aD,aH,aI,aG,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge e 1
  ·linarith only[bad,hh1,pos,t0,aF,t11,t13,t14,aC,aD,t7,t8,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 22
   ·linarith only[hh2,t1,t12,t13,aC,t2,aD,aG,t4,t7,t8]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh1,hh2,pos,t0,aF,t11,t12,aJ,aC,aD,t27,aG,t7,t8]
    ·linarith only[bad,pos,t0,aF,t11,t13,aC,t2,aD,t27,t4,t7,t9]
 ·linarith only[bad,floor,aF,t11,aJ,aC,t2,aD,aH,aI,aG,t3,t8,t9]
theorem K5h (height:h=16):uvn.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height pos floor
 ·exact a8 base cur height pos floor
 ·exact a9 base cur height pos floor
 ·exact ab base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94
section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb:EdgeRate70:=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aI,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,t18,t19,aF,aC,aH⟩:=cur
 have aG:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aC|aC|aC:=aC
  ·obtain t15|t15:=t15
   ·linarith only[bad,aI,t11,t13,t15,t2,aC,aG,t4,t6,t7,t9]
   ·linarith only[bad,t0,aI,t11,t13,t15,t2,aC,aG,t4,t7,t9]
  ·obtain aF|aF|aF|aF:=aF
   ·linarith only[bad,hh0,t0,aI,t12,t13,t14,t2,aF,aC,aG,t4,t9]
   ·linarith only[aF,aC,aG]
   ·obtain aD|aD:=aD
    ·linarith only[bad,hh0,t0,aI,t11,t12,t13,t14,aD,aF,aG,t4,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aD,t4]
     ·linarith only[bad,hh4,t0,aI,t11,t12,t13,aD,t2,aF,aG,t9]
   ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t2,aF,aC,aG,t4,t9]
  ·obtain aH|aH|aH:=aH
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain aD|aD:=aD
     ·linarith only[bad,hh0,hh3,t0,aI,t12,t13,aD,aC,aH,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aD,t4]
      ·linarith only[bad,hh3,hh5,t0,aI,t12,t13,t2,aC,aH,t9]
    ·linarith only[bad,hh0,hh3,aI,t12,t13,t2,aC,aH,t4,t7,t9]
   ·linarith only[aC,aH,aG]
   ·linarith only[aC,aH,aG]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aD,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aC,t25,t26,t27,t28⟩:=cur
 have aF:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 linarith only[bad,t0,aD,t11,t13,t2,aC,aF,t4,t6,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aK,aD,t18,t19,t20,t21,t22,t23,aG,aJ,aI,t27,t28,t29,aC⟩:=cur
 have aF:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aI|aI:=aI
  ·obtain aC|aC|aC|aC:=aC
   ·obtain aD|aD|aD:=aD
    ·linarith only[bad,hh0,t0,aH,t12,t14,aK,aD,t2,aG,aI,aF,t7]
    ·linarith only[aD,aC,aF]
    ·linarith only[bad,t0,aH,t14,aD,aG,aJ,aC,aF,t4,t5,t7]
   ·obtain aD|aD|aD:=aD
    ·linarith only[bad,hh0,t0,aH,t12,t14,aK,aD,t2,aG,aI,aF,t7]
    ·linarith only[bad,hh0,t0,aH,t12,t14,aK,aD,aG,aC,aF,t4,t7]
    ·linarith only[bad,t0,aH,t14,aD,aG,aJ,aC,aF,t4,t5,t7]
   ·linarith only[bad,t0,aH,t13,t2,aG,aI,aC,aF,t4,t7,t8,t9]
   ·linarith only[bad,t0,aH,t13,t2,aG,aI,aC,aF,t4,t7,t9]
  ·obtain aC|aC|aC|aC:=aC
   ·linarith only[bad,t0,aH,aK,t2,aG,aJ,aI,aC,aF,t4,t7]
   ·linarith only[bad,t0,aH,aK,t2,aG,aJ,aI,aC,aF,t4,t7]
   ·linarith only[bad,t0,aH,t13,t2,aG,aJ,aC,aF,t4,t7,t8,t9]
   ·linarith only[bad,t0,aH,t13,t2,aG,aJ,aC,aF,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aG,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aI,t17,aC,t19,t20,t21,t22,aH,aD,aJ,t26,t27⟩:=cur
 have aF:0<=h-16/\0<=16-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear * - hn;omega
 obtain aC|aC|aC|aC:=aC
 ·linarith only[bad,t0,aG,t11,aI,aC,t2,aD,aJ,aF,t4,t7,t8]
 ·linarith only[bad,t0,aG,t13,t14,aC,aD,aJ,aF,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 45
  ·linarith only[bad,hh1,aG,t11,t13,aC,t2,aD,aF,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh1,t0,aG,t11,aI,aC,aD,t27,aF,t4,t7,t8]
   ·obtain hh3|hh3:=lt_or_ge k 43
    ·linarith only[bad,hh3,aG,t11,t13,aC,t2,aD,t27,aF,t4,t7,t9]
    ·obtain aH|aH|aH|aH:=aH
     ·linarith only[bad,t0,aG,t11,aI,aC,t2,aH,aD,t27,aF,t4,t7]
     ·linarith only[bad,hh1,t0,aG,t2,aH,aD,aJ,t27,t4,t7,t9]
     ·linarith only[bad,hh3,t0,aG,t11,t13,t2,aH,aD,t27,aF,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 23
      ·linarith only[hh3,hh5,t12,t13,aC,aD,t27,aF,t4]
      ·obtain t15|t15:=t15
       ·linarith only[bad,t0,aG,t11,t15,aI,aC,t2,aD,t27,aF,t4,t7]
       ·linarith only[bad,hh5,t0,aG,t11,t12,t14,t15,aI,t2,aH,aD,t27,aF]
 ·linarith only[bad,t0,aG,t11,aI,aC,t2,aD,aJ,aF,t4,t8,t9]
theorem K5g (height:h=16):utb.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
end
section
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8:EdgeRate70:=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aC,t17,t18,aG,aD,aF,aI⟩:=cur
 have aJ:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aF|aF|aF:=aF
  ·obtain t15|t15:=t15
   ·linarith only[bad,aH,t11,t13,t15,t2,aF,aJ,t4,t6,t7,t9]
   ·linarith only[bad,t0,aH,t11,t13,t15,t2,aF,aJ,t4,t7,t9]
  ·obtain aD|aD|aD|aD:=aD
   ·linarith only[bad,hh0,t0,aH,t12,t13,t14,t2,aD,aF,aJ,t4,t9]
   ·linarith only[aD,aF,aJ]
   ·obtain aG|aG|aG|aG:=aG
    ·obtain aC|aC:=aC
     ·linarith only[bad,t0,aH,t11,t13,t14,aC,aG,aD,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aG,t4]
      ·linarith only[bad,hh5,t0,aH,t11,t12,t13,aC,t2,aD,t9]
    ·obtain aC|aC:=aC
     ·linarith only[bad,hh0,t0,aH,t11,t12,t13,t14,aC,aG,aD,t9]
     ·linarith only[aC,aG]
    ·obtain aC|aC:=aC
     ·linarith only[bad,hh0,aH,t11,t12,t13,t14,aC,aG,aD,t4,t9]
     ·linarith only[aC,aG]
    ·obtain aC|aC:=aC
     ·linarith only[bad,hh0,t0,aH,t11,t12,t13,aC,aG,aD,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aC,t4]
      ·linarith only[bad,hh5,t0,aH,t11,t12,t13,aG,t2,aD,t9]
   ·linarith only[bad,t0,t11,t13,t14,t2,aD,aF,aJ,t4,t5,t9]
  ·obtain aI|aI|aI:=aI
   ·obtain aC|aC:=aC
    ·linarith only[bad,hh0,t0,aH,t12,t13,aC,aF,aI,t4,t7,t9]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,aC,t4]
     ·linarith only[bad,hh4,t0,aH,t12,t13,aC,t2,aF,aI,t9]
   ·linarith only[aF,aI,aJ]
   ·linarith only[aF,aI,aJ]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aD,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aC,t25,t26,t27,t28⟩:=cur
 have aF:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[bad,t0,aD,t11,t13,t14,t2,aC,aF,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aH,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aJ,aC,t18,t19,t20,t21,t22,t23,aG,aI,t26,t27,t28,t29,aD⟩:=cur
 have aF:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain aD|aD|aD|aD:=aD
 ·obtain aC|aC|aC:=aC
  ·linarith only[bad,aH,t14,aJ,aC,t2,aG,aI,aF,t4,t5,t7]
  ·linarith only[aC,aD,aF]
  ·linarith only[bad,aH,t14,aC,t2,aG,aI,aD,aF,t4,t5,t7]
 ·obtain aC|aC|aC:=aC
  ·linarith only[bad,aH,t14,aJ,aC,t2,aG,aI,aF,t4,t5,t7]
  ·linarith only[bad,t0,aH,t14,aJ,aC,aG,aD,aF,t4,t5,t7]
  ·linarith only[bad,aH,t14,aC,t2,aG,aI,aD,aF,t4,t5,t7]
 ·linarith only[bad,aH,t13,t14,t2,aG,aI,aD,aF,t7,t8,t9]
 ·linarith only[bad,aH,t13,t14,t2,aG,aI,aD,aF,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aG,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aI,t17,aC,t19,t20,t21,t22,t23,aF,aH,t26,t27⟩:=cur
 have aD:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain aC|aC|aC|aC:=aC
 ·linarith only[bad,aG,t11,t14,aI,aC,t2,aF,aH,aD,t3,t7,t8]
 ·linarith only[bad,aG,t13,t14,aC,t2,aF,aH,aD,t3,t7,t8,t9]
 ·linarith only[bad,aG,t11,t13,t14,aC,t2,aF,aD,t3,t7,t8,t9]
 ·linarith only[bad,aG,t11,t14,aI,aC,t2,aF,aH,aD,t3,t8,t9]
theorem K5i (height:h=64):ux8.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height pos floor
 ·exact ao base cur height pos floor
 ·exact ap base cur height pos floor
 ·exact aq base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51
section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB:EdgeRate70:=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem av (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aI,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aC,t17,t18,t19,aF,aD,aH⟩:=cur
 have aG:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain aD|aD|aD:=aD
   ·linarith only[bad,pos,aI,t11,t13,t15,t2,aD,aG,t4,t6,t7,t9]
   ·obtain aF|aF|aF|aF:=aF
    ·linarith only[bad,floor,hh0,t0,aI,t12,t13,t14,t2,aF,aD,aG,t4,t9]
    ·linarith only[aF,aD,aG]
    ·obtain aC|aC:=aC
     ·linarith only[bad,floor,hh0,t0,aI,t11,t12,t13,t14,aC,aF,aG,t4,t9]
     ·linarith only[bad,floor,t0,aI,t11,t13,aC,t2,aF,aG,t4,t9]
    ·obtain aC|aC:=aC
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,aC,aF,aD,aG,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,aC,t2,aF,aD,aG,t4,t9]
   ·obtain aH|aH|aH:=aH
    ·obtain aC|aC:=aC
     ·linarith only[bad,hh0,pos,t0,aI,t12,t13,aC,aH,t9]
     ·linarith only[bad,pos,t0,aI,t13,t15,aC,aD,aH,t4,t7,t9]
    ·linarith only[aD,aH,aG]
    ·linarith only[aD,aH,aG]
  ·obtain aD|aD|aD:=aD
   ·linarith only[bad,floor,t0,aI,t11,t13,t15,t2,aD,aG,t4,t7,t9]
   ·obtain aF|aF|aF|aF:=aF
    ·linarith only[bad,floor,hh0,t0,aI,t12,t13,t14,t2,aF,aD,aG,t4,t9]
    ·linarith only[aF,aD,aG]
    ·obtain aC|aC:=aC
     ·linarith only[bad,floor,hh0,t0,aI,t11,t12,t13,t14,aC,aF,aG,t4,t9]
     ·linarith only[bad,floor,t0,aI,t11,t13,aC,t2,aF,aG,t4,t9]
    ·obtain aC|aC:=aC
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,aC,aF,aD,aG,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,aC,t2,aF,aD,aG,t4,t9]
   ·obtain aH|aH|aH:=aH
    ·obtain aC|aC:=aC
     ·linarith only[bad,hh0,pos,t0,aI,t12,t13,aC,aH,t9]
     ·linarith only[bad,pos,t0,aI,t13,aC,t2,aH,t4,t9]
    ·linarith only[aD,aH,aG]
    ·linarith only[aD,aH,aG]
private theorem aw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aD,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aC,t25,t26,t27,t28⟩:=cur
 have aF:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,aD,t11,t13,t2,aC,aF,t7,t9]
private theorem aA (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aF,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aI,aC,t18,t19,t20,t21,t22,t23,aJ,aH,t26,t27,t28,t29,aD⟩:=cur
 have aG:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aD|aD|aD|aD:=aD
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,floor,hh0,pos,aF,t12,t14,aI,aC,t2,aH,aG,t7]
   ·linarith only[aC,aD,aG]
   ·linarith only[bad,floor,aF,t14,aC,t2,aH,aD,aG,t4,t5,t7]
  ·obtain aC|aC|aC:=aC
   ·linarith only[bad,floor,hh0,pos,aF,t12,t14,aI,aC,t2,aH,aG,t7]
   ·linarith only[bad,hh0,pos,t0,aF,t12,t14,aI,aC,aD]
   ·linarith only[bad,floor,aF,t14,aC,t2,aH,aD,aG,t4,t5,t7]
  ·linarith only[bad,floor,pos,aF,t13,t2,aJ,aH,aD,aG,t7,t8,t9]
  ·linarith only[bad,floor,pos,aF,t13,t2,aH,aD,aG,t7,t9]
private theorem aB (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aF,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aJ,t17,aC,t19,t20,t21,t22,t23,aD,aG,aI,t27⟩:=cur
 have aH:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain aC|aC|aC|aC:=aC
 ·linarith only[bad,floor,pos,aF,t11,aJ,aC,aD,aG,aI,aH,t3,t7,t8]
 ·linarith only[bad,floor,pos,aF,t13,aC,aD,aG,aI,aH,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,aF,t11,t13,aC,aD,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,aF,t11,t13,aC,t2,aD,t27,t7,t9]
 ·linarith only[bad,floor,aF,t11,aJ,aC,t2,aD,aG,aI,aH,t3,t8,t9]
theorem K5j (height:h=32):uyB.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact av base cur height pos floor
 ·exact aw base cur height pos floor
 ·exact aA base cur height pos floor
 ·exact aB base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
end
