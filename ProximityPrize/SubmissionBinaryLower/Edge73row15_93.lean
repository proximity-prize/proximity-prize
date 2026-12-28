import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA:EdgeRate70:=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aC,t17,t18,t19,aw,t21,av⟩:=cur
 have aA:0<=h-256:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain av|av|av:=av
  ·linarith only[hh0,av]
  ·obtain t15|t15:=t15
   ·linarith only[bad,pos,aB,t11,t13,t15,t2,av,aA,t4,t6,t7,t9]
   ·linarith only[bad,floor,t0,aB,t11,t13,t15,t2,av,aA,t4,t7,t9]
  ·obtain aw|aw|aw|aw:=aw
   ·linarith only[bad,floor,t0,aB,t13,t14,t2,aw,av,aA,t4,t5,t9]
   ·linarith only[aw,av,aA]
   ·linarith only[bad,floor,t0,aB,t11,t13,t14,t2,aw,aA,t4,t5,t9]
   ·linarith only[bad,floor,t0,t11,t13,t14,t2,aw,av,aA,t4,t5,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh2,t12,t4,t5]
  ·obtain aC|aC:=aC
   ·linarith only[bad,hh0,hh2,pos,t0,aB,t12,t13,aC,t5,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh4,t12,aC,t4]
    ·linarith only[bad,hh0,hh4,pos,t0,aB,t12,t13,aC,t2,t9]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,av,t25,t26,t27,t28⟩:=cur
 have aA:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,aw,t11,t13,t2,av,aA,t4,t7,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aA,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,av,t18,t19,t20,t21,t22,t23,aF,aC,t26,t27,t28,t29,aw⟩:=cur
 have aB:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aw|aw|aw|aw:=aw
  ·obtain av|av|av:=av
   ·linarith only[bad,floor,hh0,t0,aA,t12,t14,aD,av,aC,aB,t4,t7]
   ·linarith only[av,aw,aB]
   ·linarith only[bad,floor,t0,aA,t14,av,aC,aw,aB,t4,t5,t7]
  ·obtain av|av|av:=av
   ·linarith only[bad,floor,hh0,t0,aA,t12,t14,aD,av,aC,aB,t4,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,aA,t12,aD,av,t27,aw,t5]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·linarith only[bad,hh4,pos,t0,aA,t12,t14,aD,av,t2,aw]
   ·linarith only[bad,floor,t0,aA,t14,av,aC,aw,aB,t4,t5,t7]
  ·linarith only[bad,floor,t0,aA,t13,t2,aF,aC,aw,aB,t4,t7,t8,t9]
  ·linarith only[bad,floor,t0,aA,t13,t2,aC,aw,aB,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aF,t17,av,t19,t20,t21,t22,t23,aA,aC,aD,t27⟩:=cur
 have aw:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain av|av|av|av:=av
 ·linarith only[bad,floor,t0,aB,t11,aF,av,aA,aC,aD,aw,t4,t7,t8]
 ·linarith only[bad,floor,t0,aB,t13,av,aA,aC,aD,aw,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,aB,t11,t13,av,t2,aA,aw,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,aB,t11,aF,av,aA,aC,aD,aw,t4,t8,t9]
theorem K8Z (height:256<=h):uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height pos floor
 ·exact a8 base cur height pos floor
 ·exact a9 base cur height pos floor
 ·exact ab base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9:EdgeRate70:=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,t18,t19,aw,av,aA⟩:=cur
 have aB:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain av|av|av:=av
   ·linarith only[bad,pos,aC,t11,t13,t15,t2,av,aB,t4,t6,t7,t9]
   ·obtain aw|aw|aw|aw:=aw
    ·linarith only[bad,floor,t0,aC,t13,t14,t2,aw,av,aB,t4,t5,t9]
    ·linarith only[aw,av,aB]
    ·linarith only[bad,floor,t0,aC,t11,t13,t14,t2,aw,aB,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aw,av,aB,t4,t9]
   ·obtain aA|aA|aA:=aA
    ·obtain aD|aD:=aD
     ·linarith only[bad,hh0,pos,t0,aC,t12,t13,aD,aA,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aD,t4]
      ·linarith only[bad,hh5,pos,t0,aC,t12,t13,t2,aA,t9]
    ·linarith only[av,aA,aB]
    ·linarith only[av,aA,aB]
  ·obtain av|av|av:=av
   ·linarith only[bad,floor,t0,aC,t11,t13,t15,t2,av,aB,t4,t7,t9]
   ·obtain aw|aw|aw|aw:=aw
    ·linarith only[bad,floor,t0,aC,t13,t14,t2,aw,av,aB,t4,t5,t9]
    ·linarith only[aw,av,aB]
    ·linarith only[bad,floor,t0,aC,t11,t13,t14,t2,aw,aB,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,aw,av,aB,t4,t9]
   ·obtain aA|aA|aA:=aA
    ·obtain aD|aD:=aD
     ·linarith only[bad,hh0,pos,t0,aC,t12,t13,aD,aA,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,aD,t4]
      ·linarith only[bad,hh5,pos,t0,aC,t12,t13,t2,aA,t9]
    ·linarith only[av,aA,aB]
    ·linarith only[av,aA,aB]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,av,t25,t26,t27,t28⟩:=cur
 have aA:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,aw,t11,t13,t14,t2,av,aA,t7,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aA,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,av,t18,t19,t20,t21,t22,t23,aF,aC,t26,t27,t28,t29,aw⟩:=cur
 have aB:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 173
 ·obtain aw|aw|aw|aw:=aw
  ·obtain av|av|av:=av
   ·linarith only[bad,floor,t0,aA,t14,aD,av,t2,aC,aB,t5,t7]
   ·linarith only[av,aw,aB]
   ·linarith only[bad,floor,t0,aA,t14,av,t2,aC,aw,aB,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain av|av|av:=av
    ·linarith only[bad,floor,t0,aA,t14,aD,av,t2,aC,aB,t5,t7]
    ·linarith only[bad,hh3,pos,t0,aA,t12,t14,aD,av,aw]
    ·linarith only[bad,floor,t0,aA,t14,av,t2,aC,aw,aB,t5,t7]
  ·linarith only[bad,floor,hh0,pos,aA,t13,t14,aF,aC,aw,aB,t7,t8,t9]
  ·linarith only[bad,hh0,pos,aA,t13,t14,t2,aC,aw,aB,t9]
 ·linarith only[bad,hh0,pos,t0,aA,t14,aD,t2,aC,aB,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aA,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aF,t17,av,t19,t20,t21,t22,t23,aw,aB,aD,t27⟩:=cur
 have aC:0<=h-128/\0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain av|av|av|av:=av
 ·linarith only[bad,floor,pos,aA,t11,aF,av,aw,aB,aD,aC,t3,t7,t8]
 ·linarith only[bad,floor,pos,aA,t13,av,aw,aB,aD,aC,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,aA,t11,t13,t14,av,aw,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,aA,t11,t13,t14,av,t2,aw,t27,t7,t9]
 ·linarith only[bad,floor,aA,t11,aF,av,t2,aw,aB,aD,aC,t3,t8,t9]
theorem K90 (height:h=128):ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7:EdgeRate70:=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem am (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,av,aG,t18,aF,aw,aA,aD⟩:=cur
 have aB:0<=h-4/\0<=4-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aA|aA|aA:=aA
  ·obtain t15|t15:=t15
   ·linarith only[bad,aC,t11,t13,t15,t2,aA,aB,t4,t6,t7,t9]
   ·obtain aG|aG|aG:=aG
    ·linarith only[bad,t0,aC,t11,t13,t15,aG,aA,aB,t4,t7,t9]
    ·linarith only[bad,t0,aC,t11,t13,t15,aG,aA,aB,t4,t7,t9]
    ·linarith only[bad,t0,aC,t11,t13,aG,t2,aA,aB,t4,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge k 9
   ·obtain aw|aw|aw|aw:=aw
    ·obtain av|av:=av
     ·linarith only[bad,hh0,t0,aC,t12,t13,t14,av,aw,aA,aB,t4,t9]
     ·linarith only[bad,t0,aC,t13,av,t2,aw,aA,aB,t4,t9]
    ·linarith only[aw,aA,aB]
    ·linarith only[bad,hh0,hh3,aC,t11,t12,t13,t14,t2,aw,aB,t4,t9]
    ·obtain av|av:=av
     ·obtain aF|aF|aF|aF:=aF
      ·linarith only[bad,t0,t11,t13,t14,av,aF,aw,aA,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,av,aF,aw,aA,t9]
      ·linarith only[bad,t0,t11,t13,t14,av,aF,aw,aA,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,av,aF,aw,aA,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh6,t12,av,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,av,t2,aw,aA,t9]
   ·obtain av|av:=av
    ·linarith only[bad,hh0,hh3,t0,aC,t11,t12,t13,av,aB,t4,t9]
    ·obtain aw|aw|aw|aw:=aw
     ·linarith only[bad,hh3,t0,aC,t13,av,t2,aw,t4,t9]
     ·linarith only[aw,aA,aB]
     ·linarith only[bad,t0,aC,t11,t13,av,t2,aw,aB,t4,t9]
     ·linarith only[bad,hh3,t0,t11,t13,av,t2,aw,aB,t4,t9]
  ·obtain aD|aD|aD:=aD
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·linarith only[bad,hh0,hh3,t0,aC,t12,t13,aA,aD,t5,t7,t9]
    ·obtain av|av:=av
     ·linarith only[bad,hh0,hh3,t0,aC,t12,t13,av,aD,t4,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,av,t4]
      ·linarith only[bad,hh5,t0,aC,t12,t13,av,t2,aA,aD,t9]
   ·linarith only[aA,aD,aB]
   ·linarith only[aA,aD,aB]
private theorem ao (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,aB,av,t26,t27,t28⟩:=cur
 have aA:0<=h-4/\0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain av|av:=av
 ·linarith only[bad,t0,aw,t11,t13,t14,aB,av,aA,t4,t7,t9]
 ·linarith only[bad,t0,aw,t11,t13,t2,av,aA,t4,t6,t9]
private theorem ap (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aB,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aF,av,t18,t19,t20,t21,t22,t23,aC,aD,aG,t27,t28,aH,aw⟩:=cur
 have aA:0<=h-4/\0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aG|aG:=aG
  ·obtain aw|aw|aw|aw:=aw
   ·obtain av|av|av:=av
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,t0,aB,t12,aF,av,aC,aD,t27,aA,t5,t7]
     ·linarith only[bad,t0,aB,aF,av,t2,aC,aG,t27,aA,t4,t7]
    ·linarith only[av,aw,aA]
    ·linarith only[bad,hh0,t0,aB,t12,t14,av,aC,aD,aw,aA,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain av|av|av:=av
     ·linarith only[bad,hh0,t0,aB,t12,aF,av,aC,aD,t27,aA,t5,t7]
     ·linarith only[bad,hh0,t0,aB,t12,aF,av,aC,t27,aw,aA,t5,t7]
     ·linarith only[bad,hh0,t0,aB,t12,av,aC,aD,t27,aw,aA,t5,t7]
    ·obtain av|av|av:=av
     ·linarith only[bad,t0,aB,aF,av,t2,aC,aG,t27,aA,t4,t7]
     ·linarith only[bad,t0,aB,aF,av,t2,aC,t27,aw,aA,t4,t7]
     ·linarith only[bad,t0,aB,av,t2,aC,aG,t27,aw,aA,t4,t7]
   ·linarith only[bad,t0,aB,t13,t2,aC,aG,aw,aA,t4,t7,t8,t9]
   ·linarith only[bad,t0,aB,t13,t2,aC,aG,aw,aA,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 2
   ·obtain aw|aw|aw|aw:=aw
    ·obtain av|av|av:=av
     ·linarith only[bad,hh2,aB,t12,aF,av,t2,aC,aD,aG,aA,t4,t7]
     ·linarith only[av,aw,aA]
     ·linarith only[bad,t0,aB,av,t2,aC,aD,aG,aw,aA,t4,t7]
    ·obtain av|av|av:=av
     ·linarith only[bad,hh2,aB,t12,aF,av,t2,aC,aD,aG,aA,t4,t7]
     ·linarith only[bad,t0,aB,t14,aF,av,aC,aG,aw,aA,t4,t7]
     ·linarith only[bad,t0,aB,av,t2,aC,aD,aG,aw,aA,t4,t7]
    ·linarith only[bad,hh2,aB,t12,t13,t2,aC,aD,aw,aA,t4,t7,t8,t9]
    ·linarith only[hh2,t1,t12,t13,t2,aw,aA,t4]
   ·obtain hh4|hh4:=lt_or_ge w 6
    ·obtain aH|aH:=aH
     ·obtain av|av|av:=av
      ·linarith only[bad,hh2,t0,aB,t12,t14,aF,av,t2,aC,aD,aA,t7]
      ·linarith only[av,aH,aA]
      ·linarith only[bad,hh2,t0,aB,t12,t14,av,t2,aC,aD,aH,aA,t7]
     ·obtain hh7|hh7:=lt_or_ge k 5
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain aw|aw|aw|aw:=aw
        ·linarith only[bad,hh2,hh8,t0,aB,t12,aF,aC,aD,aG,aw,aA,t7]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh2,hh8,t0,aB,t12,t15,aF,aC,aD,aG,aA,t7]
         ·linarith only[bad,hh2,hh8,t0,aB,t12,t15,aF,aC,aG,aw,aA,t7]
        ·linarith only[bad,hh8,t0,aB,t13,aC,aH,aw,aA,t4,t7,t8,t9]
        ·linarith only[bad,hh4,hh8,t0,aB,t13,aC,aD,aw,aA,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge c 8
        ·obtain hh10|hh10:=lt_or_ge ((r-e)/2) 4
         ·obtain aw|aw|aw|aw:=aw
          ·linarith only[hh9,aF,aw,aA]
          ·linarith only[bad,hh2,hh9,t0,aB,t12,t14,aF,t2,aC,aw,aA,t7]
          ·linarith only[bad,hh7,t0,aB,t13,aC,aH,aw,aA,t4,t7,t8,t9]
          ·linarith only[hh10,hh8,t12,t13,t2,aw,aA,t4]
         ·linarith only[hh10,hh7,hh8,t12,t14,t2,aC,t7]
        ·obtain av|av|av:=av
         ·linarith only[bad,hh2,t0,aB,t12,t14,aF,av,aC,aD,aA,t4,t7]
         ·linarith only[bad,hh2,hh9,t0,aB,t12,t14,av,t2,aC,aD,aA,t7]
         ·linarith only[bad,hh2,t0,aB,t12,t13,t14,av,t2,aC,aD,aA,t7]
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain aw|aw|aw|aw:=aw
        ·linarith only[bad,hh2,hh7,hh8,t0,aB,t12,aF,aD,aw,aA,t4]
        ·linarith only[bad,hh2,hh7,hh8,t0,aB,t12,aF,aD,aG,aw,aA]
        ·linarith only[bad,hh8,t0,aB,t13,aC,aH,aw,aA,t4,t7,t8,t9]
        ·linarith only[bad,hh7,hh8,t0,aB,t13,aD,aw,aA,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 4
        ·obtain aw|aw|aw|aw:=aw
         ·obtain av|av|av:=av
          ·linarith only[bad,hh2,hh7,t0,aB,t12,aF,av,t2,aD,aA,t4]
          ·linarith only[av,aw,aA]
          ·linarith only[bad,hh2,t0,aB,t12,t14,av,t2,aC,aD,aw,aA,t7]
         ·obtain av|av|av:=av
          ·linarith only[bad,hh2,hh7,t0,aB,t12,aF,av,t2,aD,aA,t4]
          ·linarith only[bad,hh2,hh7,t0,aB,t12,t14,aF,av,t2,aw,aA]
          ·linarith only[bad,hh2,t0,aB,t12,t14,av,t2,aC,aD,aw,aA,t7]
         ·linarith only[bad,hh9,t0,aB,t12,t13,aC,aH,aw,aA,t4,t7,t8,t9]
         ·linarith only[hh8,hh9,t12,t13,t2,aw,aA,t4]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh9,t0,aB,t12,t14,t15,aF,aC,aD,aA,t4,t7]
         ·linarith only[bad,hh7,hh9,t0,aB,t12,t14,t15,aF,t2,aH,aA]
    ·linarith only[bad,hh4,t1,aB,aF,t2,aC,aD,aA,t4,t7,t9]
private theorem aq (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aC,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aD,t17,aA,t19,t20,t21,t22,av,aB,aF,aG,t27⟩:=cur
 have aw:0<=h-4/\0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain aA|aA|aA|aA:=aA
 ·linarith only[bad,t0,aC,t11,aD,aA,aB,aF,aG,aw,t4,t7,t8]
 ·linarith only[bad,t0,aC,t13,aA,aB,aF,aG,aw,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 12
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·linarith only[hh1,hh2,t1,t13,aA,aB,aw,t7,t8]
   ·obtain av|av|av|av:=av
    ·linarith only[bad,hh1,hh2,aC,t11,aD,aA,av,aB,aw,t4,t7,t8]
    ·linarith only[bad,hh2,aC,t13,av,aB,aF,aG,aw,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,aC,t11,t13,av,aB,aw,t4,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge w 22
     ·linarith only[bad,hh2,hh4,aC,t11,t13,t2,av,aB,aw,t4,t8,t9]
     ·linarith only[hh1,hh4,t1,aA,t2,aw,t7]
  ·obtain av|av|av|av:=av
   ·linarith only[bad,t0,aC,t11,aD,aA,t2,av,aB,aw,t4,t7,t8]
   ·linarith only[bad,hh1,t0,aC,t13,aA,av,aB,aF,t4,t7,t8,t9]
   ·linarith only[bad,t0,aC,t11,t13,t2,av,aB,aw,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,aC,t11,t15,aD,aA,t2,aB,aw,t4,t7,t8]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 6
     ·linarith only[hh1,hh4,t12,t4]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh1,hh4,t0,aC,t11,t12,t15,aD,av,t27,aw,t7]
      ·linarith only[bad,hh4,t0,aC,t11,t12,t14,t15,aD,t2,av,aB,t27,aw]
 ·linarith only[bad,t0,aC,t11,aD,aA,aB,aF,aG,aw,t4,t8,t9]
theorem K91 (height:h=4):ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact am base cur height pos floor
 ·exact ao base cur height pos floor
 ·exact ap base cur height pos floor
 ·exact aq base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
