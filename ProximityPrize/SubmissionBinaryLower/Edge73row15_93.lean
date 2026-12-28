import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA : EdgeRate70 :=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain t22|t22|t22:=t22
  ·linarith only[hh0,t22]
  ·obtain t15|t15:=t15
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t22,t23,t4,t6,t7,t9]
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t22,t23,t4,t7,t9]
  ·obtain t20|t20|t20|t20:=t20
   ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t22,t23,t4,t5,t9]
   ·linarith only[t20,t22,t23]
   ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
   ·linarith only[bad,floor,t0,t11,t13,t14,t2,t20,t22,t23,t4,t5,t9]
 ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
  ·linarith only[hh2,t12,t4,t5]
  ·obtain t16|t16:=t16
   ·linarith only[bad,hh0,hh2,pos,t0,t10,t12,t13,t16,t5,t9]
   ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh4,t12,t16,t4]
    ·linarith only[bad,hh0,hh4,pos,t0,t10,t12,t13,t16,t2,t9]
private theorem uB8P (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8Q (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,t0,t10,t12,t14,t16,t17,t25,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,hh0,t0,t10,t12,t14,t16,t17,t25,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t5]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·linarith only[hh4,t12,t27,t4]
     ·linarith only[bad,hh4,pos,t0,t10,t12,t14,t16,t17,t2,t30]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·linarith only[bad,floor,t0,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,t0,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8R (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,t10,t11,t13,t18,t2,t24,t28,t4,t7,t8,t9]
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB8N (height:256<=h) : uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8O base cur height pos floor
 ·exact uB8P base cur height pos floor
 ·exact uB8Q base cur height pos floor
 ·exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9 : EdgeRate70 :=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,t0,t10,t13,t14,t2,t20,t21,t23,t4,t5,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t20,t23,t4,t5,t9]
    ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8K (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t14,t2,t24,t29,t7,t9]
private theorem uB8L (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge r 173
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,floor,t0,t10,t14,t16,t17,t2,t25,t31,t5,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t2,t25,t30,t31,t5,t7]
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
   ·linarith only[hh3,t12,t4,t5]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,floor,t0,t10,t14,t16,t17,t2,t25,t31,t5,t7]
    ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t30]
    ·linarith only[bad,floor,t0,t10,t14,t17,t2,t25,t30,t31,t5,t7]
  ·linarith only[bad,floor,hh0,pos,t10,t13,t14,t24,t25,t30,t31,t7,t8,t9]
  ·linarith only[bad,hh0,pos,t10,t13,t14,t2,t25,t30,t31,t9]
 ·linarith only[bad,hh0,pos,t0,t10,t14,t16,t2,t25,t31,t9]
private theorem uB8M (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t3,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t3,t7,t8,t9]
 ·obtain t27|t27:=t27
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t24,t27,t7,t8,t9]
  ·linarith only[bad,pos,t0,t10,t11,t13,t14,t18,t2,t24,t27,t7,t9]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t3,t8,t9]
theorem uB8I (height:h=128) : ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8J base cur height pos floor
 ·exact uB8K base cur height pos floor
 ·exact uB8L base cur height pos floor
 ·exact uB8M base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7 : EdgeRate70 :=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB75 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-4 /\ 0<=4-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·linarith only[bad,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t15,t17,t21,t23,t4,t7,t9]
    ·linarith only[bad,t0,t10,t11,t13,t17,t2,t21,t23,t4,t7,t9]
  ·obtain hh3|hh3:=lt_or_ge k 9
   ·obtain t20|t20|t20|t20:=t20
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,t0,t10,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,t0,t10,t13,t16,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·linarith only[bad,hh0,hh3,t10,t11,t12,t13,t14,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9]
      ·linarith only[bad,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      ·linarith only[bad,hh0,t0,t11,t12,t13,t16,t19,t20,t21,t9]
     ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh6,t12,t16,t4]
      ·linarith only[bad,hh6,t0,t11,t12,t13,t16,t2,t20,t21,t9]
   ·obtain t16|t16:=t16
    ·linarith only[bad,hh0,hh3,t0,t10,t11,t12,t13,t16,t23,t4,t9]
    ·obtain t20|t20|t20|t20:=t20
     ·linarith only[bad,hh3,t0,t10,t13,t16,t2,t20,t4,t9]
     ·linarith only[t20,t21,t23]
     ·linarith only[bad,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
     ·linarith only[bad,hh3,t0,t11,t13,t16,t2,t20,t23,t4,t9]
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
private theorem uB76 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-4 /\ 0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 ·linarith only[bad,t0,t10,t11,t13,t14,t24,t25,t29,t4,t7,t9]
 ·linarith only[bad,t0,t10,t11,t13,t2,t25,t29,t4,t6,t9]
private theorem uB77 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-4 /\ 0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
    ·linarith only[t17,t30,t31]
    ·linarith only[bad,hh0,t0,t10,t12,t14,t17,t24,t25,t30,t31,t4,t7]
   ·obtain t27|t27:=t27
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t25,t27,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t16,t17,t24,t27,t30,t31,t5,t7]
     ·linarith only[bad,hh0,t0,t10,t12,t17,t24,t25,t27,t30,t31,t5,t7]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t31,t4,t7]
     ·linarith only[bad,t0,t10,t16,t17,t2,t24,t27,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t26,t27,t30,t31,t4,t7]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t13,t2,t24,t26,t30,t31,t4,t7,t9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 2
   ·obtain t30|t30|t30|t30:=t30
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[t17,t30,t31]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,hh2,t10,t12,t16,t17,t2,t24,t25,t26,t31,t4,t7]
     ·linarith only[bad,t0,t10,t14,t16,t17,t24,t26,t30,t31,t4,t7]
     ·linarith only[bad,t0,t10,t17,t2,t24,t25,t26,t30,t31,t4,t7]
    ·linarith only[bad,hh2,t10,t12,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
    ·linarith only[hh2,t1,t12,t13,t2,t30,t31,t4]
   ·obtain hh4|hh4:=lt_or_ge w 6
    ·obtain t29|t29:=t29
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t2,t24,t25,t31,t7]
      ·linarith only[t17,t29,t31]
      ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t29,t31,t7]
     ·obtain hh7|hh7:=lt_or_ge k 5
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain t30|t30|t30|t30:=t30
        ·linarith only[bad,hh2,hh8,t0,t10,t12,t16,t24,t25,t26,t30,t31,t7]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t25,t26,t31,t7]
         ·linarith only[bad,hh2,hh8,t0,t10,t12,t15,t16,t24,t26,t30,t31,t7]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh4,hh8,t0,t10,t13,t24,t25,t30,t31,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge c 8
        ·obtain hh10|hh10:=lt_or_ge ((r-e)/2) 4
         ·obtain t30|t30|t30|t30:=t30
          ·linarith only[hh9,t16,t30,t31]
          ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t16,t2,t24,t30,t31,t7]
          ·linarith only[bad,hh7,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
          ·linarith only[hh10,hh8,t12,t13,t2,t30,t31,t4]
         ·linarith only[hh10,hh7,hh8,t12,t14,t2,t24,t7]
        ·obtain t17|t17|t17:=t17
         ·linarith only[bad,hh2,t0,t10,t12,t14,t16,t17,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh2,hh9,t0,t10,t12,t14,t17,t2,t24,t25,t31,t7]
         ·linarith only[bad,hh2,t0,t10,t12,t13,t14,t17,t2,t24,t25,t31,t7]
      ·obtain hh8|hh8:=lt_or_ge v 1
       ·obtain t30|t30|t30|t30:=t30
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t30,t31,t4]
        ·linarith only[bad,hh2,hh7,hh8,t0,t10,t12,t16,t25,t26,t30,t31]
        ·linarith only[bad,hh8,t0,t10,t13,t24,t29,t30,t31,t4,t7,t8,t9]
        ·linarith only[bad,hh7,hh8,t0,t10,t13,t25,t30,t31,t4,t9]
       ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 4
        ·obtain t30|t30|t30|t30:=t30
         ·obtain t17|t17|t17:=t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[t17,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·obtain t17|t17|t17:=t17
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t16,t17,t2,t25,t31,t4]
          ·linarith only[bad,hh2,hh7,t0,t10,t12,t14,t16,t17,t2,t30,t31]
          ·linarith only[bad,hh2,t0,t10,t12,t14,t17,t2,t24,t25,t30,t31,t7]
         ·linarith only[bad,hh9,t0,t10,t12,t13,t24,t29,t30,t31,t4,t7,t8,t9]
         ·linarith only[hh8,hh9,t12,t13,t2,t30,t31,t4]
        ·obtain t15|t15:=t15
         ·linarith only[bad,hh9,t0,t10,t12,t14,t15,t16,t24,t25,t31,t4,t7]
         ·linarith only[bad,hh7,hh9,t0,t10,t12,t14,t15,t16,t2,t29,t31]
    ·linarith only[bad,hh4,t1,t10,t16,t2,t24,t25,t31,t4,t7,t9]
private theorem uB78 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-4 /\ 0<=4-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 12
  ·obtain hh2|hh2:=lt_or_ge i 1
   ·linarith only[hh1,hh2,t1,t13,t18,t24,t28,t7,t8]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[bad,hh1,hh2,t10,t11,t16,t18,t23,t24,t28,t4,t7,t8]
    ·linarith only[bad,hh2,t10,t13,t23,t24,t25,t26,t28,t4,t7,t8,t9]
    ·linarith only[bad,hh1,hh2,t10,t11,t13,t23,t24,t28,t4,t7,t8,t9]
    ·obtain hh4|hh4:=lt_or_ge w 22
     ·linarith only[bad,hh2,hh4,t10,t11,t13,t2,t23,t24,t28,t4,t8,t9]
     ·linarith only[hh1,hh4,t1,t18,t2,t28,t7]
  ·obtain t23|t23|t23|t23:=t23
   ·linarith only[bad,t0,t10,t11,t16,t18,t2,t23,t24,t28,t4,t7,t8]
   ·linarith only[bad,hh1,t0,t10,t13,t18,t23,t24,t25,t4,t7,t8,t9]
   ·linarith only[bad,t0,t10,t11,t13,t2,t23,t24,t28,t4,t7,t8,t9]
   ·obtain t15|t15:=t15
    ·linarith only[bad,t0,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 6
     ·linarith only[hh1,hh4,t12,t4]
     ·obtain t27|t27:=t27
      ·linarith only[bad,hh1,hh4,t0,t10,t11,t12,t15,t16,t23,t27,t28,t7]
      ·linarith only[bad,hh4,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,t28]
 ·linarith only[bad,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uB74 (height:h=4) : ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB75 base cur height pos floor
 ·exact uB76 base cur height pos floor
 ·exact uB77 base cur height pos floor
 ·exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
