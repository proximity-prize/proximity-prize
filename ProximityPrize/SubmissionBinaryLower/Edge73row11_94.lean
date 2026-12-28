import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm : EdgeRate70 :=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8E (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-64 /\ 0<=64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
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
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t20,t23,t4,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t20,t21,t23,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8F (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-64 /\ 0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8G (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-64 /\ 0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t26,t27,t31]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t16,t17,t2,t26,t31]
    ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t10,t14,t17,t2,t25,t30,t31,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain t26|t26:=t26
      ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t26,t27,t31]
      ·linarith only[bad,floor,pos,t10,t16,t17,t2,t25,t26,t31,t4,t7]
     ·linarith only[t15,t17,t31]
     ·linarith only[bad,floor,t10,t15,t17,t2,t25,t27,t31,t4,t5,t7]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t15,t16,t27,t30]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh3,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain t26|t26:=t26
      ·obtain t17|t17|t17:=t17
       ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t16,t17,t26,t31,t4]
       ·linarith only[t15,t17,t31]
       ·linarith only[bad,floor,t10,t14,t15,t17,t2,t25,t27,t31,t4,t7]
      ·linarith only[bad,floor,pos,t10,t15,t16,t2,t25,t26,t31,t4,t7]
     ·linarith only[bad,hh3,pos,t0,t10,t12,t14,t15,t16,t30,t4]
  ·linarith only[bad,floor,pos,t10,t13,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,t10,t13,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8H (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-64 /\ 0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,pos,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,pos,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge k 167
  ·obtain hh4|hh4:=lt_or_ge i 1
   ·linarith only[bad,hh2,hh4,pos,t1,t10,t11,t13,t24,t28,t4,t7,t8,t9]
   ·obtain hh5|hh5:=lt_or_ge w 334
    ·linarith only[bad,hh4,hh5,pos,t10,t11,t13,t2,t24,t28,t4,t8,t9]
    ·linarith only[bad,hh5,pos,t1,t10,t11,t16,t18,t2,t24,t28,t4,t7,t8]
  ·obtain t15|t15:=t15
   ·linarith only[bad,floor,pos,t10,t11,t15,t16,t18,t2,t24,t28,t4,t7,t8]
   ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 90
    ·linarith only[hh2,hh5,t12,t13,t18,t24,t28,t4,t8]
    ·linarith only[bad,hh5,pos,t0,t10,t11,t12,t14,t15,t16,t28,t4]
 ·linarith only[bad,floor,t10,t11,t16,t18,t2,t24,t25,t26,t28,t4,t8,t9]
theorem uAuD (height:h=64) : uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8E base cur height pos floor
 ·exact uB8F base cur height pos floor
 ·exact uB8G base cur height pos floor
 ·exact uB8H base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94
section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo : EdgeRate70 :=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8f (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-32 /\ 0<=32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,pos,t10,t11,t13,t15,t2,t21,t23,t4,t6,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,floor,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
     ·linarith only[bad,floor,t0,t10,t11,t13,t16,t2,t20,t23,t4,t9]
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·linarith only[bad,floor,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
     ·linarith only[bad,floor,t0,t11,t13,t16,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t15,t16,t21,t22,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t15,t2,t21,t22,t7,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
  ·obtain t21|t21|t21:=t21
   ·linarith only[bad,floor,t0,t10,t11,t13,t15,t2,t21,t23,t4,t7,t9]
   ·obtain t20|t20|t20|t20:=t20
    ·linarith only[bad,floor,hh0,t0,t10,t12,t13,t14,t2,t20,t21,t23,t4,t9]
    ·linarith only[t20,t21,t23]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,t0,t10,t11,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[bad,floor,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t10,t11,t12,t13,t14,t16,t19,t20,t23,t9]
      ·linarith only[bad,floor,t0,t10,t11,t13,t16,t19,t2,t20,t23,t4,t9]
    ·obtain t19|t19|t19|t19:=t19
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,t0,t11,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[bad,floor,t0,t11,t13,t16,t19,t2,t20,t21,t23,t4,t9]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t4,t9]
      ·linarith only[t16,t19]
     ·obtain t16|t16:=t16
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,t16,t19,t20,t21,t23,t9]
      ·linarith only[bad,floor,t0,t11,t13,t16,t19,t2,t20,t21,t23,t4,t9]
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·linarith only[bad,hh0,pos,t0,t10,t12,t13,t16,t22,t5,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t16,t4]
      ·linarith only[bad,hh5,pos,t0,t10,t12,t13,t16,t2,t22,t9]
    ·linarith only[t21,t22,t23]
    ·linarith only[t21,t22,t23]
private theorem uB8g (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-32 /\ 0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,t10,t11,t13,t2,t24,t29,t4,t7,t9]
private theorem uB8h (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-32 /\ 0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·obtain t26|t26:=t26
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t26,t27,t31]
     ·linarith only[bad,pos,t0,t10,t14,t16,t17,t26,t27,t31,t4]
    ·linarith only[bad,floor,t0,t10,t16,t17,t2,t25,t26,t31,t4,t7]
   ·linarith only[t17,t30,t31]
   ·linarith only[bad,floor,t0,t10,t14,t17,t25,t30,t31,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain t17|t17|t17:=t17
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t25,t27,t31,t4]
    ·linarith only[bad,hh0,pos,t0,t10,t12,t16,t17,t27,t30,t31,t5]
    ·linarith only[bad,floor,t0,t10,t17,t25,t27,t30,t31,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain t26|t26:=t26
     ·obtain t17|t17|t17:=t17
      ·linarith only[bad,pos,t0,t10,t16,t17,t2,t26,t27,t31,t4]
      ·linarith only[t15,t17,t31]
      ·linarith only[bad,floor,t0,t10,t15,t17,t2,t25,t27,t31,t4,t7]
     ·linarith only[bad,floor,t10,t14,t15,t16,t2,t25,t26,t31,t4,t7]
    ·linarith only[bad,pos,t0,t10,t15,t16,t2,t27,t30,t31,t4]
  ·linarith only[bad,floor,t10,t13,t14,t2,t24,t25,t30,t31,t4,t7,t8,t9]
  ·linarith only[bad,floor,t10,t13,t14,t2,t25,t30,t31,t4,t7,t9]
private theorem uB8i (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-32 /\ 0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t7,t8]
 ·linarith only[bad,floor,t0,t10,t13,t18,t24,t25,t26,t28,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 90
  ·linarith only[bad,hh1,pos,t1,t10,t11,t13,t18,t24,t28,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh1,pos,t0,t10,t11,t16,t18,t24,t27,t28,t4,t7,t8]
   ·linarith only[bad,pos,t0,t10,t11,t13,t18,t2,t24,t27,t28,t4,t7,t9]
 ·linarith only[bad,floor,t0,t10,t11,t16,t18,t24,t25,t26,t28,t4,t8,t9]
theorem uAuF (height:h=32) : uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8f base cur height pos floor
 ·exact uB8g base cur height pos floor
 ·exact uB8h base cur height pos floor
 ·exact uB8i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
