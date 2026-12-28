import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm:EdgeRate70:=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem a7 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,am,t17,t18,t19,ao,ap,av⟩:=cur
 have aq:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain ap|ap|ap:=ap
   ·linarith only[bad,pos,aw,t11,t13,t15,t2,ap,aq,t4,t6,t7,t9]
   ·obtain ao|ao|ao|ao:=ao
    ·linarith only[bad,floor,hh0,t0,aw,t12,t13,t14,t2,ao,ap,aq,t4,t9]
    ·linarith only[ao,ap,aq]
    ·obtain am|am:=am
     ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,aq,t4,t9]
     ·linarith only[bad,floor,t0,aw,t11,t13,am,t2,ao,aq,t4,t9]
    ·obtain am|am:=am
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,aq,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,am,t2,ao,ap,aq,t4,t9]
   ·obtain av|av|av:=av
    ·obtain am|am:=am
     ·linarith only[bad,hh0,pos,t0,aw,t12,t13,am,av,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,am,t4]
      ·linarith only[bad,hh5,pos,t0,aw,t12,t13,t2,av,t9]
    ·linarith only[ap,av,aq]
    ·linarith only[ap,av,aq]
  ·obtain ap|ap|ap:=ap
   ·linarith only[bad,floor,t0,aw,t11,t13,t15,t2,ap,aq,t4,t7,t9]
   ·obtain ao|ao|ao|ao:=ao
    ·linarith only[bad,floor,hh0,t0,aw,t12,t13,t14,t2,ao,ap,aq,t4,t9]
    ·linarith only[ao,ap,aq]
    ·obtain am|am:=am
     ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,aq,t4,t9]
     ·linarith only[bad,floor,t0,aw,t11,t13,am,t2,ao,aq,t4,t9]
    ·obtain am|am:=am
     ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,aq,t4,t9]
     ·linarith only[bad,floor,t0,t11,t13,am,t2,ao,ap,aq,t4,t9]
   ·obtain av|av|av:=av
    ·obtain am|am:=am
     ·linarith only[bad,hh0,pos,t0,aw,t12,t13,am,av,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,am,t4]
      ·linarith only[bad,hh5,pos,t0,aw,t12,t13,t2,av,t9]
    ·linarith only[ap,av,aq]
    ·linarith only[ap,av,aq]
private theorem a8 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ao,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,am,t25,t26,t27,t28⟩:=cur
 have ap:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,ao,t11,t13,t2,am,ap,t4,t7,t9]
private theorem a9 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aq,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aw,am,t18,t19,t20,t21,t22,t23,aB,aA,ao,t27,t28,t29,av⟩:=cur
 have ap:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain av|av|av|av:=av
  ·obtain am|am|am:=am
   ·obtain ao|ao:=ao
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,aq,t12,aw,am,ao,t27,ap]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,t27,t4]
      ·linarith only[bad,hh5,pos,t0,aq,t12,aw,am,t2,ao,ap]
    ·linarith only[bad,floor,pos,aq,aw,am,t2,aA,ao,ap,t4,t7]
   ·linarith only[am,av,ap]
   ·linarith only[bad,floor,aq,t14,am,t2,aA,av,ap,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain t15|t15:=t15
    ·obtain am|am|am:=am
     ·obtain ao|ao:=ao
      ·linarith only[bad,hh0,pos,t0,aq,t12,aw,am,ao,t27,ap]
      ·linarith only[bad,floor,pos,aq,aw,am,t2,aA,ao,ap,t4,t7]
     ·linarith only[t15,am,ap]
     ·linarith only[bad,floor,aq,t15,am,t2,aA,t27,ap,t4,t5,t7]
    ·linarith only[bad,hh0,pos,t0,aq,t12,t15,aw,t27,av]
   ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 1
    ·linarith only[hh3,t12,t27,t4]
    ·obtain t15|t15:=t15
     ·obtain ao|ao:=ao
      ·obtain am|am|am:=am
       ·linarith only[bad,hh3,pos,t0,aq,t12,t14,aw,am,ao,ap,t4]
       ·linarith only[t15,am,ap]
       ·linarith only[bad,floor,aq,t14,t15,am,t2,aA,t27,ap,t4,t7]
      ·linarith only[bad,floor,pos,aq,t15,aw,t2,aA,ao,ap,t4,t7]
     ·linarith only[bad,hh3,pos,t0,aq,t12,t14,t15,aw,av,t4]
  ·linarith only[bad,floor,pos,aq,t13,t2,aB,aA,av,ap,t4,t7,t8,t9]
  ·linarith only[bad,floor,pos,aq,t13,t2,aA,av,ap,t4,t7,t9]
private theorem ab (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aq,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,av,t17,am,t19,t20,t21,t22,t23,ap,aw,aA,t27⟩:=cur
 have ao:0<=h-64/\0<=64-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear * - hn;omega
 obtain am|am|am|am:=am
 ·linarith only[bad,floor,pos,aq,t11,av,am,ap,aw,aA,ao,t4,t7,t8]
 ·linarith only[bad,floor,pos,aq,t13,am,ap,aw,aA,ao,t4,t7,t8,t9]
 ·obtain hh2|hh2:=lt_or_ge k 167
  ·obtain hh4|hh4:=lt_or_ge i 1
   ·linarith only[bad,hh2,hh4,pos,t1,aq,t11,t13,ap,ao,t4,t7,t8,t9]
   ·obtain hh5|hh5:=lt_or_ge w 334
    ·linarith only[bad,hh4,hh5,pos,aq,t11,t13,t2,ap,ao,t4,t8,t9]
    ·linarith only[bad,hh5,pos,t1,aq,t11,av,am,t2,ap,ao,t4,t7,t8]
  ·obtain t15|t15:=t15
   ·linarith only[bad,floor,pos,aq,t11,t15,av,am,t2,ap,ao,t4,t7,t8]
   ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 90
    ·linarith only[hh2,hh5,t12,t13,am,ap,ao,t4,t8]
    ·linarith only[bad,hh5,pos,t0,aq,t11,t12,t14,t15,av,ao,t4]
 ·linarith only[bad,floor,aq,t11,av,am,t2,ap,aw,aA,ao,t4,t8,t9]
theorem K8X (height:h=64):uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact a7 base cur height pos floor
 ·exact a8 base cur height pos floor
 ·exact a9 base cur height pos floor
 ·exact ab base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94
section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo:EdgeRate70:=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem ai (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aw,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,am,t17,t18,ao,ap,av,aA⟩:=cur
 have aq:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain t15|t15:=t15
  ·obtain av|av|av:=av
   ·linarith only[bad,pos,aw,t11,t13,t15,t2,av,aq,t4,t6,t7,t9]
   ·obtain ap|ap|ap|ap:=ap
    ·linarith only[bad,floor,hh0,t0,aw,t12,t13,t14,t2,ap,av,aq,t4,t9]
    ·linarith only[ap,av,aq]
    ·obtain am|am:=am
     ·obtain ao|ao|ao|ao:=ao
      ·linarith only[bad,floor,t0,aw,t11,t13,t14,am,ao,ap,aq,t4,t9]
      ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,ap,aq,t9]
      ·linarith only[bad,floor,hh0,aw,t11,t12,t13,t14,am,ao,ap,aq,t4,t9]
      ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,ap,aq,t9]
     ·linarith only[bad,floor,t0,aw,t11,t13,am,t2,ap,aq,t4,t9]
    ·obtain am|am:=am
     ·obtain ao|ao|ao|ao:=ao
      ·linarith only[bad,floor,t0,t11,t13,t14,am,ao,ap,av,aq,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,av,aq,t9]
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,am,ao,ap,av,aq,t4,t9]
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,av,aq,t9]
     ·linarith only[bad,floor,t0,t11,t13,am,t2,ap,av,aq,t4,t9]
   ·obtain aA|aA|aA:=aA
    ·obtain am|am:=am
     ·linarith only[bad,hh0,pos,t0,aw,t12,t13,t15,am,av,aA,t7,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,am,t4]
      ·linarith only[bad,hh5,pos,t0,aw,t12,t13,t15,t2,av,aA,t7,t9]
    ·linarith only[av,aA,aq]
    ·linarith only[av,aA,aq]
  ·obtain av|av|av:=av
   ·linarith only[bad,floor,t0,aw,t11,t13,t15,t2,av,aq,t4,t7,t9]
   ·obtain ap|ap|ap|ap:=ap
    ·linarith only[bad,floor,hh0,t0,aw,t12,t13,t14,t2,ap,av,aq,t4,t9]
    ·linarith only[ap,av,aq]
    ·obtain ao|ao|ao|ao:=ao
     ·obtain am|am:=am
      ·linarith only[bad,floor,t0,aw,t11,t13,t14,am,ao,ap,aq,t4,t9]
      ·linarith only[bad,floor,t0,aw,t11,t13,am,ao,t2,ap,aq,t4,t9]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,ap,aq,t9]
      ·linarith only[am,ao]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,aw,t11,t12,t13,t14,am,ao,ap,aq,t4,t9]
      ·linarith only[am,ao]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,t0,aw,t11,t12,t13,t14,am,ao,ap,aq,t9]
      ·linarith only[bad,floor,t0,aw,t11,t13,am,ao,t2,ap,aq,t4,t9]
    ·obtain ao|ao|ao|ao:=ao
     ·obtain am|am:=am
      ·linarith only[bad,floor,t0,t11,t13,t14,am,ao,ap,av,aq,t4,t9]
      ·linarith only[bad,floor,t0,t11,t13,am,ao,t2,ap,av,aq,t4,t9]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,av,aq,t9]
      ·linarith only[am,ao]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,t11,t12,t13,t14,am,ao,ap,av,aq,t4,t9]
      ·linarith only[am,ao]
     ·obtain am|am:=am
      ·linarith only[bad,floor,hh0,t0,t11,t12,t13,t14,am,ao,ap,av,aq,t9]
      ·linarith only[bad,floor,t0,t11,t13,am,ao,t2,ap,av,aq,t4,t9]
   ·obtain aA|aA|aA:=aA
    ·obtain am|am:=am
     ·linarith only[bad,hh0,pos,t0,aw,t12,t13,am,aA,t5,t9]
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·linarith only[hh5,t12,am,t4]
      ·linarith only[bad,hh5,pos,t0,aw,t12,t13,am,t2,aA,t9]
    ·linarith only[av,aA,aq]
    ·linarith only[av,aA,aq]
private theorem aj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ao,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,am,t25,t26,t27,t28⟩:=cur
 have ap:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 linarith only[bad,floor,t0,ao,t11,t13,t2,am,ap,t4,t7,t9]
private theorem ak (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,ap,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aA,am,t18,t19,t20,t21,t22,t23,aB,aw,av,t27,t28,t29,aq⟩:=cur
 have ao:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·linarith only[hh0,t12,t4,t5]
 ·obtain aq|aq|aq|aq:=aq
  ·obtain am|am|am:=am
   ·obtain av|av:=av
    ·obtain t27|t27:=t27
     ·linarith only[bad,hh0,pos,t0,ap,t12,aA,am,aw,av,t27,ao]
     ·linarith only[bad,pos,t0,ap,t14,aA,am,av,t27,ao,t4]
    ·linarith only[bad,floor,t0,ap,aA,am,t2,aw,av,ao,t4,t7]
   ·linarith only[am,aq,ao]
   ·linarith only[bad,floor,t0,ap,t14,am,aw,aq,ao,t4,t5,t7]
  ·obtain t27|t27:=t27
   ·obtain am|am|am:=am
    ·linarith only[bad,hh0,pos,t0,ap,t12,aA,am,aw,t27,ao,t4]
    ·linarith only[bad,hh0,pos,t0,ap,t12,aA,am,t27,aq,ao,t5]
    ·linarith only[bad,floor,t0,ap,am,aw,t27,aq,ao,t4,t5,t7]
   ·obtain t15|t15:=t15
    ·obtain av|av:=av
     ·obtain am|am|am:=am
      ·linarith only[bad,pos,t0,ap,aA,am,t2,av,t27,ao,t4]
      ·linarith only[t15,am,ao]
      ·linarith only[bad,floor,t0,ap,t15,am,t2,aw,t27,ao,t4,t7]
     ·linarith only[bad,floor,ap,t14,t15,aA,t2,aw,av,ao,t4,t7]
    ·linarith only[bad,pos,t0,ap,t15,aA,t2,t27,aq,ao,t4]
  ·linarith only[bad,floor,ap,t13,t14,t2,aB,aw,aq,ao,t4,t7,t8,t9]
  ·linarith only[bad,floor,ap,t13,t14,t2,aw,aq,ao,t4,t7,t9]
private theorem al (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,aq,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,aA,t17,am,t19,t20,t21,t22,t23,ap,av,aw,t27⟩:=cur
 have ao:0<=h-32/\0<=32-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<= -1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear * - hn;omega
 obtain am|am|am|am:=am
 ·linarith only[bad,floor,t0,aq,t11,aA,am,ap,av,aw,ao,t4,t7,t8]
 ·linarith only[bad,floor,t0,aq,t13,am,ap,av,aw,ao,t4,t7,t8,t9]
 ·obtain hh1|hh1:=lt_or_ge r 90
  ·linarith only[bad,hh1,pos,t1,aq,t11,t13,am,ap,ao,t4,t7,t8,t9]
  ·obtain t27|t27:=t27
   ·linarith only[bad,hh1,pos,t0,aq,t11,aA,am,ap,t27,ao,t4,t7,t8]
   ·linarith only[bad,pos,t0,aq,t11,t13,am,t2,ap,t27,ao,t4,t7,t9]
 ·linarith only[bad,floor,t0,aq,t11,aA,am,ap,av,aw,ao,t4,t8,t9]
theorem K8Y (height:h=32):uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact ai base cur height pos floor
 ·exact aj base cur height pos floor
 ·exact ak base cur height pos floor
 ·exact al base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
