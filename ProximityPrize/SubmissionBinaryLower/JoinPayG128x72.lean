import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsJoinPayG128x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpaygen71G128x308b0 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have o6:=h.cz;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j7,j8⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩
   ·linarith only[y8,o7,o9,o6,re,un,ez,ezr,erz,q3,q5,j8,q0]
   ·rcases step53 e (0) with q1|q1
    ·rcases step53 k (-1) with q7|q7
     ·linarith only[y8,h.q.he.1,y5,y6,o9,o6,g9,un,ezr,q3,q5,j8,q7]
     ·rcases h.vCases with q6|⟨q6,f1,f9,f7,g0,f8⟩
      ·linarith only[y8,h.q.hr,h.q.hs,o7,o6,g9,ut,q3,q5,j8,q1,q7,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[y8,h.q.hi,o7,o6,g9,q3,q5,j8,q4,q1,q6,f1,f8,vr]
    ·linarith only[y8,h.q.hi,o7,o6,g9,re,ut,ez,erz,q3,q5,j8,q1]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
  ·linarith only[y8,h.q.hL,h.q.he.1,y5,y6,o7,o6,un,ut,hmin,ezr,erz,q3,q5]
  ·linarith only[y8,h.q.hL,y5,y6,o7,o6,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith only[y8,h.q.hL,y5,y6,o7,o6,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith only[y8,h.q.hL,h.q.hi,o7,o9,o6,un,ut,hmin,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o6:=h.cz;have o7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j7⟩|⟨q3,q5,j7⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[y8,y9,h.q.hv.2,h.q.hK,o7,h.so,o6,un,ut,uv,hmin,hg,ie,q5,q0]
   ·linarith only[y8,y9,o0,h.q.ha,o7,h.so,o6,un,ut,av,hmin,hg,ie,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[y8,y9,h.q.hv.2,o7,h.so,o6,un,ut,uv,hmin,hg,ie,q3,q5,q0]
   ·linarith only[y8,y9,h.q.he.1,o0,o7,h.so,o6,un,ut,av,hmin,hg,ie,q3,q5,q0]
  ·rcases id hp with q0|⟨q0,q4⟩|q0
   ·linarith only[hmin,q3,q0]
   ·linarith only[y8,o0,o7,h.so,o6,un,ut,uv,cm,hmin,ie,her,q3,j7,q4]
   ·linarith only[y8,y9,o0,o7,o6,un,ut,uv,cm,hmin,ie,her,hw,j7,q0]
  ·linarith only[y8,y9,o0,o7,o6,un,ut,uv,cm,hmin,ie,her,hw,q3,j7]
  ·linarith only[y8,y9,o0,o7,o6,un,ut,uv,cm,hmin,ie,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.hc;have o0:=h.q.hi;have o6:=h.cz;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y8,o0,h.q.hv.1,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[y8,h.q.hv.2,o7,o9,o6,un,ut,uv,hmin,hg,ie,hs,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,o0,h.q.ha,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[y8,h.q.hv.2,o7,o9,o6,un,ut,uv,hmin,hg,ie,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,o0,h.q.ha,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax3,q0]
    ·linarith only[y8,h.q.he.2,o7,o9,o6,un,ut,uv,hmin,hg,ie,hs,lmu,wax0,wax3,q0]
   ·linarith only[y8,h.q.he.1,h.q.hv.1,o7,o9,o6,un,ut,hmin,ie,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o0,h.q.ha,o7,o9,o6,un,ut,av,cm,hmin,ie,hk,hL,lmu,q2,y,q0]
   ·linarith only[o0,o7,o9,o6,un,ut,uv,cm,hmin,ie,hs,rv,lmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y3:=h.q.he.1;have y5:=h.q.hv.1;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o2:=h.q.ha;have o6:=h.cz;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y5,h.q.hv.2,o2,h.b0,o9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[y5,h.q.hv.2,o2,h.b0,o9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[y8,y5,h.q.hv.2,o9,o6,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y8,y9,o0,y5,o7,o9,o6,un,ut,hmin,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[y8,o0,y5,o7,o9,o6,un,ut,hmin,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·linarith only[y8,y9,o0,y5,o7,o9,o6,un,ut,hmin,hg,ie,la,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
    ·linarith only[y8,o0,o7,o6,uv,hmin,ie,lm,high.eq,high.w2,high.w5,q2,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith only[y8,y3,o0,o7,o6,g9,ut,hmin,high.eq,high.w2,q2,wax0,wax1,wax2,q4,q1]
     ·linarith only[y8,o0,o7,o6,g9,hmin,ie,high.eq,high.w2,q2,wax0,wax1,wax2,q1,q9,j2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith only[y8,o0,o2,o7,o6,g9,ut,hmin,lm,high.eq,q2,wax0,wax1,wax2,q4,q1]
     ·linarith only[h.q.he.2,o0,high.w2,q8,q1,q9]
    ·linarith only[y8,o0,o7,o6,g9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q4,q8]
    ·linarith only[y8,o0,o7,o6,g9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q4,q8]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
     ·linarith only[y8,y9,o0,o7,o6,uv,hmin,ie,lm,high.eq,high.w2,high.w5,q2,wax0,y7,q0]
     ·linarith only[y8,y9,o0,o7,o6,g9,ut,hmin,ie,high.eq,high.w2,q2,wax0,y7,q4,q8]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith only[y8,y9,o0,o2,o7,o6,g9,ut,hmin,lm,high.eq,q2,wax0,y7,q4,q1]
      ·linarith only[h.q.he.2,o0,high.w2,q8,q1,q9]
     ·linarith only[y8,y9,o0,o7,o6,g9,ut,hmin,ie,lm,high.eq,q2,wax0,y7,q4,q8]
     ·linarith only[y8,y9,o0,o7,o6,g9,ut,hmin,ie,lm,high.eq,q2,wax0,y7,q4,q8]
    ·linarith only[y8,y9,o0,o7,o6,un,ut,uv,hmin,ie,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y9,y3,o2,o7,o9,o6,un,ut,av,hmin,ie,high.eq,high.w2,q2,j0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y9,y3,o2,o7,o9,o6,un,ut,av,cm,hmin,ie,high.eq,high.w2,q2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y9,y3,o0,o7,o9,o6,un,ut,hmin,ie,la,high.eq,high.w2,q2,j0,y]
theorem jpaygen71G128x308b1 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.pay.pole.1;have y8:=h.q.hc;have o0:=h.q.hi;have o1:=h.q.hr;have o6:=h.cz;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j7,j8⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩
   ·rcases step53 e (0) with q1|q1
    ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
     ·linarith only[y8,h.q.hv.1,o7,o9,o6,ez,ezr,q3,q5,j8,q0,q1,q7]
     ·rcases step53 k (-1) with q6|q6
      ·linarith only[y8,h.q.hv.1,h.q.hv.2,o1,o9,o6,ezr,q3,q5,j8,q1,q7,q6]
      ·rcases h.vCases with j9|⟨j9,g5,g6,g7,g3,g8⟩
       ·linarith only[y8,o1,o7,o6,uk,ezr,erz,q5,j8,q1,q7,q6,j9]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j9
        linarith only[q0,g3]
    ·linarith only[y8,o0,o7,o6,re,ez,ezr,erz,q3,q5,j8,q0,q1]
   ·rcases step53 e (0) with q1|q1
    ·rcases step53 k (-1) with q7|q7
     ·linarith only[y8,h.q.hv.1,h.q.hv.2,o1,o9,o6,ut,q3,q5,j8,q0,q1,q7]
     ·rcases h.vCases with q6|⟨q6,f1,f9,f7,g0,f8⟩
      ·linarith only[y8,o0,o1,o7,o6,ut,q3,q5,j8,q0,q1,q7,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[y8,o0,o7,o6,g9,q3,q5,j8,q4,q1,q6,f1,f8,vr]
    ·linarith only[y8,o0,o7,o6,re,ut,ez,erz,q3,q5,j8,q0,q1]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
   ·linarith only[y8,o7,o9,o6,g9,un,ez,ezr,erz,q3,q5,j8,q4,q8]
  ·linarith only[y8,h.q.hL,h.q.hv.2,o1,o7,o6,re,un,ut,hmin,ezr,erz,q3,q5]
  ·linarith only[y8,h.q.hL,h.q.he.1,o1,o7,o6,un,ut,hmin,ez,ezr,erz,q3,q5]
  ·linarith only[y8,h.q.hL,h.q.he.1,o1,o7,o6,un,ut,hmin,ez,ezr,erz,q3,q5]
  ·linarith only[y8,h.q.hL,o0,o7,o6,ut,uv,uk,hmin,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.q.hL;have o0:=h.q.hi;have o6:=h.cz;have o7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j7⟩|⟨q3,q5,j7⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,y9,h.q.hv.2,o7,h.so,o6,un,ut,uv,uk,hmin,hg,ie,q5,q0]
   ·linarith only[h.q.hc,y9,h.q.he.1,o0,o7,h.so,o6,un,ut,av,hmin,hg,ie,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,y9,h.q.hv.2,o7,h.so,o6,un,ut,uv,hmin,hg,ie,q3,q5,q0]
   ·linarith only[h.q.hc,y9,h.q.he.1,o0,o7,h.so,o6,un,ut,av,hmin,hg,ie,q3,q5,q0]
  ·rcases id hp with q0|⟨q0,q4⟩|q0
   ·linarith only[hmin,q3,q0]
   ·linarith only[o0,h.q.hv.2,o7,h.so,o6,ut,uv,cm,hmin,ie,gr,her,q3,j7,q4]
   ·linarith only[y9,o0,o7,o6,un,ut,uv,cm,hmin,ie,gr,her,hw,j7,q0]
  ·linarith only[y9,h.q.he.2,o0,o7,o6,ut,uv,cm,hmin,ie,gr,her,hw,q3,j7]
  ·linarith only[y9,o0,o7,o6,un,ut,uv,cm,hmin,ie,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.hc;have o6:=h.cz;have o7:=h.bi;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y8,h.q.ha,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,hs,lmu,wax0,wax1,q0]
    ·linarith only[y8,h.q.hv.2,h.b0,o7,o9,o6,ut,uv,hmin,hg,ie,hs,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,h.q.ha,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,hs,wax0,wax1,wax3,q0]
    ·linarith only[y8,h.q.hi,h.q.hv.2,o7,o9,o6,ut,uv,hmin,hg,ie,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,h.q.ha,o7,o9,o6,un,ut,av,hmin,hg,ie,hk,hs,lmu,wax0,wax3,q0]
    ·linarith only[y8,h.q.hi,h.q.hv.2,o7,o9,o6,ut,uv,hmin,hg,ie,hs,lmu,wax0,wax3,q0]
   ·linarith only[y8,h.q.he.1,h.q.hi,o7,o9,o6,ut,ur,hmin,ie,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.ha,o7,o9,o6,un,ut,av,cm,hmin,ie,hk,hs,hL,lmu,q2,y,q0]
   ·linarith only[h.q.hi,o7,o9,o6,ut,uv,ur,cm,hmin,ie,hs,rv,lmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.1;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o6:=h.cz;have o7:=h.bi;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,o8,o9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,o8,o9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[y8,h.q.he.2,h.q.hv.1,o9,o6,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y8,y9,y3,o8,o7,o9,o6,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1]
   ·linarith only[y8,y3,o8,o7,o9,o6,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1,wax3]
   ·linarith only[y8,y9,y3,o8,o7,o9,o6,un,ut,av,hmin,hg,ie,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith only[y8,y3,o7,o6,av,hmin,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q1]
     ·linarith only[q0,j5]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith only[y8,y3,o0,o7,o6,ut,hmin,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q4,q1]
     ·linarith only[y8,o0,o7,o6,h.pay.pole.1,hmin,ie,high.eq,high.w2,q2,wax0,wax1,wax2,q1,q9,j2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith only[y8,o0,h.q.ha,o7,o6,ut,hmin,lm,high.eq,q2,wax0,wax1,wax2,q0,q4,q1]
     ·linarith only[h.q.he.2,o0,high.w2,q8,q1,q9]
    ·linarith only[y8,o0,o7,o6,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q4,q8]
    ·linarith only[y8,o0,o7,o6,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q4,q8]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith only[y8,y9,y3,o7,o6,av,hmin,ie,lm,high.eq,high.w2,q2,wax0,y7,q0,q1]
      ·linarith only[q0,j5]
     ·linarith only[y8,y9,o0,o7,o6,ut,hmin,ie,high.eq,high.w2,q2,wax0,y7,q0,q4,q8]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith only[y8,y9,o0,h.q.ha,o7,o6,ut,hmin,lm,high.eq,q2,wax0,y7,q0,q4,q1]
      ·linarith only[h.q.he.2,o0,high.w2,q8,q1,q9]
     ·linarith only[y8,y9,o0,o7,o6,ut,hmin,ie,lm,high.eq,q2,wax0,y7,q0,q4,q8]
     ·linarith only[y8,y9,o0,o7,o6,ut,hmin,ie,lm,high.eq,q2,wax0,y7,q0,q4,q8]
    ·linarith only[y8,y9,o0,o7,o6,ut,uv,hmin,ie,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,q4⟩|q0
   ·linarith only[y9,y3,o8,o7,o9,o6,un,ut,av,hmin,ie,high.eq,q2,j0,y,q0]
   ·linarith only[y3,o8,o7,o9,o6,un,ut,av,hmin,ie,high.eq,q2,j0,y,q0,q4]
   ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
    ·linarith only[y9,y3,o7,o6,ut,av,hmin,ie,lm,high.eq,high.w2,q2,j0,y,q0,q1]
    ·linarith only[y9,o0,o7,o6,h.pay.pole.1,hmin,ie,high.eq,high.w2,q2,j0,y,q0,q1,q9,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q4,q8⟩|q0
   ·linarith only[y9,y3,o8,o7,o9,o6,un,ut,av,cm,hmin,ie,high.eq,q2,y,q0]
   ·linarith only[y3,o0,o7,o9,o6,ut,av,cm,hmin,ie,lm,high.w2,q2,y,q0,q4]
   ·linarith only[y9,o8,o7,o6,ut,uv,cm,hmin,ie,lm,high.eq,high.w2,high.w5,q2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y9,y3,o7,o9,o6,un,ut,av,hmin,ie,lm,high.eq,high.w2,q2,j0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayG128x72
section ProofsScoreGRange70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem quota70g158h128mid:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j7,j8⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,q3,q5,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j7⟩|⟨q3,q5,j7⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (70) with q7|q7
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,q3,q5,q0,q7]
     ·rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,q3,q5,q7,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,q3,q5,q0,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,q3,q5,q0,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,q3,q5,q0,q6,f1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,ie,q3,q5,q0,q1]
  ·rcases id hp with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.cz,un,ut,cm,hg,ie,ef,gr,her,q3,j7,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,j7,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q3,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,hs,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hs,hL,lmu,q2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,yn,cm,ie,hs,rv,lmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.highCash64 high with ⟨q1,q9⟩|q1|⟨q1,q9,j6,j4⟩|⟨q1,q9,j6,j4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,ie,high.eq,q2,wax0,wax1,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,q2,wax0,wax1,q0,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q9,q7]
      ·rcases step53 r (116) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,q9,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,q2,wax0,wax1,q9,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·rcases step53 a (0) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,q2,wax0,wax2,q0,q1,q7]
      ·rcases step53 k (83) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,q2,wax0,wax2,q0,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,q2,wax0,wax2,q1,q7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,q1,q9,j2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,wax0,wax1,wax2,q1]
     ·rcases h.vCases with q7|⟨q7,j3,f0,f3,f5,g1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,wax0,wax1,wax2,q4,q1,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q2,wax0,wax1,wax2,q1,q7,j3,g1]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q4,q7]
      ·rcases step53 k (106) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,wax0,wax1,wax2,q7,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q4,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q4,q7]
      ·rcases step53 k (106) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,wax0,wax1,wax2,q7,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q4,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,q2,wax0,y7,q0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,wax0,y7,q1]
      ·rcases h.vCases with q7|⟨q7,j3,f0,f3,f5,g1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,wax0,y7,q4,q1,q7]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q2,wax0,y7,q1,q7,j3,g1]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,y7,q4,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q4,q7]
       ·rcases step53 k (138) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,wax0,y7,q7,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,eq7,y7,q4,q1,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q4,q7]
       ·rcases step53 k (138) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,q2,wax0,y7,q7,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,eq7,y7,q4,q1,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,q2,j0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,q2,j0,y,q0,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,q2,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q4,q8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,q2,j0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,q2,j0,y,q0,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,q2,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,high.w2,q2,j0,y]
theorem quota70g158h128strong:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j7,j8⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,q3,q5,j7,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j7⟩|⟨q3,q5,j7⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (70) with q7|q7
     ·rcases h.vCases with q6|⟨q6,f1,f9,f7,g0,f8⟩
      ·rcases step53 k (57) with j9|j9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q3,q5,q0,q1,j9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,cm,hg,q3,q5,q0,q1,q6,j9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,q3,q0,q7,f1,f7]
     ·rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
      ·rcases step53 k (59) with j9|j9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,q3,q5,q1,q7,q6,j9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ie,q3,q5,q1,q7,q6,j9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,q3,q5,q0,q1]
  ·rcases id hp with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q3,j7,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j7,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q8,j1,f2,g2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hs,q2,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hs,q2,wax0,wax1,wax2,q0,g2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hk,hL,hX,lmu,q2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hs,rv,lmu,xmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (116) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·rcases splitGap53 h.q.hp (by decide) (57) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,q2,wax0,wax1,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,q0,q9,j4]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,q2,wax0,wax1,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,q2,wax0,wax1,q0,q1,q9,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,q2,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q2,wax0,wax1,wax2,q1,q9,j2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q4,q1,q9]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,q2,wax0,y7,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,q2,wax0,y7,q8]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,y7,q4,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,y7,q4,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,y7,q4,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0,q4]
   ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
    ·rcases h.mains60 high with ⟨q7,j3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3,f5⟩|⟨q7,j3,f0,f3,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,q2,j0,y,q0,q1,q7]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
      ·rcases step53 k (181) with j9|j9
       ·rcases step53 r (170) with f4|f4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,q2,j3,f4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,j0,y,q0,q1,f0,q6,j9,f4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,j0,y,q1,f0,q6,j9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,j0,y,q0,q1,j3,q6]
     ·rcases step53 k (181) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q0,q1,j3,q6]
      ·rcases step53 p (192) with j9|j9
       ·rcases step53 w (341) with f4|f4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,q2,q0,q1,f0,f3,q6,j9,f4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q1,q6,f4]
       ·rcases step53 r (170) with f4|f4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q2,j3,f4]
        ·rcases step53 w (341) with f6|f6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,q2,j0,y,q0,q1,f4,f6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q1,q6,f6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q0,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q0,q1,j3]
    ·rcases h.mains60 high with ⟨q7,j3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3,f5⟩|⟨q7,j3,f0,f3,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j5,q7]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q2,q1,q9,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q2,j0,y,q0,q1,q9,j2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q1,q9,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,q9,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,q9,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q4,q8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0]
   ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,q2,j0,y,q0,q4,q8,q1]
    ·rcases splitGap53 h.q.hp (by decide) (128) with q7|q7
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q2,q1,q9,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q2,j0,y,q0,q4,q8,q1,q9,j2,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q2,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,la,high.eq,high.w2,q2,j0,y]
theorem quota70g158h128top:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j7,j8⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,q3,q5,j7,j8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j7⟩|⟨q3,q5,j7⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (70) with q7|q7
     ·rcases h.vCases with q6|⟨q6,f1,f9,f7,g0,f8⟩
      ·rcases step53 k (57) with j9|j9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q3,q5,q0,q1,j9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,cm,hg,q3,q5,q0,q1,q6,j9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,q3,q0,q7,f1,f7]
     ·rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
      ·rcases step53 k (59) with j9|j9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,q3,q5,q1,q7,q6,j9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,q3,q5,q1,q7,q6,j9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,q3,q5,q0,q1,q6,f1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,q3,q5,q0,q1]
  ·rcases id hp with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,q3,j7,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j7,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q8,j1,f2,g2⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,q2,wax0,wax1,wax2,q0,q1]
     ·rcases step53 k (0) with q7|q7
      ·rcases step53 b (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hk,q2,wax0,wax1,wax2,q1,q7,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,re,un,ut,hk,q2,wax0,wax1,wax2,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,q2,wax0,wax1,wax2,q0,q1,q7]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·rcases step53 k (2) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hk,q0,j1,q1,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hk,q2,wax0,wax1,wax2,q0,g2,q1,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hk,hL,hX,lmu,q2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hs,rv,lmu,xmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (116) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·rcases splitGap53 h.q.hp (by decide) (57) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,q2,wax0,wax1,q0,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,q0,q9,j4]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,q2,wax0,wax1,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,q2,wax0,wax1,q0,q1,q9,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,q2,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q2,wax0,wax1,wax2,q1,q9,j2]
    ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,wax1,wax2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q4,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q4,q8]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1⟩|⟨q0,q4,q8,j1,f2⟩|⟨q0,q4,q8,j1,f2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,q2,wax0,y7,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,q2,wax0,y7,q8]
     ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,wax0,y7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,y7,q4,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q2,wax0,y7,q4,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0,q4]
   ·rcases h.vCases with q1|⟨q1,q9,j6,j4,j5,j2⟩
    ·rcases h.mains60 high with ⟨q7,j3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3,f5⟩|⟨q7,j3,f0,f3,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,q2,j0,y,q0,q1,q7]
     ·rcases step53 k (181) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q0,q1,f0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q2,j0,y,q1,f0,q6]
     ·rcases step53 k (181) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q2,q0,q1,j3,q6]
      ·rcases step53 p (192) with j9|j9
       ·rcases step53 w (341) with f4|f4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,q2,q0,q1,f0,f3,q6,j9,f4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q1,q6,f4]
       ·rcases step53 r (170) with f4|f4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q2,j3,f4]
        ·rcases step53 w (341) with f6|f6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,q2,j0,y,q0,q1,f4,f6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q1,q6,f6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q0,q1,j3,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q2,j0,y,q0,q1,j3,f0]
    ·rcases h.mains60 high with ⟨q7,j3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3⟩|⟨q7,j3,f0,f3,f5⟩|⟨q7,j3,f0,f3,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j5,q7]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q2,q1,q9,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q2,j0,y,q0,q1,q9,j2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q1,q9,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,q9,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,q9,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q4,q8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q2,j0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,la,high.eq,high.w2,q2,j0,y,q0,q4,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q2,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,la,high.eq,high.w2,q2,j0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsScoreGRange70
