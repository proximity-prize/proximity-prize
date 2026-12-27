import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF1024L70x1521x1:Rules53 .f 1024 ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[w3,w6,m3,h.so,m2,t7,t4,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,h.pay.floor,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩
    ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,av,ezr,erz,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,m1,t4,un,ez,ezr,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,ut,ezr,erz,t0,y0,q7]
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,m1,t4,un,ez,ezr,erz,t0,y0,q7]
    ·linarith only[w3,w4,w9,w0,w7,m3,m2,re,ut,ez,erz,t0,y0,q1,j2,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,t0,y0,q1,j0]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,t0,y0,q1,q2]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q0,q7]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·exfalso;linarith only[w0,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
      ·linarith only[w3,w4,w9,t9,m3,h.so,m2,t7,ut,ez,kwz,y0,q0,q1,q4]
      ·linarith only[w3,w4,w9,t9,w6,m3,h.so,m2,t7,ut,y0,q0,q1,q2,q4]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
      ·exfalso;linarith only[w0,ez,kwz,tf,q4]
      ·linarith only[w3,w4,w9,t9,w6,h.q.hK,m3,m2,t7,kwz,y0,q0,q1,q2,q4]
     ·rcases h.cash67 with q4|⟨q4,f1⟩
      ·exfalso;linarith only[q1,q4]
      ·linarith only[w3,w4,w9,t9,w6,m3,m2,uk,kwz,tf,y0,q0,q1,q2,j9,f1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[w3,w4,w9,w1,m3,m2,t7,t4,kz,kwz,tf,y0,q0,f0,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w4:=h.q.hL;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j4⟩|⟨j6,j4⟩
  ·rcases hf with q0|q0
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases more (by omega) with q2|q2
     ·linarith only[w4,w9,t9,h.q.hi,h.bi,h.so,h.cz,t7,t4,un,uv,av,cm,hg,j4,q0,q2]
     ·linarith only[w4,w9,t9,h.q.hv.2,h.bi,h.so,h.cz,t7,t4,ut,uv,cm,hg,j6,j4,q2]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases more (by omega) with q4|q4
      ·linarith only[w4,w9,t9,h.q.hi,h.q.ha,h.bi,h.so,h.cz,t7,av,cm,hg,j4,q0,q1,q5,q4]
      ·linarith only[w4,w9,t9,h.q.hv.1,h.q.hv.2,h.so,h.cz,t7,um,av,cm,hg,j6,j4,q1,j0,q4]
   ·rcases more (by omega) with q1|q1
    ·linarith only[w4,w9,t9,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,t7,t4,av,cm,hg,j6,j4,q1]
    ·linarith only[w4,w9,t9,h.q.hv.2,h.bi,h.so,h.cz,t7,t4,ut,uv,cm,hg,j6,j4,q1]
  ·linarith only[w4,w9,t9,h.q.hi,h.bi,h.so,h.cz,t7,t4,un,uv,cm,gr,her,j6,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[w3,t9,w1,m3,m5,m2,t7,t4,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t9,w1,m3,m5,m2,t7,t4,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t9,w1,m3,m5,m2,t7,t4,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[w3,w6,m3,m5,m2,t7,re,ut,ue,hk,q3,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
      ·linarith only[w3,t9,w0,m3,m5,m2,t7,t4,re,hk,q3,wax0,wax1,wax2,q1,q2]
      ·linarith only[w3,t9,w1,m3,m2,t7,uk,ur,hk,q3,wax0,wax1,wax2,q0,q2,j0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t9,vr,q1]
     ·linarith only[w3,t9,w6,m3,m5,m2,t7,t4,hk,q3,wax0,wax1,wax2,q0,f0,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t9,w6,h.q.ha,m3,m5,m2,t7,t4,un,av,ue,cm,hs,lmu,xmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t9,m3,m5,m2,t7,t4,ut,uv,cm,ie,hk,lmu,xmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[t9,w6,m3,m5,m2,t7,t4,ut,ue,hk,rv,xmu,q3,y,q1,q5,j0]
     ·rcases h.vCases with q4|⟨q4,f1,g5,g7,y9,y1⟩
      ·rcases step53 w (0) with q9|q9
       ·linarith only[w6,m3,m5,m2,t7,re,ut,ue,hk,xmu,y,q1,q5,q2,j0,q4,q9]
       ·rcases h.uCases with j3|⟨j3,g8,o0,o1,y2⟩
        ·linarith only[t9,w0,m3,m5,m2,t7,t4,re,hk,xmu,y,q1,q5,q2,j0,q9,j3]
        ·linarith only[t9,w1,m3,m2,t7,uk,ur,hk,xmu,y,q1,q5,q2,j0,q4,j3,g8]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exfalso;linarith only[t9,vr,q9]
       ·linarith only[t9,w6,m3,m5,m2,t7,t4,hk,xmu,y,q1,q5,q2,j0,q4,y1,q9]
     ·linarith only[t9,w6,m3,m5,m2,t7,t4,ut,ue,cm,hk,rv,xmu,y,q1,q5,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,t9,w0,h.b0,m2,t7,t4,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
    ·linarith only[w3,w4,w9,t9,w0,h.b0,m2,t7,t4,un,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[w3,w4,w9,t9,w6,h.so,m2,t7,t4,ut,av,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[w3,t9,w6,w0,h.b0,m2,t7,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[w3,w4,t9,w6,w0,h.b0,m2,t7,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8,j8⟩|⟨q0,q6,j1,q8,j8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,w9,t9,w6,m3,m2,uv,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,q5]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·exfalso;linarith only[t9,w0,w1,h.q.ha,hg,lm,q1]
     ·rcases h.vCases with q2|⟨q2,j0,j9,f6,f3,g9⟩
      ·rcases step53 a (0) with q4|q4
       ·linarith only[w3,w9,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q8,q1,q2,q4]
       ·linarith only[w3,w9,t9,m3,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,q6,j1,q8,q2,q4]
      ·linarith only[w3,w9,t9,w1,m3,m2,t4,high.eq,high.w2,q3,wax0,wax1,wax2,q8,q2,j0,g9]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (853) with q4|q4
       ·exfalso;linarith only[t9,lm,high.eq,q3,wax0,q6,q1,q4]
       ·linarith only[w3,w9,t9,w6,h.q.ha,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,q8,q1,q2,q4]
      ·exfalso;linarith only[t9,m3,q6,q1,q2]
     ·exfalso;linarith only[t9,w6,high.w2,j1,q1,q5]
    ·linarith only[w3,w9,t9,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
    ·linarith only[w3,w9,t9,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,h.pay.floor,av,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,h.pay.floor,av,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m3,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m3,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m3,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF128L70x1389x0:Rules53 .f 128 ⟨20314805,30000,-71014182,2570308,50143562,-52706849,-3378860,0,6101705,161207508,2921775,19141498,-29212719,10000,1886313,3001562,422359⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩
   ·linarith only[w3,m3,m5,m2,t7,re,un,ez,ezr,erz,t0,l0,x0,y0,q0]
   ·rcases step53 r (0) with q1|q1
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[w3,w0,w7,m5,m2,t7,re,ut,ez,t0,l0,x0,y0,q0,q2]
     ·linarith only[w3,w6,m3,m2,t7,t4,re,un,ezr,t0,l0,x0,y0,q1,q2]
    ·linarith only[w3,h.q.he.2,m3,m2,t7,t4,un,ez,ezr,erz,t0,l0,x0,y0,q1]
   ·linarith only[w3,w6,m3,m2,t7,t4,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith only[w3,w6,m3,m2,t7,t4,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith only[w3,w6,m3,m2,t7,t4,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith only[w3,m3,m5,m2,t7,ut,ez,erz,t0,l0,x0,y0,q0,q6,j1,q8]
   ·linarith only[w3,w0,m3,m5,m2,t7,ut,ez,t0,l0,x0,y0,q0,q6,j1,q8]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[t8,w0,w1,h.b0,m5,az,hz.hw,t0,q0]
   ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,t6,av,ez,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩
    ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,um,ezr,erz,az,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,t0,y0,q0,q1,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,w4,w9,t8,w1,w7,m3,m2,t4,un,ezr,t0,y0,j2,q7,q2]
     ·rcases step53 r (21) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,ut,hz.hw,t0,y0,q1,q2,q9]
       ·exfalso;linarith only[t8,q4,q9]
      ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,t6,ut,erz,t0,y0,q1,q2,q4]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,re,ut,t0,y0,q1,q2,j0]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,ut,az,hz.hw,t0,y0,q1,j2,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ezr,hz.hw,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ezr,hz.hw,t0,y0,q1,q2]
    ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,t0,y0,q0,q1,q7]
    ·linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ez,az,hz.hw,t0,y0,q1,j2,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,ut,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,t0,y0,q1,q2,j0]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,ut,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,t0,y0,q1,q2,j0]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exfalso;linarith only[w0,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
      ·linarith only[w3,w4,w9,h.q.he.2,m3,m5,m2,t7,ut,ez,kwz,y0,q0,q1,q4]
      ·rcases h.zeros60 with ⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2,f8,g3⟩|⟨q9,f2,f8,g3⟩|⟨q9,f2,f8,g3⟩|⟨q9,f2,f8,g3⟩|⟨q9,f2,f8,g3⟩
       ·exfalso;linarith only[q1,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
        ·rcases step53 w (0) with j5|j5
         ·linarith only[w3,w4,w9,w6,m3,m2,t7,ut,kwz,y0,q0,q1,q2,q4,j5]
         ·linarith only[w3,w4,w9,w0,m5,m2,t7,ut,ay,ez,tf,y0,q1,q2,f2,j3,j5]
        ·rcases step53 w (0) with j5|j5
         ·linarith only[w3,w4,w9,w6,h.q.hK,m3,m2,t7,ut,y0,q0,q1,q2,q4,j5]
         ·linarith only[w3,w4,w9,w0,h.q.hK,h.b0,m5,m2,t7,ut,ez,tf,y0,q1,j5]
       ·linarith only[w3,w4,w9,w0,m3,m5,m2,t7,t6,ut,ez,tf,y0,q1,f2,f8]
       ·linarith only[w3,w4,w9,t8,w0,m3,m5,m2,ut,ez,tf,y0,q1,f2,f8,g3]
       ·linarith only[w3,w4,w9,w0,m3,m5,m2,t7,t6,ut,ez,tf,y0,q1,f2,f8]
       ·linarith only[w3,w4,w9,w0,w1,m3,m5,m2,ut,ez,tf,y0,q1,f2,f8,g3]
       ·linarith only[w3,w4,w9,w0,w1,m3,m5,m2,ut,ez,tf,y0,q1,f2,f8,g3]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
      ·exfalso;linarith only[w0,ez,kwz,tf,q4]
      ·linarith only[w3,w4,w9,h.q.he.2,m3,m5,m2,t7,ez,kwz,y0,q0,q1,q2,q4]
     ·rcases h.cash67 with q4|⟨q4,f1⟩
      ·exfalso;linarith only[q1,q4]
      ·linarith only[w3,w4,w9,m3,m2,t7,uk,ez,az,tf,y0,q0,q1,q2,j9,f1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,q5⟩
    ·linarith only[w3,w4,w9,w6,m3,m2,t7,t4,tf,y0,q0,q8,f0,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (16) with q2|q2
     ·exfalso;linarith only[tf,q0,ve,q5,q2]
     ·linarith only[w3,w4,w9,w1,m3,m2,t7,t4,kz,y0,q0,f0,ve,q5,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j4⟩|⟨j6,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,j4,q0,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,j6,j4,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,j6,j4,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,hw,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[w3,t8,w6,m3,m5,m2,t7,um,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t8,w6,m3,m5,m2,t7,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w0,h.q.ha,m3,m5,m2,t7,t4,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t8,w6,m3,m5,m2,t7,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[w3,t8,w6,w7,m3,m5,m2,t7,t4,ur,ie,hs,q3,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t8,w0,w7,h.q.ha,m3,m5,m2,t7,t4,av,cm,ie,hs,lmu,xmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t8,w6,m3,m5,m2,t7,ut,uv,cm,ie,hs,lmu,xmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[t8,w6,w7,m3,m5,m2,t7,t4,ur,ie,hs,xmu,q3,y,q1,q5,j0]
     ·linarith only[t8,w6,w7,m3,m5,m2,t7,t4,ur,ie,hs,xmu,y,q1,q5,q2,j0]
     ·linarith only[t8,w6,w7,m3,m5,m2,t7,t4,ur,cm,ie,hs,xmu,y,q0,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,h.q.hv.2,w8,h.b0,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,h.q.hv.2,w8,h.b0,m5,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,w0,w8,h.b0,m5,m2,t7,t4,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[w3,w4,w9,t8,w0,w8,m3,m5,m2,t7,t4,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[w3,t8,w0,w8,m3,m5,m2,t7,t4,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[w3,w4,t8,w0,w8,m3,m5,m2,t7,t4,av,hg,ie,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8,j8⟩|⟨q0,q6,j1,q8,j8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,w9,t8,w6,m3,m2,av,ie,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q0,q5]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·linarith only[w3,w9,w0,w8,m3,m2,ut,ie,high.eq,q3,wax0,wax1,wax2,q0,j1,q8,q1]
     ·linarith only[w3,w9,t8,w6,m3,m2,ut,ie,high.eq,q3,wax0,wax1,wax2,q0,q6,q8,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·linarith only[w3,w9,t9,m3,m2,ut,lm,high.eq,high.w5,q3,wax0,wax1,wax2,q0,q6,q8,q1]
     ·exfalso;linarith only[t9,w6,high.w2,j1,q1,q5]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8,j8⟩|⟨q0,q6,j1,q8,j8⟩
     ·linarith only[w3,w4,w9,t9,w0,m3,m2,h.pay.floor,av,ie,lm,high.eq,high.w2,q3,wax0,y7,q6]
     ·linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,high.eq,high.w2,q3,wax0,y7,q0,q6,q8]
     ·linarith only[w3,w4,w9,t9,m3,m2,ut,ie,lm,high.eq,high.w5,q3,wax0,y7,q0,q6,q8]
     ·linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,y7,q0,q6,q8]
     ·linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,y7,q0,q6,q8]
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,w6,w8,m3,m5,m2,t7,t4,av,ie,lm,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,w6,w8,m3,m5,m2,t7,t4,av,ie,lm,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,m3,m2,t7,t4,un,av,ie,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF2048L70x1529x1:Rules53 .f 2048 ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by have :=splitMultiple53 hb0 (by omega) (-1);omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[w3,w6,m3,h.so,m2,t7,t4,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[h.q.he.1,w0,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q0]
   ·linarith only[w3,w4,w9,w0,m3,m2,h.pay.floor,un,av,hmin,ez,ezr,erz,hz.hw,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩
    ·linarith only[w3,w4,w9,w0,m3,m2,un,av,hmin,ez,ezr,erz,hz.hw,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,hmin,ez,ezr,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,w0,h.q.hv.2,h.q.hr,m3,m2,m1,re,ut,hmin,erz,t0,y0,q1,q7]
    ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,hmin,ezr,erz,t0,y0,q7]
    ·linarith only[w3,w4,w9,w0,h.q.hr,m3,m2,re,ut,hmin,ez,erz,t0,y0,q1,j2,q7]
    ·rcases step53 k (579) with q2|q2
     ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,hmin,ez,ezr,t0,y0,q7,q2]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q4|q4
      ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,y0,q0,q7,q2,q4]
      ·rcases step53 k (584) with q9|q9
       ·rcases step53 p (8209) with j3|j3
        ·rcases step53 e (0) with j5|j5
         ·linarith only[w3,w4,w9,h.q.hv.2,m3,m2,m1,t4,un,uv,ezr,t0,y0,q7,q4,q9,j5]
         ·linarith only[w3,w4,w9,w0,m3,m2,m1,ut,ez,t0,y0,q1,q7,q4,q9,j3,j5]
        ·rcases splitMultiple53 h.hd (by decide) (129) with j5|j5
         ·rcases step53 k (583) with f4|f4
          ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q7,q4,f4]
          ·rcases step53 w (-67) with f5|f5
           ·linarith only[w3,w4,w9,w6,w0,m3,m2,m1,t4,un,ezr,y0,q7,q9,j3,j5,f5]
           ·linarith only[w3,w4,w9,w6,m3,m2,m1,t4,ut,ez,ezr,y0,q7,j3,j5,f4,f5]
         ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q7,q9,j5]
       ·rcases splitMultiple53 hwke (by decide) (258) with j3|j3
        ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,t4,un,ezr,t0,y0,q0,q7,q9,j3]
        ·rcases splitMultiple53 h4 (by decide) (129) with j5|j5
         ·linarith only[w3,w4,w9,w6,m3,m2,t4,un,ez,ezr,t0,y0,q0,q7,q9,j3,j5]
         ·rcases step53 k (588) with f4|f4
          ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q7,j5,f4]
          ·rcases splitMultiple53 h.hd (by decide) (130) with f5|f5
           ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,y0,q0,q7,f4,f5]
           ·rcases step53 k (593) with f7|f7
            ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q7,f5,f7]
            ·rcases splitMultiple53 h.hd (by decide) (131) with g0|g0
             ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,y0,q0,q7,f7,g0]
             ·rcases step53 k (597) with f9|f9
              ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q7,g0,f9]
              ·rcases splitMultiple53 h.hd (by decide) (132) with g1|g1
               ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,y0,q0,q7,f9,g1]
               ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q0,q7,g1]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,hmin,ez,ezr,t0,y0,q0,q7]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with q2|q2
     ·exfalso;linarith only[w0,ez,kwz,q2]
     ·linarith only[w3,w4,w9,t9,w6,m3,h.so,m2,t7,ut,hmin,tf,y0,q0,q1,q2]
    ·linarith only[w3,w4,w9,t9,m3,m2,t7,av,uk,hmin,ez,kwz,tf,y0,q0,q1,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[w3,w4,w9,w6,m3,m2,t7,t4,hmin,kz,kwz,tf,y0,q0,f0,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w3:=h.q.hc;have w4:=h.q.hL;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j4⟩|⟨j6,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with imp|imp
    ·linarith only[w3,w4,w9,t9,h.so,h.cz,t7,h.pay.pole.1,hmin,hg,q0,imp,j4,h.q.ha,h.b0,t6,ut,av]
    ·linarith only[w3,w4,w9,t9,h.bi,h.so,h.cz,t7,uv,hmin,hg,imp,j6,j4,h.q.hv.2,t6,ut,av]
   ·rcases more (by omega) with imp|imp
    ·linarith only[w3,w4,w9,t9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,ut,av,hmin,hg,j4,imp,j6,t6]
    ·linarith only[w3,w4,w9,t9,h.so,h.cz,t7,ut,av,hmin,hg,j4,imp,j6,h.q.hv.2,t6,um,uv]
  ·linarith only[w3,w4,w9,t9,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,t7,ut,uv,cm,hmin,her,j6,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[w3,t9,w6,m3,m5,m2,t7,t4,un,uv,hmin,hg,hk,hL,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q0]
    ·linarith only[w3,t9,w6,h.q.hv.2,m3,m5,m2,t7,t4,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[w3,t9,w6,m3,m5,m2,t7,t4,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[w3,w6,m3,m5,m2,t7,re,ut,ue,hmin,hk,q3,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
      ·linarith only[w3,t9,w0,m5,m2,t7,t4,re,hmin,hk,hs,q3,wax0,wax1,wax2,q1,q2]
      ·linarith only[w3,t9,w6,m3,m2,t7,uk,ur,hmin,hk,q3,wax0,wax1,wax2,q0,q2,j0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t9,vr,q1]
     ·linarith only[w3,t9,w6,m3,m5,m2,t7,t4,hmin,hk,q3,wax0,wax1,wax2,q0,f0,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t9,w6,w0,h.q.ha,m3,m5,m2,t7,t4,av,ue,cm,hmin,hs,lmu,xmu,q3,y,q0]
   ·linarith only[t9,w6,m3,m5,m2,t7,ut,uv,ue,cm,hmin,hk,rv,lmu,xmu,q3,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by norm_num[Level53] at lev;exact lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0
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
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,w8,m4,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,t9,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-716) with q0|q0
    ·rcases splitMultiple53 hkpe (by decide) (282) with q1|q1
     ·linarith only[w3,w4,w9,w6,w0,m4,m2,t7,t4,av,hmin,hg,la,high.eq,wax0,wax1,q0,q1]
     ·rcases splitMultiple53 htri (by decide) (718) with q2|q2
      ·exfalso;linarith only[t9,w0,w1,w8,m4,h.so,hg,high.eq,wax0,q1,q2]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q4|q4
       ·linarith only[w3,w4,w9,t9,w6,w1,m3,h.so,m2,t7,t4,uv,q3,wax0,wax1,q2,q4]
       ·rcases splitMultiple53 hgap (by decide) (103) with q9|q9
        ·linarith only[w3,w4,w9,t9,w6,m4,h.so,m2,t7,t4,un,av,hg,high.eq,wax0,wax1,q4,q9]
        ·rcases splitMultiple53 hkpe (by decide) (285) with j3|j3
         ·linarith only[w3,w4,w9,t9,w0,w8,m4,m2,t7,ut,av,hg,la,high.eq,wax0,wax1,q9,j3]
         ·linarith only[w3,w4,w9,t9,w6,w0,m4,m2,t7,t4,ut,av,hg,la,high.eq,wax0,wax1,j3]
    ·linarith only[w3,w4,w9,t9,w0,m4,m2,t7,t4,un,av,hmin,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[w3,t9,w6,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[w3,w4,t9,w6,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8,j8⟩|⟨q0,q6,j1,q8,j8⟩
    ·rcases splitGap53 h.modT (by decide) (152) with q1|q1
     ·rcases h.vCases with q2|⟨q2,j0,j9,f6,f3,g9⟩
      ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,hmin,lm,high.eq,q3,wax0,wax1,wax2,q6,q1,q2]
      ·exfalso;linarith only[q0,f3]
     ·rcases splitMultiple53 hrp (by decide) (-344) with q2|q2
      ·rcases splitMultiple53 hkpe (by decide) (429) with q4|q4
       ·exfalso;linarith only[w0,w1,w8,ie,lm,high.eq,q3,wax0,q2,q4]
       ·rcases splitMultiple53 hgap (by decide) (344) with q9|q9
        ·rcases h.vCases with j3|⟨j3,g8,o0,o1,y2,o4⟩
         ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,lm,high.eq,q3,wax0,wax1,wax2,q6,q4,q9,j3]
         ·exfalso;linarith only[un,q1,y2]
        ·rcases splitMultiple53 hwke (by decide) (2237) with j3|j3
         ·exfalso;linarith only[t9,w0,w1,w8,lm,high.eq,q3,wax0,q9,j3]
         ·rcases splitMultiple53 h.hd (by decide) (129) with j5|j5
          ·exfalso;linarith only[high.eq,q3,wax0,q9,j3,j5]
          ·rcases splitMultiple53 hkpe (by decide) (433) with f4|f4
           ·exfalso;linarith only[h.q.he.1,w0,w8,ie,lm,high.eq,q3,wax0,j5,f4]
           ·rcases splitMultiple53 hgap (by decide) (347) with f5|f5
            ·rcases h.vCases with f7|⟨f7,o5,o6,o7,o2,o8⟩
             ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,lm,high.eq,q3,wax0,wax1,wax2,q6,f4,f5,f7]
             ·exfalso;linarith only[un,q1,o2]
            ·rcases splitMultiple53 hkpe (by decide) (434) with f7|f7
             ·exfalso;linarith only[w0,w1,w8,ie,lm,high.eq,q3,wax0,f5,f7]
             ·rcases splitMultiple53 hrp (by decide) (-349) with g0|g0
              ·rcases splitMultiple53 hwke (by decide) (2263) with f9|f9
               ·exfalso;linarith only[t9,w0,w1,w8,lm,q3,wax0,g0,f9]
               ·rcases splitGap53 h.modT (by decide) (155) with g1|g1
                ·linarith only[w3,w9,t9,w1,m3,m2,uv,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,g0,g1]
                ·rcases splitMultiple53 hkpe (by decide) (437) with y3|y3
                 ·linarith only[w3,w9,t9,w0,w1,m3,m2,t6,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,g1,y3]
                 ·rcases splitGap53 h.q.hp (by decide) (699) with y4|y4
                  ·linarith only[w3,w9,t9,w1,m3,m2,t6,uv,hg,lm,high.eq,high.w2,wax0,wax1,wax2,g1,y3,y4]
                  ·rcases splitMultiple53 hwke (by decide) (2276) with y5|y5
                   ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,y4,y5]
                   ·rcases splitMultiple53 hkpe (by decide) (438) with y6|y6
                    ·linarith only[w3,w9,w0,w8,m3,m2,t6,av,ie,high.eq,high.w2,q3,wax0,wax1,wax2,q6,y5,y6]
                    ·rcases splitMultiple53 hgap (by decide) (351) with y8|y8
                     ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,y6,y8]
                     ·linarith only[w3,w9,t9,w0,w1,m3,m2,t6,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,y8]
              ·rcases h.vCases with f9|⟨f9,o9,t1,t2,o3,t3⟩
               ·linarith only[w3,w9,t9,w1,m3,m2,t6,av,lm,high.eq,q3,wax0,wax1,wax2,q6,f7,g0,f9]
               ·exfalso;linarith only[un,q1,o3]
      ·linarith only[w3,w9,t9,w0,w1,m3,m2,t6,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q1,q2]
    ·linarith only[w3,w9,t9,w0,w1,m3,m2,ut,hmin,high.eq,high.w2,q3,wax0,wax1,wax2,q0,j1,q8]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·linarith only[w3,w9,t9,w8,m3,m2,ut,hmin,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8,q1]
     ·exfalso;linarith only[t9,w6,high.w2,j1,q1,q5]
    ·linarith only[w3,w9,w0,w1,m3,m2,ut,hmin,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
    ·linarith only[w3,w9,t9,w0,m3,m2,ut,hmin,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,t6,av,hmin,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,t6,av,hmin,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,hmin,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,cm,hmin,lm,la,high.eq,high.w2,q3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,hmin,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF256L70x1480x1:Rules53 .f 256 ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[w3,w6,m3,h.so,m2,t7,t4,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,h.pay.floor,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩|⟨q1,q5,j2,q7⟩
    ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,av,ezr,erz,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q0,q5]
    ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,ut,ezr,erz,t0,y0,q7]
    ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,ezr,erz,t0,y0,q7]
    ·linarith only[w3,w4,w9,w0,w7,m3,m2,re,ut,ez,erz,t0,y0,q1,j2,q7]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q5,q2]
     ·linarith only[w3,w4,w9,t8,m3,m2,m1,t4,ut,ez,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[w3,w4,w9,w0,w7,m3,m2,m1,ut,ez,ezr,erz,t0,y0,q1,j0]
     ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,ut,ez,erz,t0,y0,q1,q7,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,t0,y0,q1,q2]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,t0,y0,q0,q7]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exfalso;linarith only[w0,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
      ·linarith only[w3,w4,w9,t9,m3,h.so,m2,t7,ut,ez,kwz,y0,q0,q1,q4]
      ·linarith only[w3,w4,w9,t9,w6,m3,h.so,m2,t7,ut,y0,q0,q1,q2,q4]
    ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
      ·exfalso;linarith only[w0,ez,kwz,tf,q4]
      ·linarith only[w3,w4,w9,t9,w6,h.q.hK,m3,m2,t7,kwz,y0,q0,q1,q2,q4]
     ·rcases h.cash67 with q4|⟨q4,f1⟩
      ·exfalso;linarith only[q1,q4]
      ·linarith only[w3,w4,w9,t9,w6,m3,m2,uk,kwz,tf,y0,q0,q1,q2,j9,f1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[w3,w4,w9,w1,m3,m2,t7,t4,kz,kwz,tf,y0,q0,f0,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j4⟩|⟨j6,j4⟩
  ·rcases hf with q0|q0
   ·rcases h.fix with q1|⟨q1,q5,j2⟩
    ·rcases more (by omega) with q2|q2
     ·linarith only[w4,w9,t9,w6,h.q.ha,h.b0,h.so,h.cz,t7,t4,un,av,cm,hg,j4,q0,q2]
     ·linarith only[w4,w9,t9,h.q.hv.2,h.bi,h.so,h.cz,t7,t4,un,uv,cm,hg,j6,j4,q2]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases more (by omega) with q4|q4
      ·linarith only[w4,w9,t9,w6,h.q.ha,h.b0,h.so,h.cz,t7,av,cm,hg,j4,q0,q1,q5,q4]
      ·linarith only[w4,w9,t9,h.bi,h.so,h.cz,t7,um,av,cm,hg,j6,j4,q1,q5,j0,q4]
   ·rcases more (by omega) with q1|q1
    ·linarith only[w4,w9,t9,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,cm,hg,j6,j4,q1]
    ·linarith only[w4,w9,t9,w6,h.q.hv.2,h.bi,h.so,h.cz,t7,t4,uv,cm,hg,j6,j4,q1]
  ·linarith only[w4,w9,t9,w6,h.q.hv.2,h.bi,h.so,h.cz,t7,ut,uv,cm,gr,her,j6,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,j1,q8,j8,f0⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[w3,w6,m3,m5,m2,t7,re,ut,ue,hk,q3,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
      ·linarith only[w3,t9,w0,m5,m2,t7,t4,re,hk,hs,q3,wax0,wax1,wax2,q1,q2]
      ·linarith only[w3,t9,w1,m3,m2,t7,uk,ur,hk,q3,wax0,wax1,wax2,q0,q2,j0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t9,vr,q1]
     ·linarith only[w3,t9,w6,m3,m5,m2,t7,t4,hk,q3,wax0,wax1,wax2,q0,f0,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t9,w6,h.q.ha,m3,m5,m2,t7,t4,un,av,ue,cm,hs,lmu,xmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t9,w6,m3,m5,m2,t7,t4,uv,cm,ie,hk,lmu,xmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[t9,w6,m3,m5,m2,t7,t4,ut,ue,hk,rv,xmu,q3,y,q1,q5,j0]
     ·rcases h.vCases with q4|⟨q4,f1,g5,g7,y9,y1⟩
      ·rcases step53 w (0) with q9|q9
       ·linarith only[w6,m3,m5,m2,t7,re,ut,ue,hk,xmu,y,q1,q5,q2,j0,q4,q9]
       ·rcases h.uCases with j3|⟨j3,g8,o0,o1,y2⟩
        ·linarith only[t9,w0,m5,m2,t7,t4,re,hk,hs,xmu,y,q1,q5,q2,j0,q9,j3]
        ·linarith only[t9,w1,m3,m2,t7,uk,ur,hk,xmu,y,q1,q5,q2,j0,q4,j3,g8]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exfalso;linarith only[t9,vr,q9]
       ·linarith only[t9,w6,m3,m5,m2,t7,t4,hk,xmu,y,q1,q5,q2,j0,q4,y1,q9]
     ·linarith only[t9,w6,m3,m5,m2,t7,t4,ut,ue,cm,hk,rv,xmu,y,q1,q5,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,t9,w0,m4,m2,t7,t4,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
     ·exfalso;linarith only[t9,w0,w1,w8,m4,m5,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[w0,w8,m4,m5,hg,ie,high.eq,wax0,q0,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
      ·linarith only[w3,w4,w9,t9,w6,m5,m2,t7,t4,la,high.eq,q3,wax0,wax1,q0,q1,q2]
      ·linarith only[w3,w4,w9,t9,w6,m4,m5,m2,t7,um,hg,high.eq,wax0,wax1,q1,j0,j9]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q2|q2
      ·exfalso;linarith only[t9,hg,high.eq,wax0,q5,q7,q2]
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,t6,ie,high.eq,q3,wax0,wax1,q1,q5,g2,q2]
   ·linarith only[w3,t9,w6,w0,m4,m2,t7,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (179) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·exfalso;linarith only[w0,w8,m4,m5,hg,high.eq,wax0,q0,q1]
     ·rcases step53 r (178) with q2|q2
      ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q4|⟨q4,f1,g5,g7,y9⟩
       ·rcases step53 w (333) with q9|q9
        ·linarith only[w3,w4,t9,w1,m3,m2,t7,t4,q3,wax0,wax1,wax2,q1,q2,q4,q9]
        ·exfalso;linarith only[w0,w1,m4,m5,wax0,q0,q9]
       ·exfalso;linarith only[w0,w1,m4,m5,hg,high.eq,wax0,q0,g5]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·rcases h.uCases with q2|⟨q2,j0,j9,f6,f3⟩
      ·rcases h.highCash64 high with ⟨q4,f1⟩|q4|⟨q4,f1,g5,g7⟩|⟨q4,f1,g5,g7⟩
       ·linarith only[w3,w4,t9,w6,m3,m5,m2,t7,q3,wax0,wax1,wax2,q0,q1,q2,q4]
       ·linarith only[w3,w4,t9,w6,m3,m2,t7,t4,high.eq,q3,wax0,wax1,wax2,q0,q1,q2,q4]
       ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,t4,hg,high.eq,wax0,wax1,wax2,q1,q2,f1]
       ·linarith only[w3,w4,t9,w6,w0,m4,m5,m2,t4,t6,hg,high.eq,wax0,wax1,wax2,q2,g5]
      ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,um,hg,high.eq,wax0,wax1,wax2,q1,j0,j9]
     ·rcases step53 r (180) with q2|q2
      ·exfalso;linarith only[hg,high.eq,wax0,q5,q7,q2]
      ·linarith only[w3,w4,t9,w6,m3,m2,t7,t4,high.eq,q3,wax0,wax1,wax2,q1,q5,g2,q2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8⟩|⟨q0,q6,j1,q8,j8⟩|⟨q0,q6,j1,q8,j8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[w3,w9,t9,w6,m3,m2,uv,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6,q5]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
     ·exfalso;linarith only[t9,w0,w1,w8,hg,lm,q1]
     ·rcases h.vCases with q2|⟨q2,j0,j9,f6,f3,g9⟩
      ·rcases step53 a (0) with q4|q4
       ·rcases step53 k (213) with q9|q9
        ·rcases step53 r (170) with j3|j3
         ·exfalso;linarith only[w8,hg,high.eq,q6,q1,j3]
         ·exfalso;linarith only[high.eq,q3,wax0,q4,q9,j3]
        ·linarith only[w3,w9,t9,w6,w8,m3,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,q8,q2,q9]
       ·rcases step53 p (798) with q9|q9
        ·linarith only[w3,w9,t9,w0,w1,m3,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,q6,q8,q9]
        ·linarith only[w3,w9,t9,m3,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,j1,q8,q2,q4,q9]
      ·linarith only[w3,w9,t9,w1,m3,m2,t4,high.eq,high.w2,q3,wax0,wax1,wax2,q8,q2,j0,g9]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q7,g6,g2⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (213) with q4|q4
       ·exfalso;linarith only[t9,lm,high.eq,q3,wax0,q6,q1,q4]
       ·linarith only[w3,w9,t9,w6,w8,m2,ut,high.eq,q3,wax0,wax1,wax2,q0,q8,q1,q2,q4]
      ·exfalso;linarith only[t9,m3,q6,q1,q2]
     ·exfalso;linarith only[t9,w6,high.w2,j1,q1,q5]
    ·linarith only[w3,w9,w0,w1,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
    ·linarith only[w3,w9,t9,w0,m3,m2,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,t6,av,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[w3,w4,w9,t9,w0,w1,m3,m2,t4,t6,av,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
