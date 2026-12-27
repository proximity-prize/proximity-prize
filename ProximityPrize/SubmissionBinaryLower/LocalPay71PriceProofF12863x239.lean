import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF1024L70x1521x1:Rules53 .f 1024 ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,t0,y0,q0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,q1,j6,j3]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,j3,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q0,j3]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
   ·rcases h.fix with q1|⟨q1,q5,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q0,q1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,q0,q1,q2,q3]
    ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,kwz,y0,q0,q1,q2,q3]
     ·rcases h.cash67 with q3|⟨q3,j8⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,tf,y0,q0,q1,q2,f6,j8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,tf,y0,q0,f8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases h.fix with q1|⟨q1,q5,j6⟩
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hg,j4,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,j7,j4,q2]
    ·rcases h.cash67 with q2|⟨q2,q9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·rcases more (by omega) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,j4,q0,q1,q5,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,um,av,cm,hg,j7,j4,q1,q9,q3]
   ·rcases more (by omega) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,j7,j4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,j7,j4,q1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,hk,g0x0,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax0,wax1,wax2,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,q0,q2,q9]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,q0,f8,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,q1,q5,q9]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·rcases step53 w (0) with q7|q7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,hk,xmu,y,q1,q5,q2,q9,q3,q7]
       ·rcases h.uCases with j0|⟨j0,g8,y4,y5,y6⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,xmu,y,q1,q5,q2,q9,q7,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,xmu,y,q1,q5,q2,q9,q3,j0,g8]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q7]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,q1,q5,q2,q9,q3,f7,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,y,q1,q5,q9]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,q5]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·rcases step53 a (0) with q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q6,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8,q6,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q2,q9,f9]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (853) with q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q6,q1,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q4,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x136gen71br11 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,hmin,ez,ezr,erz,t0,y0,q0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,t0,y0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q6]
   ·rcases h.zero66 with q1|q1|q1|q1
    ·linarith only[q0,q1]
    ·linarith only[q4,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,yn,hmin,ezr,erz,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q6,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q1,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,erz,t0,y0,q1,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,ut,av,ue,hmin,erz,t0,y0,q8,q6]
   ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q1]
    ·linarith only[q0,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,hmin,erz,t0,y0,q2]
   ·rcases h.zero67 with q1|q1|q1|⟨q1,q5⟩|q1|q1|q1
    ·linarith only[q0,q1]
    ·linarith only[q4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,erz,t0,y0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,erz,t0,y0,q6,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,t0,y0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,hmin,erz,t0,y0,q1]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
     ·rcases h.zeros60 with ⟨q3,j8⟩|⟨q3,j8⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,hmin,tf,y0,q0,q2,q3,j8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 e (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,tf,y0,q0,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,hmin,tf,y0,q0,q2,j8,q7,j0]
       ·rcases step53 w (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,tf,y0,q0,q2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,ez,tf,y0,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hmin,tf,y0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hmin,tf,y0,q2,j8,f0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hmin,tf,y0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hmin,tf,y0,q2,j8,f0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hmin,tf,y0,q2,j8,f0,f2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,q2,f3,f9,ve]
    ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,hmin,kwz,tf,y0,q0,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,q5,q2,f9,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,j4,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,hg,ie,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,j7,j4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,hg,ie,j7,j4,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hmin,ie,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.ha,w0,w1,t8,o5,o2,ut,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[t1,o7,t3,w0,w1,t8,o5,o2,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.ha,w0,w1,t8,o5,o2,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o7,t3,h.q.hv.2,w0,w1,t8,o5,o2,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.ha,w0,w1,t8,o5,o2,ut,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[t1,o7,t3,w0,w1,t8,o5,o2,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[t1,t3,h.bi,t8,o5,o2,h.oddLimit,un,ue,yn,hmin,hk,g0x0,wax0,wax1,wax2,q0,q1]
     ·linarith only[t1,o7,h.q.hv.1,w0,w1,t8,o5,o2,re,ut,hmin,hs,g0x0,wax0,wax1,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o7,vr,q1]
     ·linarith only[t1,o7,t3,w0,w1,t8,o5,o2,hmin,hk,g0x0,wax0,wax1,wax2,q0,f8,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o7,t3,h.q.ha,w0,w1,t8,o5,o2,re,ut,av,cm,hmin,hs,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o7,t3,w0,w1,t8,o5,o2,ut,cm,hmin,ie,hk,lmu,xmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[hmin,g0x0,q2]
     ·linarith only[o7,t3,w0,w1,t8,o5,o2,ut,ue,hmin,hk,rv,xmu,g0x0,y,q1,q5,q9]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·rcases step53 w (0) with q7|q7
       ·linarith only[t3,h.bi,t8,o5,o2,h.oddLimit,un,ue,yn,cm,hmin,hk,xmu,y,q1,q5,q2,q3,q7]
       ·linarith only[o7,h.q.hv.1,w0,w1,t8,o5,o2,re,ut,cm,hmin,hs,xmu,y,q1,q5,q2,q7]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·linarith only[o7,vr,q7]
       ·linarith only[o7,t3,w0,w1,t8,o5,o2,cm,hmin,hk,xmu,y,q1,q5,q2,q3,f7,q7]
     ·linarith only[o7,t3,w0,w1,t8,o5,o2,ut,ue,cm,hmin,hk,rv,xmu,y,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-44) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,wax0,wax1,q0,q1,q2]
      ·rcases splitMultiple53 hgre (by decide) (-46) with q3|q3
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uv,ie,high.eq,g0x0,wax0,wax1,q1,q2,q9,q3]
       ·linarith only[h.q.he.2,hmin,hg,high.eq,wax0,q9,f3,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (21) with q0|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hmin,hg,high.eq,wax0,wax1,wax2,q0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,high.eq,g0x0,wax0,wax1,wax2,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,high.eq,g0x0,wax0,wax1,wax2,q4,q6,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with q7|q7
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q6,q3,q7]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q8,q1,q2,q3,q7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q3,j8,f7]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q8,q6,q2]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 r (85) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,q4,q1,q2]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q1,q2,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF1024t69:Rules53 .f 1024 ⟨1482516838,986937068,-1382657717,307496525,827198958,-1134688463,-98966257,0,2000000020,2000000010,23109089,154114030,-574647185,9919,39495863,15182756,12370782⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,t0,y0,q0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,q1,j6,j3]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q1,j3,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q0,j3]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
   ·rcases h.fix with q1|⟨q1,q5,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q0,q1,q2]
    ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ez,kwz,tf,y0,q0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,kwz,tf,y0,q0,j6,q2,f6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,tf,y0,q0,f8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases h.fix with q0|⟨q0,q4,q8⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j4,q0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j7,j4,q0,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j7,j4,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,j7,j4,q0,q2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,j4,q0,q4,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,j7,j4,q0,q4,q3]
     ·rcases more (by omega) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,j7,j4,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,j7,j4,q0,q4,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o8:=h.q.hv.1;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,xmu,g0x0,y,q0]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (921) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,q0]
    ·rcases h.uCases with q1|⟨q1,q5,j6,j3,f5⟩
     ·rcases step53 k (563) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q0,q1,q2]
      ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q0,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q1,q3,j8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q5,j6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q0|q0
    ·rcases step53 r (716) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j6,j3,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q5,j6]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,q5]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
     ·rcases step53 r (682) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q4,q2]
      ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8,q6,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,q3,j8]
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·rcases h.highCash64 high with ⟨q3,j8⟩|q3|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q6,q1,q2,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q2,j8,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q2,f0,f2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q6,q1,q2,q9,f9]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 k (853) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q0,q8,q6,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x49gen71s0r13 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,kwz,tf,y0,q0,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,kz,kwz,tf,y0,q0,f8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,j4,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,j7,j4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,j7,j4,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[t1,o7,t3,w0,w1,t8,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[t1,o7,t3,h.q.hv.2,w0,w1,t8,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[t1,o7,h.q.hv.2,w0,w1,t8,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q3|q3
       ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,q2,q3]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
        ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,q3,q7]
        ·rcases splitGap53 h.q.hp (by decide) (39) with j0|j0
         ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,q7,j0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j2|j2
          ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,j0,j2]
          ·rcases splitGap53 h.q.hp (by decide) (43) with j1|j1
           ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,j2,j1]
           ·rcases splitMultiple53 h.hd (by decide) (11) with j5|j5
            ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,j1,j5]
            ·linarith only[t1,o7,t3,w0,w1,t8,ut,uv,hg,ie,hk,lmu,wax0,wax3,q0,j5]
   ·linarith only[t1,o6,t3,h.q.hr,w0,w1,t8,ut,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o7,t3,o8,h.q.ha,w0,w1,t8,re,ut,av,cm,hmin,hk,lmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o7,t3,w0,w1,t8,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[hmin,g0x0,q2]
     ·linarith only[t3,w0,w1,t8,ut,ue,hmin,ie,hk,rv,g0x0,y,q0,q1,q5,q9]
     ·linarith only[t3,w0,w1,t8,ut,ue,cm,hmin,ie,hk,rv,y,q0,q1,q5,q2]
     ·linarith only[t3,w0,w1,t8,ut,ue,cm,hmin,ie,hk,rv,y,q0,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q4,q8,q6,f1⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with q1|q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,q0,q1,q2]
      ·rcases splitMultiple53 hgap (by decide) (7) with q3|q3
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hg,ie,high.eq,wax0,wax1,q0,q2,q3]
       ·rcases splitMultiple53 hkpe (by decide) (21) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,q3,q7]
        ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
         ·linarith only[h.q.he.2,wax0,q3,q7,j0]
         ·rcases splitMultiple53 hgap (by decide) (8) with j2|j2
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q0,j0,j2]
          ·rcases splitMultiple53 h.hd (by decide) (10) with j1|j1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,j2,j1]
           ·rcases splitMultiple53 hgre (by decide) (-61) with j5|j5
            ·rcases splitMultiple53 h.hd (by decide) (11) with j9|j9
             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,q0,j5,j9]
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,j9]
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,j1,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,q4,q8]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q0|⟨q0,q4,q8,q6,f1⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax2,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,high.eq,g0x0,wax0,wax2,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,q4,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q0,q1,q2]
      ·rcases h.cash67 with q3|⟨q3,j8⟩
       ·linarith only[q0,q3]
       ·rcases step53 r (85) with q7|q7
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,q2,q7]
        ·rcases splitMultiple53 h.hd (by decide) (8) with j0|j0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,q7,j0]
         ·rcases splitMultiple53 hrp (by decide) (-25) with j2|j2
          ·rcases splitMultiple53 h.hd (by decide) (9) with j1|j1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,j2,j1]
           ·rcases splitMultiple53 hgre (by decide) (1) with j5|j5
            ·rcases step53 e (0) with j9|j9
             ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j9]
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j5,j9,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,d10x2]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j5]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q2,j0,j2]
     ·linarith only[q0,f5]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q2|q2
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q2]
      ·rcases splitMultiple53 hkpe (by decide) (27) with q3|q3
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q2,q3]
       ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
        ·linarith only[h.q.he.2,wax0,q2,q3,q7]
        ·rcases splitMultiple53 hkpe (by decide) (30) with j0|j0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q7,j0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with j2|j2
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q8,q1,j0,j2]
          ·rcases step53 e (0) with j1|j1
           ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4,j2,j1]
           ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q8,q1,j2,j1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q5,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 r (85) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,q4,q1,q2]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q1,q2,q3]
       ·rcases splitMultiple53 hrp (by decide) (-25) with q7|q7
        ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
         ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,q4,q7,j0]
         ·rcases splitMultiple53 hgre (by decide) (1) with j2|j2
          ·rcases step53 p (508) with j1|j1
           ·rcases step53 k (133) with j5|j5
            ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q1,j0,j5]
            ·rcases splitMultiple53 h.hd (by decide) (10) with j9|j9
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q6,q1,j1,j5,j9]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q0,q4,q6,q1,j1,j9]
           ·rcases step53 e (0) with j5|j5
            ·linarith only[h.q.hi,q4,q1,j5]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q1,j0,j2,j5]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q4,j2]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q3,q7]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x51gen71s0r0 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,kwz,tf,y0,q0,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,kz,kwz,tf,y0,q0,f8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,j4,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,j7,j4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,j7,j4,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[t1,o7,t3,w0,w1,t8,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[t1,o7,t3,h.q.hv.2,w0,w1,t8,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,o8,h.q.ha,w0,w1,t8,ut,av,hmin,hg,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[t1,o7,h.q.hv.2,w0,w1,t8,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q3|q3
       ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,q2,q3]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
        ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,q3,q7]
        ·rcases splitGap53 h.q.hp (by decide) (39) with j0|j0
         ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,q7,j0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j2|j2
          ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,j0,j2]
          ·rcases splitGap53 h.q.hp (by decide) (43) with j1|j1
           ·linarith only[t1,o7,w0,w1,t8,um,ut,hg,ie,hk,lmu,wax0,wax3,q0,j2,j1]
           ·rcases splitMultiple53 h.hd (by decide) (11) with j5|j5
            ·linarith only[t1,o6,t3,w0,w1,t8,ut,uv,ie,hk,g0x0,wax1,wax3,j1,j5]
            ·linarith only[t1,o7,t3,w0,w1,t8,ut,uv,hg,ie,hk,lmu,wax0,wax3,q0,j5]
   ·linarith only[t1,o6,t3,h.q.hr,w0,w1,t8,ut,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o7,t3,o8,h.q.ha,w0,w1,t8,re,ut,av,cm,hmin,hk,lmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o7,t3,w0,w1,t8,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[hmin,g0x0,q2]
     ·linarith only[t3,w0,w1,t8,ut,ue,hmin,ie,hk,rv,g0x0,y,q0,q1,q5,q9]
     ·linarith only[t3,w0,w1,t8,ut,ue,cm,hmin,ie,hk,rv,y,q0,q1,q5,q2]
     ·linarith only[t3,w0,w1,t8,ut,ue,cm,hmin,ie,hk,rv,y,q0,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q4,q8,q6,f1⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with q1|q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,q0,q1,q2]
      ·rcases splitMultiple53 hgap (by decide) (7) with q3|q3
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hg,ie,high.eq,wax0,wax1,q0,q2,q3]
       ·rcases splitMultiple53 hkpe (by decide) (21) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,q3,q7]
        ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
         ·linarith only[h.q.he.2,wax0,q3,q7,j0]
         ·rcases splitMultiple53 hgap (by decide) (8) with j2|j2
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q0,j0,j2]
          ·rcases splitMultiple53 h.hd (by decide) (10) with j1|j1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,j2,j1]
           ·rcases splitMultiple53 hgre (by decide) (-61) with j5|j5
            ·rcases splitMultiple53 h.hd (by decide) (11) with j9|j9
             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,q0,j5,j9]
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,j9]
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q0,j1,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,q4,q8]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q0|⟨q0,q4,q8,q6,f1⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax2,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,high.eq,g0x0,wax0,wax2,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,q4,q8]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q0,q1,q2]
      ·rcases h.cash67 with q3|⟨q3,j8⟩
       ·linarith only[q0,q3]
       ·rcases step53 r (85) with q7|q7
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,q2,q7]
        ·rcases splitMultiple53 h.hd (by decide) (8) with j0|j0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,q7,j0]
         ·rcases splitMultiple53 hrp (by decide) (-25) with j2|j2
          ·rcases splitMultiple53 h.hd (by decide) (9) with j1|j1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,j2,j1]
           ·rcases splitMultiple53 hgre (by decide) (1) with j5|j5
            ·rcases step53 e (0) with j9|j9
             ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j9]
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j5,j9,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,d10x2]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,j1,j5]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q2,j0,j2]
     ·linarith only[q0,f5]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q2|q2
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q2]
      ·rcases splitMultiple53 hkpe (by decide) (27) with q3|q3
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q2,q3]
       ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
        ·linarith only[h.q.he.2,wax0,q2,q3,q7]
        ·rcases splitMultiple53 hkpe (by decide) (30) with j0|j0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q7,j0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with j2|j2
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q8,q1,j0,j2]
          ·rcases step53 e (0) with j1|j1
           ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4,j2,j1]
           ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q8,q1,j2,j1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q5,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 r (85) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,q4,q1,q2]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q1,q2,q3]
       ·rcases splitMultiple53 hrp (by decide) (-25) with q7|q7
        ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
         ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,q4,q7,j0]
         ·rcases splitMultiple53 hgre (by decide) (1) with j2|j2
          ·rcases step53 p (508) with j1|j1
           ·rcases step53 k (133) with j5|j5
            ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q1,j0,j5]
            ·rcases splitMultiple53 h.hd (by decide) (10) with j9|j9
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q6,q1,j1,j5,j9]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q0,q4,q6,q1,j1,j9]
           ·rcases step53 e (0) with j5|j5
            ·linarith only[h.q.hi,q4,q1,j5]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q1,j0,j2,j5]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q4,j2]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q3,q7]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x100:Rules53 .f 512 ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ez,ezr,erz,t0,y0,q0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,t0,y0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q6]
   ·rcases h.zero66 with q1|q1|q1|q1
    ·linarith only[q0,q1]
    ·linarith only[q4,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,av,erz,t0,y0,q6,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,t0,y0,q1,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,t0,y0,q8,q6]
   ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q1]
    ·linarith only[q0,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q2]
   ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q1]
    ·linarith only[q0,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,t0,y0,q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q2]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,y0,q1]
    ·rcases h.neg hz with q2|⟨q2,q9⟩
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·rcases h.zeros60 with ⟨q7,g1⟩|⟨q7,g1⟩|⟨q7,g1,g3,g5⟩|⟨q7,g1,g3,g5⟩|⟨q7,g1,g3,g5⟩|⟨q7,g1,g3,g5⟩|⟨q7,g1,g3,g5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,y0,q0,q1,q3,q7,g1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 r (128) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,y0,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ez,y0,q1,q3,g1,j0,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,y0,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,tf,y0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,tf,y0,q3,g1,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,q3,g1,g3,g5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,tf,y0,q3,g1,g3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,q3,g1,g3,g5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,q3,g1,g3,g5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q2,q3,f2,f7,ve]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,kwz,y0,q0,q1,q2,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q9,q3,f7,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,j4,q0,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,j7,j4,q1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,j7,j4,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,t3,h.q.ha,h.bi,t8,o5,o2,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t1,t3,o9,h.b0,h.so,t8,o5,o2,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,t3,h.q.hv.1,h.q.ha,h.bi,t8,o5,o2,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,t3,o9,h.b0,h.so,t8,o5,o2,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,t3,h.q.hv.1,h.q.ha,h.bi,t8,o5,o2,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,t3,o9,h.b0,h.so,t8,o5,o2,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t1,o6,t3,h.q.hr,h.q.hs,h.bi,t8,o5,o2,ut,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t3,h.q.hs,h.b0,h.so,t8,o5,o2,un,av,cm,hs,rv,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,o9,h.b0,h.so,t8,o5,o2,ut,cm,ie,hk,lmu,xmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o6,t3,h.q.hr,h.q.hs,h.bi,t8,o5,o2,ut,hk,rv,xmu,g0x0,y,q1,q5,q9]
     ·linarith only[o6,t3,h.q.hr,h.q.hs,h.bi,t8,o5,o2,ut,hk,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[o6,t3,h.q.hs,h.bi,h.so,t8,o5,o2,ut,cm,hk,rv,xmu,y,q0,q1,q9]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q0,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,la,high.eq,g0x0,wax0,wax1,wax2,q0,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q1,q2]
     ·rcases splitGap53 h.q.hp (by decide) (179) with q2|q2
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q5,j3,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q1,q5,f4,q2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q6,q1]
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q6,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q6,q1,q2,q9,f9]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q4,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6,q1,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x170:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,-1147651343,22252393467,-21104726124,-1147659343,0,1864944459,5000,1601268140,13942260869,-12037470168,100,702463411,1641301515,143457266⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.floor,av,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ezr,erz,az,t0,y0,q0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,q0,q5]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
     ·linarith only[q1,q2]
     ·linarith only[q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ezr,erz,hz.hw,t0,y0,j3,q2]
     ·rcases step53 r (21) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q2,q7]
       ·linarith only[h.q.he.1,q3,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (21) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ez,erz,az,t0,y0,q2,q3,q7]
       ·rcases step53 p (135) with j0|j0
        ·rcases step53 a (44) with j2|j2
         ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,az,hz.hw,t0,q2,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,ut,ez,erz,t0,y0,j0,j2]
        ·rcases h.vCases with j2|⟨j2,g6,g9,y1,g7,y2⟩
         ·rcases h.zero66 with j1|j1|j1|j1
          ·linarith only[q1,j1]
          ·linarith only[q5,j1]
          ·rcases step53 a (44) with j5|j5
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,erz,t0,y0,q2,q3,j0,j5]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,erz,y0,q3,j0,j2,j1,j5]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,hz.hw,t0,y0,q2,q3,j0,j2,j1]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j2
          linarith only[ya,q7,g6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,az,hz.hw,t0,y0,j6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q0,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ez,az,hz.hw,t0,y0,j6,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,q0,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,q0,j3]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with q0|⟨q0,q4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,y0,q0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,y0,q0,q1,q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q2,f3,f9,ve]
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[h.q.he.2,h.q.hv.1,tf,q4,q1]
    ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,kwz,y0,q0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,kwz,y0,q0,q1,q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases splitGap53 h.q.hp (by decide) (16) with q3|q3
      ·linarith only[tf,q4,q2,ve,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q4,q2,f9,ve,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uk,cm,hg,j4,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j7,j4,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,t8,o5,o2,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t1,o7,t3,o9,t8,o5,o2,ut,hg,hk,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,t8,o5,o2,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o7,t3,o9,t8,o5,o2,ut,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,t8,o5,o2,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o7,t3,o9,t8,o5,o2,ut,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
    ·linarith only[t1,t3,h.q.hr,t8,o5,o2,ut,ue,hk,hs,g0x0,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[o7,vr,q1]
     ·linarith only[t1,t3,t8,o5,o2,ie,hk,hs,g0x0,wax0,wax1,wax2,q0,f8,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o7,t3,t8,o5,o2,un,uv,av,cm,hk,hs,rv,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o7,t3,o9,t8,o5,o2,ut,cm,hk,hs,lmu,xmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·linarith only[t3,h.q.hr,t8,o5,o2,ut,ue,hk,hs,xmu,g0x0,y,q1,q5,q9,q3]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·linarith only[o7,vr,q7]
       ·linarith only[t3,t8,o5,o2,ie,hk,hs,xmu,g0x0,y,q1,q5,q9,q3,f7,q7]
     ·linarith only[o7,t3,t8,o5,o2,ut,ue,hk,hs,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[o7,t3,t8,o5,o2,ut,ue,hk,hs,rv,xmu,y,q1,q5,q2,q9]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q8,q6,q1]
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·rcases step53 k (106) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q8,q1,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q6,q2,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q2,q9,f9]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,f6,f3⟩|⟨q2,q9,f6,f3⟩
      ·linarith only[q0,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q1,q9,f6,f3]
      ·rcases step53 w (172) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q1,f3,q3]
       ·rcases step53 i (0) with q7|q7
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,q1,f3,q3,q7]
        ·linarith only[h.q.he.2,q4,q1,q7]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,y7,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q4⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,la,high.eq,g0x0,g0x1,y,q0,q4]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3,f5⟩|⟨q1,q5,j6,j3,f5⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0,q5]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,q0,q5,j3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,q0,j3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q5,j3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q5,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x66y0r11:Rules53 .f 128 ⟨10000003000,9790651988,-9398112841,2111823569,5564380600,-3751021171,-435316256,0,1805253344,120,139567346,10240736040,-4113875264,10,276279973,0,100291852⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,kwz,l0,y0]
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ezr,erz,t0,y0,q0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,t0,y0,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q6]
   ·rcases h.zero67 with q1|q1|q1|⟨q1,q5⟩|q1|q1|q1
    ·linarith only[q0,q1]
    ·linarith only[q4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,t0,y0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q6,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,ay,ezr,erz,hz.hw,t0,y0,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,az,hz.hw,t0,y0,q6]
   ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j8⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q1,j8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,t0,y0,q6,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q1,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,q6,q1,q5,f4,ve,vr]
   ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
    ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j8⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,t0,y0,q1,j8]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,t0,y0,q6,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,q1,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,q6,q1,q5,f4,ve,vr]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with q0|⟨q0,q4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,kz,y0,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,y0,q0,q1,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,tf,y0,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j4,q0,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,j7,j4,q1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,j7,j4,q1]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.hv.1,h.q.ha,w0,w1,t8,o5,o2,av,hg,hs,hL,wax0,wax1,q0]
    ·linarith only[t1,o7,t3,o9,w0,w1,t8,o5,o2,ut,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.ha,w0,w1,t8,o5,o2,ut,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith only[t1,o7,t3,o9,w0,w1,t8,o5,o2,ut,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o7,t3,h.q.ha,w0,w1,t8,o5,o2,ut,av,hg,hs,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[t1,o7,o9,w0,w1,t8,o5,o2,ut,hg,hk,wax0,wax1,wax3,q0,q1]
     ·linarith only[t1,t3,o9,w0,w1,t8,o5,o2,ut,ie,hk,g0x0,wax1,wax3,q1]
   ·rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
    ·linarith only[t1,t3,h.q.hr,h.q.hs,h.bi,t8,o5,o2,re,ut,uk,g0x0,wax0,wax2,q0]
    ·have vr:=hv q0
     linarith only[t1,o7,t3,w0,w1,t8,o5,o2,hk,g0x0,wax0,wax2,q0,f8,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o7,t3,h.q.ha,w0,w1,t8,o5,o2,re,un,av,cm,hs,lmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[o7,t3,o9,w0,w1,t8,o5,o2,ut,cm,hk,lmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o7,t3,w0,w1,t8,o5,o2,re,ut,hk,rv,g0x0,y,q1,q5,q9]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·linarith only[t3,h.q.hr,h.q.hs,h.bi,t8,o5,o2,re,ut,uk,y,q1,q5,q2,q9,q3]
      ·have vr:=hv q3
       linarith only[o7,t3,w0,w1,t8,o5,o2,hk,y,q1,q5,q2,q9,q3,f7,vr]
     ·linarith only[o7,t3,w0,w1,t8,o5,o2,re,ut,cm,hk,rv,y,q1,q5,q9]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (115) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0,q1]
     ·rcases step53 r (114) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,q1,q2]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q0,q1]
     ·rcases step53 r (116) with q2|q2
      ·linarith only[hg,high.eq,wax0,q5,j3,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,q1,q5,f4,q2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 p (373) with q2|q2
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q8,q6,q2]
      ·rcases step53 b (0) with q3|q3
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q8,q6,q1,q3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q2,q3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q1,q5,f4]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases step53 r (85) with q2|q2
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q4,q1,q2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q6,q1,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF128x60x445gen71s0r1 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.cz,un,ut,ue,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.oddLimit,re,un,ut,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q4,q8,q6,f1,f8⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
     ·rcases h.zeros60 with ⟨q3,j8⟩|⟨q3,j8⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩|⟨q3,j8,f0,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·linarith only[q2,q3,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,hmin,tf,y0,q0,q1,q2,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 e (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.b0,h.cz,h.pay.pole.1,hmin,kwz,tf,y0,q0,q1,q2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ay,hmin,tf,y0,q0,q1,q2,j8,q7,j0]
       ·rcases step53 w (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,hmin,kwz,tf,y0,q0,q1,q2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hmin,ez,tf,y0,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q2,j8,f0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q2,j8,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,uk,hmin,tf,y0,q0,q1,q2,q9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,q5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,hmin,tf,y0,q0,q6,f8,ve,q1]
    ·rcases splitMultiple53 hwke (by decide) (0) with q2|q2
     ·linarith only[q0,ve,q5,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,hmin,tf,y0,q0,f8,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j4,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,j7,j4,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j7,j4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,j7,j4,q1]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,j7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,t3,h.q.ha,w0,w1,t8,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax1,q0]
    ·linarith only[t1,o9,w0,w1,t8,un,ut,uv,hmin,hg,ie,hk,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,t3,h.q.ha,w0,w1,t8,un,ut,av,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[t1,t3,o9,w0,w1,t8,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,t3,h.q.ha,w0,w1,t8,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[t1,t3,w0,w1,t8,um,ut,uv,ie,hk,g0x0,wax1,wax3,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q3|q3
       ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hg,hk,lmu,wax0,wax3,q0,q2,q3]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
        ·linarith only[t1,t3,w0,w1,t8,um,ut,uv,ie,hk,g0x0,wax1,wax3,q3,q7]
        ·rcases splitGap53 h.q.hp (by decide) (39) with j0|j0
         ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hg,hk,lmu,wax0,wax3,q0,q7,j0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j2|j2
          ·linarith only[t1,t3,w0,w1,t8,um,ut,uv,ie,hk,g0x0,wax1,wax3,j0,j2]
          ·rcases splitGap53 h.q.hp (by decide) (43) with j1|j1
           ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hg,hk,lmu,wax0,wax3,q0,j2,j1]
           ·rcases splitMultiple53 h.hd (by decide) (11) with j5|j5
            ·linarith only[t1,t3,w0,w1,t8,um,ut,uv,ie,hk,g0x0,wax1,wax3,j1,j5]
            ·rcases splitGap53 h.q.hp (by decide) (47) with j9|j9
             ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hg,hk,lmu,wax0,wax3,q0,j5,j9]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
              ·linarith only[t1,t3,w0,w1,t8,um,ut,uv,ie,hk,g0x0,wax1,wax3,j9,d10x0]
              ·rcases splitGap53 h.q.hp (by decide) (51) with d11x0|d11x0
               ·linarith only[t1,o7,o9,w0,w1,t8,um,ut,hg,hk,lmu,wax0,wax3,q0,d10x0,d11x0]
               ·linarith only[t1,t3,o9,w0,w1,t8,ut,uv,hg,ie,hk,lmu,wax0,wax3,q0,d11x0]
   ·linarith only[t1,t3,w0,w1,t8,ut,uk,ur,hmin,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.he.1,h.q.hs,w0,w1,t8,un,ut,av,cm,hmin,ie,hk,rv,lmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,o9,w0,w1,t8,ut,uv,cm,hmin,ie,hk,lmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[hmin,g0x0,q2]
     ·linarith only[t3,w0,w1,t8,ut,ur,hmin,ie,hk,rv,g0x0,y,q0,q1,q5,q9]
     ·linarith only[t3,w0,w1,t8,ut,ur,cm,hmin,ie,hk,rv,y,q0,q1,q5,q2]
     ·linarith only[t3,w0,w1,t8,ut,ur,cm,hmin,ie,hk,rv,y,q0,q1,q5,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.b0,h.cz,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q1]
     ·linarith only[q0,f5]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,hmin,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q4]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,ut,av,hmin,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,ut,av,cm,hmin,ie,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,ut,av,hmin,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x239:Rules53 .f 1024 ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,ue,ezr,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.floor,av,ez,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩|⟨q1,q5,j6,j3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,um,ez,ezr,erz,az,t0,y0,q0,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q0,q1,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,erz,hz.hw,t0,y0,q0,q1,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q0,q1,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,az,hz.hw,t0,y0,q1,j6,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q0,q1,j3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q0,q1,j3]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q0|⟨q0,q4,q8⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith only[h.q.hv.1,ez,kwz,tf,q2]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q0,q3,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,q0,q2,q3,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q1,q3,f2,f7,ve]
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q5,q2]
     ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,y0,q0,q1,q5,q3,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,y0,q0,q1,q5,q2,q3,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases splitGap53 h.q.hp (by decide) (128) with q7|q7
       ·linarith only[tf,q5,q3,ve,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q5,q3,f7,ve,q7]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·linarith only[q0,q1]
    ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·linarith only[q0,q2,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q4,q2,q3,q7]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,uk,tf,y0,q4,q5,q2,f6,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j4⟩|⟨j7,j4⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,j4,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,j7,j4,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o9:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,h.q.ha,w0,t8,o5,o2,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t1,t3,o9,w0,t8,o5,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,h.q.ha,w0,t8,o5,o2,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,t3,o9,w0,t8,o5,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o6,h.q.ha,w0,t8,o5,o2,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,t3,o9,w0,t8,o5,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t1,o6,t3,w0,t8,o5,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,h.q.hr,w0,t8,o5,o2,un,av,cm,ie,hk,hs,rv,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[t3,o9,w0,t8,o5,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·linarith only[g0x0,q2]
     ·linarith only[o6,t3,w0,t8,o5,ut,ur,ie,hk,hs,rv,xmu,g0x0,y,q1,q5,q9]
     ·linarith only[o6,t3,w0,t8,o5,ut,ur,ie,hk,hs,rv,xmu,y,q1,q5,q2,q9]
     ·linarith only[t3,w0,t8,o5,ut,ur,cm,ie,hk,hs,rv,xmu,y,q0,q1,q5,q9]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (921) with q0|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases h.uCases with q2|⟨q2,q9,f6,f3,g0⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q0,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,q1,q9,f6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q1,q5,f4]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q0|q0
    ·rcases step53 r (716) with q1|q1
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
     ·rcases h.vCases with q2|⟨q2,q9,f6,f3,g0,f9⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q1,q2]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q0,q9,f3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q2]
      ·rcases h.uCases with q3|⟨q3,j8,f0,f2,g2⟩
       ·rcases splitGap53 h.modT (by decide) (343) with q7|q7
        ·rcases step53 r (682) with j0|j0
         ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,q2,j0]
         ·rcases h.vCases with j2|⟨j2,g6,g9,y1,g7,y2⟩
          ·rcases step53 i (0) with j1|j1
           ·rcases splitGap53 h.q.hp (by decide) (341) with j5|j5
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j0,j2,j1,j5]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j2,j1,j5]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q3,q7,j0,j1]
          ·linarith only[q0,g7]
        ·rcases step53 a (0) with j0|j0
         ·rcases step53 r (682) with j2|j2
          ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,q2,j2]
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,un,av,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q7,j0,j2]
         ·rcases splitGap53 h.modT (by decide) (344) with j2|j2
          ·rcases step53 i (0) with j1|j1
           ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q7,j0,j1]
           ·rcases step53 p (1307) with j5|j5
            ·rcases step53 a (1) with j9|j9
             ·linarith only[h.q.hv.1,un,ie,high.eq,g0x0,wax0,q5,q2,j2,j1,j5,j9]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
              ·linarith only[ay,j9,d10x0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j2,j1,j5,d11x0]
            ·rcases step53 k (852) with j9|j9
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,j9]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j0,j2,j1,j9]
          ·rcases step53 k (852) with j1|j1
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,j1]
           ·rcases h.vCases with j5|⟨j5,y8,y9,o0,y3,o1⟩
            ·rcases step53 p (1301) with j9|j9
             ·rcases step53 T (1380) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,wax0,q5,j1,j9,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j2,j1,j5,d11x0]
              ·rcases splitGap53 h.modT (by decide) (345) with d11x0|d11x0
               ·linarith only[q3,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,hg,ie,high.eq,wax0,wax1,wax2,q3,j0,j1,d11x0]
             ·rcases step53 e (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j0,j2,d10x0]
              ·rcases step53 i (0) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j0,j2,j5,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,g0x0,wax0,wax1,wax2,q5,q2,q3,j0,j1,j5,j9,d10x0,d11x0]
            ·linarith only[un,j2,y3]
       ·rcases splitGap53 h.q.hp (by decide) (341) with q7|q7
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,f0,q7]
        ·rcases splitGap53 h.modT (by decide) (341) with j0|j0
         ·rcases step53 p (1329) with j2|j2
          ·rcases step53 k (853) with j1|j1
           ·linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,q5,q3,j0,j2,j1]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,uv,high.eq,g0x0,wax0,wax1,wax2,q5,q3,j0,j2,j1]
          ·rcases step53 k (853) with j1|j1
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,q7,j0,j1]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,uv,high.eq,g0x0,wax0,wax1,wax2,q5,q3,f0,j0,j1]
         ·rcases step53 a (3) with j2|j2
          ·rcases step53 k (853) with j1|j1
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,q7,j2,j1]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q5,q3,f0,j1]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
           ·linarith only[ay,j2,j1]
           ·rcases step53 r (684) with j5|j5
            ·linarith only[h.q.hv.1,hg,ie,lm,q7,j2,j5]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q5,j5]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
     ·rcases step53 p (3358) with q2|q2
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q8,q6,q2]
      ·rcases h.vCases with q3|⟨q3,j8,f0,f2,g2,f7⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,q6,q1,q7]
        ·rcases step53 i (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q8,q6,q3,q7,j0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q2,j0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q3,j8,f7]
    ·rcases h.vCases with q1|⟨q1,q5,j6,j3,f5,f4⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,f6,f3⟩|⟨q2,q9,f6,f3⟩
      ·linarith only[q0,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6,q1,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q1,q9,f6,f3]
      ·rcases step53 i (0) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q0,q1,f3,q3]
       ·linarith only[h.q.he.2,q4,q1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q8,q1,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6⟩|⟨q0,q4,q8,q6,f1⟩|⟨q0,q4,q8,q6,f1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q0,q8,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q0,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q0,q4,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
