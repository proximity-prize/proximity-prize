import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71ScoreCaseF32x60x1109p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF32x60x1109p0r0:Rules53 .f 32 ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g8:=h.q.he.1;have y2:=h.q.hv.2;have y3:=h.q.hc;have y4:=h.q.hL;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7⟩
   ·linarith only[y3,g8,y2,h.q.hr,o3,o5,o2,un,yn,ezr,t0,l0,y0,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[y3,g8,h.q.hv.1,y2,h.q.hr,o5,o2,g4,ut,yn,t0,l0,y0,q1]
    ·rcases h.vCases with q3|⟨q3,j2,f3,f1,f4,f0⟩
     ·linarith only[y3,g8,h.q.hr,o3,o2,g4,ut,yn,erz,t0,l0,y0,q1,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[y3,g8,h.q.hi,o3,o2,g4,yn,t0,l0,y0,q5,q3,j2,f0,vr]
   ·linarith only[y3,g8,y2,o3,o2,g4,ut,yn,ezr,erz,t0,l0,y0,q5,q9]
   ·linarith only[y3,g8,y2,o3,o2,g4,ut,yn,ezr,erz,t0,l0,y0,q5,q9]
   ·linarith only[y3,g8,y2,o3,o2,g4,ut,yn,ezr,erz,t0,l0,y0,q5,q9]
   ·linarith only[y3,g8,y2,o3,o2,g4,ut,yn,ezr,erz,t0,l0,y0,q5,q9]
   ·linarith only[y3,g8,y2,o3,o2,g4,ut,yn,ezr,erz,t0,l0,y0,q5,q9]
  ·linarith only[y3,y4,g8,y2,h.q.hr,o3,o2,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[y3,y4,g8,y2,o3,o2,un,ut,uk,yn,kz,kwz,y0,q1]
    ·rcases h.neg hz with q3|⟨q3,j2⟩
     ·rcases h.vCases with q4|⟨q4,q6,j1,j8,g1,f5⟩
      ·rcases h.zeros60 with ⟨q7,j3⟩|⟨q7,j3⟩|⟨q7,j3,j9,f2⟩|⟨q7,j3,j9,f2⟩|⟨q7,j3,j9,f2⟩|⟨q7,j3,j9,f2⟩|⟨q7,j3,j9,f2⟩
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,uk,yn,y0,q0,q1,q4,q7]
       ·rcases step53 k (-1) with j4|j4
        ·linarith only[y3,y4,g8,h.q.hv.1,y2,o5,o2,g4,ut,ay,y0,q0,q1,j3,j4]
        ·linarith only[y3,y4,g8,h.q.hi,o3,o2,g4,ut,yn,y0,q0,q3,q4,j4]
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,g4,ut,ay,tf,y0,q4,j3,j9]
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,g4,ut,ay,tf,y0,q4,j3,j9]
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,g4,ut,ay,tf,y0,q4,j3,j9]
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,g4,ut,ay,tf,y0,q4,j3,j9]
       ·linarith only[y3,y4,g8,y2,o3,o5,o2,g4,ut,ay,tf,y0,q4,j3,j9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[y3,y4,g8,h.q.hi,o3,o2,g4,yn,tf,y0,q3,q4,j8,f5]
     ·rcases splitGap53 h.q.hp (by decide) (4) with q4|q4
      ·linarith only[y3,y4,g8,o3,o2,un,ut,yn,kwz,tf,y0,q3,j2,q4]
      ·linarith only[y3,y4,g8,h.q.hi,o3,o2,un,ut,uv,yn,y0,q1,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g8:=h.q.he.1;have y4:=h.q.hL;have y5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j5,j0⟩|⟨j5,j0⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y4,g8,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,j0,q0,q1]
    ·linarith only[y4,g8,y5,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,j5,j0,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y4,g8,y5,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,j5,j0,q1]
    ·linarith only[y4,g8,y5,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,j5,j0,q1]
  ·rcases hf with q0|q0
   ·linarith only[y4,g8,y5,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,j5,j0,q0]
   ·linarith only[y4,g8,y5,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,ef,j0,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g8:=h.q.he.1;have y3:=h.q.hc;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y3,g8,h.q.ha,o3,o5,o2,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[y3,g8,h.q.hi,o3,o5,o2,un,ut,yn,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,g8,h.q.ha,o3,o5,o2,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[y3,g8,h.q.hi,o3,o5,o2,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,g8,h.q.ha,o3,o5,o2,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[y3,g8,h.q.hi,o3,o5,o2,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,q0]
   ·linarith only[y3,g8,h.q.hs,o3,o5,o2,un,ut,yn,ie,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g8,h.q.ha,h.q.hs,o3,o5,o2,un,ut,yn,cm,ie,hs,rv,lmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[g8,h.q.hi,h.q.hr,o3,o5,o2,un,ut,yn,ie,hk,lmu,q2,y,q0,q8]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[h.q.hv.1,h.b0,o3,o5,o2,un,ut,yn,ie,hk,lmu,y,q0,q1,q8,q3]
     ·linarith only[g8,h.q.hs,o3,o5,o2,un,ut,yn,ie,hk,rv,y,q1,q8,q3,j2]
    ·linarith only[g8,h.q.hr,o3,o5,o2,un,ut,yn,cm,ie,hk,rv,lmu,y,q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g8:=h.q.he.1;have g9:=h.q.he.2;have y1:=h.q.hv.1;have y3:=h.q.hc;have y4:=h.q.hL;have y5:=h.q.hi;have y8:=h.q.ha;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y1,h.q.hv.2,y8,h.b0,o5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y1,h.q.hv.2,y8,h.b0,o5,hg,hw,high.eq,wax0]
   ·linarith only[y3,g9,y1,o5,o2,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·rcases step53 k (17) with q1|q1
     ·linarith only[y3,y4,y1,o3,o5,o2,un,ut,yn,hg,ie,la,high.eq,wax0,wax1,q1]
     ·linarith only[y3,y4,g9,o3,o2,un,ut,av,yn,hg,la,high.eq,wax0,wax1,q0,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith only[y3,y4,g8,y5,o3,o2,un,ut,ay,ie,high.eq,q2,wax0,wax1,q0,q1]
     ·linarith only[y3,y4,g8,y5,o3,o5,o2,un,ut,ya,hg,ie,high.eq,wax0,wax1,q1]
   ·linarith only[y3,g8,y8,o3,o5,o2,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with q0|q0
    ·linarith only[y3,y4,y1,o5,o2,un,ut,av,yn,hg,ie,la,high.eq,wax0,wax2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
     ·rcases h.vCases with q3|⟨q3,j2,f3,f1,f4,f0⟩
      ·rcases h.highCash64 high with ⟨q4,q6⟩|q4|⟨q4,q6,j1,j8⟩|⟨q4,q6,j1,j8⟩
       ·linarith only[y3,y4,o3,o5,o2,av,ay,ie,high.eq,q2,wax0,wax2,q0,q1,q3,q4]
       ·linarith only[y3,y4,y5,o3,o2,un,ut,yn,high.eq,q2,wax0,wax2,q0,q1,q3,q4]
       ·linarith only[y3,y4,g9,y1,o5,o2,g4,ut,ay,hg,ie,high.eq,wax0,wax2,q1,q6]
       ·exfalso;linarith only[g9,y1,h.b0,o5,hg,high.eq,wax0,q1,j1]
      ·exfalso;linarith only[g9,hg,high.eq,wax0,q1,j2,f1]
     ·rcases step53 w (42) with q3|q3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[y3,y4,g8,y5,o3,o2,un,ut,ay,ie,high.eq,q2,wax0,wax2,q1,q4]
       ·linarith only[y3,y4,g8,y5,o3,o2,un,ut,ie,q2,wax0,wax2,q1,q3,q4]
      ·rcases step53 k (21) with q4|q4
       ·linarith only[y3,y4,y1,o3,o5,o2,un,ut,ay,ie,high.eq,q2,wax0,wax2,q1,q4]
       ·linarith only[y3,y4,y5,o3,o5,o2,un,ut,ay,ie,high.eq,q2,wax0,wax2,q3,q4]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7⟩|⟨q0,q5,q9,j7,f6⟩|⟨q0,q5,q9,j7,f6⟩
    ·linarith only[y3,h.b0,o3,o2,av,yn,ay,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·linarith only[y3,y1,y8,o3,o2,g4,ut,yn,ie,high.eq,high.w2,q2,wax0,wax1,wax2,q1]
     ·rcases h.vCases with q3|⟨q3,j2,f3,f1,f4,f0⟩
      ·linarith only[y3,g8,y5,o3,o2,g4,ut,yn,high.eq,q2,wax0,wax1,wax2,q5,q1,q3]
      ·linarith only[y3,y5,o3,o2,g4,yn,ie,high.eq,q2,wax0,wax1,wax2,q1,q3,j2,f0]
    ·linarith only[y3,y5,o3,o2,g4,ut,ay,ie,high.eq,high.w2,q2,wax0,wax1,wax2,q5,q9]
    ·linarith only[y3,g8,y5,o3,o2,g4,ut,ay,ie,lm,high.eq,q2,wax0,wax1,wax2,q5]
    ·linarith only[y3,g8,y5,o3,o2,g4,ut,ay,ie,lm,high.eq,q2,wax0,wax1,wax2,q5]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y3,y4,g8,y5,o3,o2,un,ut,yn,ie,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[y3,y4,g8,y5,o3,o2,un,ut,yn,ie,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,g8,y1,y8,o3,o5,o2,un,ut,yn,ie,high.eq,high.w2,q2,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,g8,y1,y8,o3,o5,o2,un,ut,yn,ie,high.eq,high.w2,q2,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,g8,y1,o3,o5,o2,un,ut,yn,cm,ie,la,high.eq,high.w2,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseF32x60x1109p0r0
section ProofsLocalPay71ScoreCaseF32x60x1115
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF32x60x1115:Rules53 .f 32 ⟨28886078949,9443040975,-14379743835,3393614698,3796274719,-7189873418,-1433464069,0,863303645,6110813086,0,300000006000,-2664791666,422788451,224683544,85362803,50332503⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g9:=h.q.he.2;have y3:=h.q.hc;have y4:=h.q.hL;have y5:=h.q.hi;have y9:=h.q.hX;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y3,y5,o3,o5,o2,re,un,ut,ezr,erz,t0,l0,x0,y0]
  ·linarith only[y3,y4,y9,h.q.he.1,y5,h.q.hv.1,o3,o2,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[y3,y4,y9,y5,o3,o2,un,ut,uk,ez,kz,kwz,y0,q1]
    ·rcases h.vCases with q3|⟨q3,j2,f3,f1,f4,f0⟩
     ·rcases h.zeros60 with ⟨q4,q6⟩|⟨q4,q6⟩|⟨q4,q6,j1,j8⟩|⟨q4,q6,j1,j8⟩|⟨q4,q6,j1,j8⟩|⟨q4,q6,j1,j8⟩|⟨q4,q6,j1,j8⟩
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,uk,y0,q0,q1,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 r (8) with j4|j4
        ·linarith only[y3,y4,y9,y5,h.q.hK,o3,o2,g4,ut,y0,q0,q1,q3,j4]
        ·linarith only[y3,y4,y9,y5,o3,o2,g4,ut,ay,ez,y0,q1,q3,q6,q7,j4]
       ·rcases step53 w (0) with j4|j4
        ·linarith only[y3,y4,y9,y5,o3,o2,g4,ut,kwz,y0,q0,q1,q3,j4]
        ·rcases step53 k (0) with f7|f7
         ·linarith only[y3,y4,y9,h.q.hv.1,o3,o5,o2,g4,ut,ez,tf,y0,j4,f7]
         ·linarith only[y3,y4,y9,g9,y5,o3,o2,g4,ut,tf,y0,q3,j4,f7]
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,g4,ut,tf,y0,q3,q6,j1]
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,g4,ut,tf,y0,q3,q6,j1]
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,g4,ut,tf,y0,q3,q6,j1]
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,g4,ut,tf,y0,q3,q6,j1]
      ·linarith only[y3,y4,y9,g9,y5,o3,o5,o2,g4,ut,tf,y0,q3,q6,j1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases h.neg hz with q4|⟨q4,q6⟩
      ·linarith only[y3,y4,y9,y5,o3,o2,g4,tf,y0,q3,f1,f0,ve,q4]
      ·rcases splitGap53 h.q.hp (by decide) (4) with q7|q7
       ·exfalso;linarith only[tf,q3,ve,q6,q7]
       ·linarith only[y3,y4,y9,h.q.he.1,y5,o3,o2,g4,y0,q1,q3,f0,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y4:=h.q.hL;have y5:=h.q.hi;have y9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j5,j0⟩|⟨j5,j0⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y4,y9,g9,y5,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,j0,q0,q1]
    ·linarith only[y4,y9,g9,y5,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j5,j0,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y4,y9,g9,y5,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,j5,j0,q1]
    ·linarith only[y4,y9,g9,y5,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j5,j0,q1]
  ·rcases hf with q0|q0
   ·linarith only[y4,y9,g9,y5,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j5,j0,q0]
   ·linarith only[y4,y9,y5,h.bi,h.cz,un,ut,uv,av,cm,hg,ie,ef,her,j0,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y3:=h.q.hc;have y5:=h.q.hi;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
     ·linarith only[y3,g9,h.q.hv.2,o3,o5,o2,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q1]
     ·linarith only[y3,y5,o3,o5,o2,un,ut,uv,ie,hk,q2,wax1,wax2,wax3,q1]
   ·rcases h.vCases with q0|⟨q0,q5,q9,j7,f6,f8⟩
    ·linarith only[y3,y5,h.q.hr,o3,o5,o2,re,un,ut,hk,q2,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[g9,vr,q1]
     ·linarith only[y3,y5,o3,o5,o2,h.pay.pole.1,ie,hk,q2,wax0,wax1,wax2,q0,f8,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g9,y5,o3,o5,o2,un,ut,uv,av,cm,hk,rv,lmu,xmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
    ·exfalso;linarith only[q2,q1]
    ·linarith only[g9,y5,o3,o5,o2,un,ut,uv,hk,rv,lmu,xmu,q2,y,q0,q8]
    ·rcases nearDiv53 nuq with q3|⟨q3,j2⟩
     ·linarith only[g9,y5,o3,o5,o2,un,ut,uv,hk,lmu,xmu,y,q0,q1,q8,q3]
     ·rcases h.vCases with q4|⟨q4,q6,j1,j8,g1,f5⟩
      ·linarith only[y5,h.q.hr,o3,o5,o2,re,un,ut,hk,xmu,y,q1,q8,q3,j2,q4]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exfalso;linarith only[g9,vr,q7]
       ·linarith only[y5,o3,o5,o2,h.pay.pole.1,ie,hk,xmu,y,q1,q8,q3,j2,q4,f5,q7]
    ·linarith only[g9,y5,o3,o5,o2,un,ut,uv,cm,hk,rv,lmu,xmu,y,q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g9:=h.q.he.2;have y1:=h.q.hv.1;have y2:=h.q.hv.2;have y3:=h.q.hc;have y4:=h.q.hL;have y5:=h.q.hi;have y9:=h.q.hX;have o2:=h.cz;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y1,y2,h.q.ha,h.b0,o5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y1,y2,h.q.ha,h.b0,o5,hg,hw,high.eq,wax0]
   ·linarith only[y3,y9,y1,y2,o5,o2,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·linarith only[y3,y4,y9,g9,y5,o3,o2,un,ut,av,hg,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q8,g2,f9,g3,g0⟩
     ·linarith only[y3,y4,y9,h.q.he.1,y5,o3,o5,o2,un,ut,q2,wax0,wax1,q0,q1]
     ·linarith only[y3,y4,y9,y5,o3,o2,h.pay.pole.1,ie,high.eq,q2,wax0,wax1,q0,q1,q8,g0]
   ·linarith only[y3,g9,y5,o3,o5,o2,un,ut,uv,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q8,g2,f9,g3,g0⟩
     ·rcases step53 r (22) with q3|q3
      ·linarith only[y3,y4,y1,y2,h.q.ha,o2,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q3]
      ·linarith only[y3,y4,y5,o3,o2,un,ut,hg,la,high.eq,wax0,wax1,wax2,q0,q1,q3]
     ·exfalso;linarith only[g9,hg,high.eq,wax0,q0,q8,f9]
    ·linarith only[y3,y4,y5,o3,o5,o2,un,ut,uv,ie,q2,wax0,wax1,wax2,q0]
   ·rcases h.vCases with q0|⟨q0,q5,q9,j7,f6,f8⟩
    ·linarith only[y3,y9,y5,h.q.ha,o3,o2,un,ut,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0]
    ·linarith only[y3,y9,g9,y5,o3,o2,h.pay.pole.1,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q5,f8]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y3,y4,y9,g9,y5,o3,o2,un,ut,uv,high.w2,high.w5,q2,wax0,y7]
    ·linarith only[y3,y4,y9,g9,y5,o3,o2,un,ut,uv,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,y5,o3,o5,o2,un,ut,uv,av,high.eq,high.w2,q2,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,y5,o3,o5,o2,un,ut,uv,av,high.eq,high.w2,q2,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,y5,o3,o5,o2,un,ut,uv,av,high.eq,high.w2,q2,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseF32x60x1115
