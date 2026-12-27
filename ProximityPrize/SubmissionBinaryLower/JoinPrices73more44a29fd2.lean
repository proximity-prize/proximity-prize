import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
section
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
theorem early73at78:MixRules62 .psi 16 ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ 21464940858:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j9,g1⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·have mixZ:=rootZero73 (by decide) q4 mix (by decide)
   obtain ⟨q0,q7,j1,f5⟩:=mixZ
   linarith only[t0,t2,o8,un,ut,ue,yn,erz,q4,q5,f5]
  ·have mixZ:=rootOne73 (by decide) q4 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q0,q7⟩:=mixZ
   linarith only[t0,t1,t2,o8,un,ut,ue,yn,erz,q4,q7]
  ·have mixZ:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t2,o8,un,ut,ue,yn,erz,q4,q7]
  ·have mixZ:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t2,o8,un,ut,ue,yn,erz,q4,q7]
  ·have mixZ:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1⟩|⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
    ·exfalso;linarith only[o8,ez,kwz,q4,q2]
    ·linarith only[t0,t1,t2,h.b0,h.so,ut,av,uk,ay,ez,az,q4,j1,q2]
   ·linarith only[t0,t1,h.q.he.2,t2,ut,uk,yn,ez,kz,kwz,q4,j1]
   ·linarith only[t0,t1,h.q.he.2,t2,ut,uk,yn,ez,kz,kwz,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hL;have t2:=h.q.hi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j9⟩|⟨q4,q5,j9⟩|⟨q4,q5⟩
  ·obtain ⟨q0,q7⟩:=jointFarLeft73 mix q4
   rcases hf with q2|q2
   ·linarith only[t1,o7,t2,o9,h.q.hK,w0,w1,ut,uv,yn,cm,hg,q7,q2]
   ·linarith only[t1,o7,t2,h.q.hv.1,h.q.ha,w0,w1,ut,av,yn,cm,hg,q4,q7,q2]
  ·rcases h.far1 hg more q4 with q0|q0
   ·obtain ⟨q2,q8,j5⟩:=jointFarOne73 mix q4 (by decide)
    linarith only[t1,o7,t2,w0,w1,ut,uv,yn,cm,ie,gr,her,q4,j5]
   ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
    ·exfalso;linarith only[q0,q2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,o7,t2,o9,w0,w1,ut,uv,yn,gr,q4,q0,q8,j2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,o7,t2,o9,w0,w1,ut,uv,yn,gr,q4,q2,q8,j2]
    ·rcases hf with q1|q1
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,o7,t2,o9,w0,w1,ut,uv,yn,q4,q2,q8,q1,f2]
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,o7,t2,h.q.hv.1,h.q.ha,w0,w1,ut,av,yn,q4,q2,q8,q1,f2]
  ·rcases jointFarTwo73 mix q4 hp (by decide) with ⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·linarith only[o7,t2,w0,w1,ut,uv,yn,cm,ie,gr,her,q0,q7,j1]
   ·linarith only[t1,o7,t2,ut,uv,yn,cm,ie,gr,her,hw,q0,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,o7,t2,ut,uv,yn,cm,ie,gr,her,hw,q4,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,o7,t2,ut,uv,yn,cm,ie,gr,her,hw,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.ha,w0,w1,ut,av,yn,hg,hk,hL,q0,q1,j0]
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,o9,w0,w1,ut,uv,yn,hg,hk,hL,q0,q1,j0]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.ha,w0,w1,ut,av,yn,hg,hk,wax1,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o9,w0,w1,ut,uv,yn,hg,hk,wax1,q0,q1,j3]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.ha,w0,w1,ut,av,yn,hg,hk,wax1,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·rcases h.uCases with q9|⟨q9,j7,f4,f3,o0⟩
      ·linarith only[t0,o7,o9,w0,w1,o2,yn,hg,hk,wax1,q0,q1,j3,q3,q9]
      ·rcases step53 k (1) with j4|j4
       ·exfalso;linarith only[o8,o9,w0,w1,hg,hk,q0,q1,j4]
       ·linarith only[t0,o7,uv,ay,hg,hk,wax0,wax1,q2,j3,q3,q9,j7,f4,j4]
     ·linarith only[t0,o7,t2,w0,w1,ut,uv,yn,ie,hk,q6,wax1,j3,q3]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,o7,t2,o8,w0,w1,un,ut,av,ue,yn,hg,hk,lmu,q0,j2]
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
     ·rcases step53 w (0) with q9|q9
      ·linarith only[t0,t2,un,ut,ue,yn,hk,q6,wax0,j2,q3,q9]
      ·rcases h.uCases with j4|⟨j4,g3,g8,g9,y4⟩
       ·rcases step53 i (0) with f0|f0
        ·rcases nearDiv53 nuq with y5|⟨y5,o1⟩
         ·linarith only[t0,o7,t2,w0,w1,o2,yn,hk,q6,wax0,q0,j2,q3,j4,y5]
         ·rcases step53 k (0) with y0|y0
          ·exfalso;linarith only[o8,w0,w1,q9,f0,y0]
          ·linarith only[t0,o7,t2,o2,yn,hk,q6,wax0,j2,q3,q9,j4,y0]
        ·linarith only[t0,o7,w0,w1,o2,re,yn,hk,q6,wax0,j2,q3,j4,f0]
       ·linarith only[t0,o7,t2,uk,ur,ay,hk,q6,wax0,j2,q3,j4,g3,g8]
     ·have vr:=hv q3
      rcases nearDiv53 nuq with q9|⟨q9,j7⟩
      ·linarith only[t0,o7,t2,w0,w1,o2,yn,hk,q6,wax0,q0,j2,q3,g0,q9]
      ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
       ·exfalso;linarith only[o7,vr,j4]
       ·linarith only[t0,o7,t2,w0,w1,o2,yn,hk,q6,wax0,j2,q3,g0,j4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·linarith only[o7,t2,o8,h.q.ha,w0,w1,ut,av,yn,cm,hk,hL,lmu2,q6,y2,q0]
   ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
    ·exfalso;linarith only[q6,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·rcases nearDiv53 nuq2 with q3|⟨q3,j6⟩
      ·linarith only[o7,t2,w0,w1,ut,av,yn,ay,hs,lmu2,q6,y2,q0,q8,q1,q3]
      ·linarith only[o7,t2,w0,w1,un,ut,ue,yn,hk,q6,y2,q8,q1,q3,j6]
     ·have vr:=hv q1
      rcases nearDiv53 nuq2 with q3|⟨q3,j6⟩
      ·linarith only[o7,t2,w0,w1,o2,yn,hk,lmu2,q6,y2,q0,q8,q1,f9,q3]
      ·linarith only[o7,t2,w0,w1,o2,yn,hk,q6,y2,q8,q1,f9,vr,q3,j6]
    ·linarith only[o7,t2,w0,w1,un,ut,ue,yn,hk,rv,lmu2,y2,q0,q2,q8]
    ·linarith only[o7,t2,w0,w1,re,ut,ue,yn,hk,rv,lmu2,y2,q0,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    linarith only[t0,o7,o8,w0,w1,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,j1]
   ·obtain ⟨q0,q7⟩:=mixCell
    rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases splitGap53 h.q.hp (by decide) (6) with q1|q1
     ·exfalso;linarith only[o7,o8,o9,t4,w0,w1,hg,high.eq,wax0,q1]
     ·linarith only[t0,t1,o7,o8,w0,w1,o2,yn,hg,la,high.eq,wax0,q7,q2,q1]
    ·linarith only[t0,t1,o7,t2,o8,w0,w1,um,ay,hg,high.eq,wax0,q7,q8,j5]
   ·obtain ⟨q0,q7,j1,f5⟩:=mixCell
    linarith only[t0,o7,t2,o8,w0,w1,ut,av,yn,hg,la,high.eq,wax0,wax1,f5]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases step53 r (10) with q1|q1
     ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,high.eq,wax0,q1]
     ·rcases step53 w (21) with q3|q3
      ·rcases step53 i (0) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
        ·exfalso;linarith only[o7,o8,t4,w0,hg,la,high.eq,wax0,q9,j4]
        ·rcases h.vCases with f0|⟨f0,y1,y6,g7,y8,y9⟩
         ·linarith only[t0,t1,t2,o2,yn,q6,wax0,j1,q2,q3,j4,f0]
         ·linarith only[t0,t1,t2,o2,yn,ie,high.eq,q6,wax0,j1,q2,j4,f0,y1]
       ·linarith only[t0,t1,o7,o9,o2,yn,q6,wax0,j1,q2,q1,q3,q9]
      ·rcases h.highCash64 high with ⟨q9,j7⟩|q9|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩
       ·linarith only[t0,t1,o7,o8,o9,w0,w1,ay,high.eq,q6,wax0,j1,q2,q3,q9]
       ·exfalso;linarith only[o8,o9,w0,w1,high.eq,q6,wax0,q3,q9]
       ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
        ·exfalso;linarith only[o7,o8,o9,hg,high.eq,j7,f4,j4]
        ·linarith only[t0,t1,o7,o8,w0,w1,o2,ay,high.eq,q6,wax0,j1,q2,q3,j4]
       ·linarith only[t0,t1,o7,o8,w0,w1,o2,ay,hg,high.eq,wax0,j1,q2,q3,f4]
    ·linarith only[t0,t1,o7,t2,o8,w0,w1,um,ay,hg,high.eq,wax0,j1,q8,j5]
   ·obtain ⟨q0,q7,j1,_⟩:=mixCell
    rcases h.vCases with q2|⟨q2,q8,j5,j8,f6,g4⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3,f7⟩|⟨q1,j0,j2,j3,f7⟩
     ·linarith only[t0,o7,t2,t4,av,yn,lm,high.eq,q6,wax0,wax1,j1,q2,q1]
     ·rcases step53 k (13) with q3|q3
      ·linarith only[t0,t4,ut,yn,lm,high.eq,q6,wax0,wax1,j1,q2,q1,j2,q3]
      ·linarith only[t0,o7,t2,t4,ut,yn,hg,high.eq,wax0,wax1,j1,q2,q1,q3]
     ·rcases step53 k (13) with q3|q3
      ·exfalso;linarith only[o7,lm,high.eq,q6,wax0,q2,j0,q3]
      ·linarith only[t0,o7,t2,t4,ut,yn,hg,high.eq,wax0,wax1,j1,q2,q1,q3]
     ·linarith only[t0,o7,o9,ut,ay,lm,high.eq,q6,wax0,wax1,j1,q2,q1,j0]
     ·linarith only[t0,o7,o9,ut,ay,lm,high.eq,q6,wax0,wax1,j1,q2,q1,j0]
    ·linarith only[t0,o7,t2,o2,yn,high.eq,high.w2,q6,wax0,wax1,j1,q2,q8,g4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q0,q7⟩:=mixCell
     rcases h.vCases with q2|⟨q2,q8,j5,j8,f6,g4⟩
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3,f7⟩|⟨q1,j0,j2,j3,f7⟩
      ·linarith only[t0,t1,o7,t2,t4,av,yn,lm,high.eq,q6,wax0,q7,q2,q1]
      ·rcases step53 k (17) with q3|q3
       ·linarith only[t0,t1,t4,ut,yn,lm,high.eq,q6,wax0,q7,q2,q1,j2,q3]
       ·linarith only[t0,t1,o7,t2,t4,ut,yn,hg,high.eq,eq7,q7,q2,q1,q3]
      ·rcases step53 k (17) with q3|q3
       ·exfalso;linarith only[o7,lm,high.eq,q6,wax0,q2,j0,q3]
       ·linarith only[t0,t1,o7,t2,t4,ut,yn,hg,high.eq,eq7,q7,q2,q1,q3]
      ·linarith only[t0,t1,o7,o9,ut,ay,lm,high.eq,q6,wax0,q7,q2,q1,j0]
      ·linarith only[t0,t1,o7,o9,ut,ay,lm,high.eq,q6,wax0,q7,q2,q1,j0]
     ·linarith only[t0,t1,o7,t2,o2,yn,high.eq,high.w2,q6,wax0,q7,q2,q8,g4]
    ·obtain ⟨q0,q7⟩:=mixCell
     linarith only[t0,t1,o7,t2,ut,av,yn,ay,lm,high.eq,high.w2,q6,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q0|⟨q0,q7,j1,f5,g5,g6⟩
   ·rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases hb2 q6 with q1|⟨q1,j0⟩|q1
     ·linarith only[t1,o7,o8,o9,w0,w1,o2,yn,la,high.eq,q6,f1,y2,q2,q1]
     ·linarith only[o7,o8,o9,w0,w1,o2,yn,la,high.eq,q6,f1,y2,q2,q1,j0]
     ·rcases step53 r (21) with q3|q3
      ·linarith only[t1,o7,o8,t4,o2,yn,lm,high.w2,q6,f1,y2,q2,q1,q3]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·exfalso;linarith only[o7,q3,q9]
       ·linarith only[t1,o7,t2,o2,ay,high.eq,high.w5,q6,f1,y2,q0,q2,q1,q9]
    ·rcases hb2 q6 with q1|⟨q1,j0⟩|q1
     ·linarith only[t1,o7,t2,o8,w0,w1,um,ay,high.eq,q6,f1,y2,q8,j5,q1]
     ·linarith only[o7,t2,o8,w0,w1,um,ay,high.eq,q6,f1,y2,q8,j5,q1,j0]
     ·linarith only[t1,o7,t2,um,ay,lm,high.w5,q6,f1,y2,q0,q8,j5,q1]
   ·rcases hb2 q6 with q2|⟨q2,q8⟩|q2
    ·linarith only[t1,o7,t2,w0,w1,o2,yn,high.eq,q6,f1,y2,q0,q7,g6,q2]
    ·linarith only[o7,t2,w0,w1,o2,yn,high.eq,q6,f1,y2,q0,q7,g6,q2,q8]
    ·linarith only[t1,o7,t2,o2,yn,high.eq,high.w2,q6,f1,y2,q0,q7,g6,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q0|⟨q0,q7,j1,f5,g5,g6⟩
   ·rcases hb3 q6 with q2|⟨q2,q8,j5⟩|q2
    ·linarith only[t1,o7,t2,o8,w0,w1,ut,av,yn,la,high.eq,q6,f1,y2,q2]
    ·linarith only[o7,t2,w0,ut,av,yn,lm,la,high.eq,q6,f1,y2,q0,q2,q8]
    ·linarith only[t1,o7,t2,t4,ut,av,yn,lm,high.eq,q6,f1,y2,q0,q2]
   ·rcases hb3 q6 with q2|⟨q2,q8,j5⟩|q2
    ·linarith only[t1,o7,t2,w0,w1,o2,yn,high.eq,q6,f1,y2,q0,q7,g6,q2]
    ·linarith only[o7,t2,o2,yn,high.eq,high.w2,q6,f1,y2,q0,q7,g6,q2,q8]
    ·linarith only[t1,o7,t2,o2,yn,high.eq,high.w2,q6,f1,y2,q0,q7,g6,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[t1,o7,t2,w0,w1,ut,av,yn,lm,la,high.eq,high.w2,q6,f1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem priceAt16Aux73x92:MixRules62 .aux 16 ⟨1000000003000,1000000003000,-17563885107,64421192595,334925619210,-399346811782,46857304476,95249265285,85118135602,10,40531699149,9174875321,-308156309737,48806452047,32558869327,4145855893,4829681627⟩ 8134408674:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t6:=h.oddLimit;have t7:=h.limit;have t8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j9,g1⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1,f5⟩|⟨q0,q7,j1,f5,g5⟩
   ·linarith only[t0,t2,o8,h.q.hs,t8,o5,o2,ut,ue,yn,erz,q4,q5,j9,g1,f5]
   ·linarith only[t0,t2,o8,h.q.hs,o5,o2,ut,ue,yn,erz,q4,q5,j9,g1,f5,g5]
  ·rcases h.zero67 with q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.fix with q1|⟨q1,j0,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t0,t1,t5,o8,t8,o5,t6,av,yn,ay,erz,az,q4,q5,q0,q8,j2]
    ·rcases h.fix with q1|⟨q1,j0,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t0,t1,t5,o8,t7,o5,o2,av,ue,yn,ay,az,q4,q5,q8,j5,j2]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exfalso;linarith only[o6,o8,o9,re,ay,q4,q0,q1,q3]
      ·rcases step53 k (6) with q9|q9
       ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,re,ez,ezr,q4,q5,q0,q8,q3,q9]
       ·linarith only[t0,t1,t5,o7,o8,t8,t7,o5,o2,o4,rb,ezr,q5,q0,q8,q3,q9]
     ·linarith only[t0,t1,t5,o8,t8,o5,t6,av,ue,yn,ay,q4,q5,q0,q8,q1,j0]
     ·linarith only[t0,t1,t5,o8,h.q.hs,t8,t7,o5,re,ut,ay,ezr,q4,q5,q0,q8,q1]
    ·linarith only[t0,t1,t5,o7,o8,t7,o5,o2,o4,yn,rb,ezr,q4,q5,q0,q8,j5]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.uCases with q1|⟨q1,j0,j2,j3,f7⟩
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j6⟩|q3|q3|q3
      ·linarith only[t0,t1,t5,o6,t8,t7,o5,o4,ay,erz,hz.hw,q4,q5,q0,q8,q1,q3]
      ·linarith only[t0,t1,t5,h.q.hs,t8,o5,t6,ut,av,yn,ay,ezr,q4,q5,q0,q8,q3]
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩
       ·linarith only[t0,t1,t5,o6,t8,o5,re,ut,av,ay,az,q4,q5,q0,q8,q3,j7]
       ·linarith only[t0,t1,t5,h.q.hs,t8,o5,t6,ut,av,yn,ay,ezr,q4,q5,q0,q8,j7]
       ·linarith only[t0,t1,t5,o9,t8,ut,ay,ezr,erz,hz.hw,q4,q5,q0,q8,q3,f4,f3]
       ·linarith only[t0,t1,t5,o6,o8,t8,re,ut,ur,ay,erz,q4,q5,q0,q8,q3,f3]
       ·linarith only[t0,t1,t5,o6,o8,t8,re,ut,ay,ezr,hz.hw,q4,q5,q8,q3,f4,f3]
       ·linarith only[t0,t1,t5,o6,o8,t8,re,ut,ur,ay,erz,q4,q5,q0,q8,q3,f3]
       ·linarith only[t0,t1,t5,o6,t8,t6,re,ut,ur,ay,erz,q4,q5,q0,q8,q3,f3]
      ·rcases step53 a (5) with q9|q9
       ·rcases step53 k (3) with j4|j4
        ·linarith only[t0,t1,t5,o6,t8,t7,o5,ut,ay,erz,hz.hw,q4,q5,q8,q1,q3,j4]
        ·rcases step53 r (2) with f0|f0
         ·linarith only[t0,t1,t5,o6,t2,t8,ut,ay,erz,hz.hw,q5,q8,q1,q3,q9,j4,f0]
         ·linarith only[t0,t1,t5,t8,o5,o4,ut,uv,av,ay,az,q4,q5,q8,q3,q9,f0]
       ·linarith only[t0,t1,t5,o8,t8,t7,o5,o4,ut,ay,erz,q4,q5,q8,q1,q3,q9]
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,re,ut,ay,ezr,hz.hw,q4,q5,q8,j6]
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩
       ·linarith only[t0,t1,t5,o8,t8,o5,t6,yn,ay,ezr,az,q4,q5,q8,q3,q9,j7]
       ·linarith only[t0,t1,t5,o8,h.q.hs,t8,o5,o2,t6,av,yn,ay,q4,q5,q8,q3,j7]
       ·linarith only[t0,t1,t5,o6,o8,t8,o5,ut,yn,ay,erz,q4,q5,q8,q3,q9,f4]
       ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o5,o2,yn,ezr,q4,q5,q8,q3,f3]
       ·linarith only[t0,t1,t5,o6,t8,o5,ut,ay,ezr,az,hz.hw,q4,q5,q8,q3,q9,f4]
       ·linarith only[t0,t1,t5,o6,o9,t8,o5,t6,ut,ur,yn,hz.hw,q4,q5,q8,q3,f3]
       ·linarith only[t0,t1,t5,o6,o8,t8,o5,o2,ut,yn,ezr,hz.hw,q4,q5,q8,q3,f3]
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,o2,ut,ay,ezr,erz,q4,q5,q8,q3]
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,o2,ay,ezr,erz,az,q4,q5,q8,q3]
     ·rcases h.fix with q3|⟨q3,j6,f2⟩
      ·exfalso;linarith only[ut,q1,q3]
      ·linarith only[t0,t1,t5,o8,t8,t7,o5,ut,ay,ezr,az,q4,q5,q0,q8,j2,f2]
    ·linarith only[t0,t1,t5,o6,t7,o5,o4,ut,av,ay,erz,hz.hw,q4,q5,q0,q8,j5]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[t0,t1,t5,o6,t8,t7,o5,re,ur,ay,ezr,q4,q5,q0,q7,q8,q1]
     ·linarith only[t0,t1,t5,t8,t7,o5,t6,re,ut,ur,yn,ezr,q4,q5,q7,q8,q1]
     ·linarith only[t0,t1,t5,o6,t8,t7,re,ut,ur,ay,ezr,q4,q5,q0,q7,q8,q1]
     ·linarith only[t0,t1,t5,o6,o9,t8,t7,o5,ut,ay,ezr,hz.hw,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,re,ut,ay,ezr,q4,q5,q8,q1,j0]
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o5,o2,yn,ezr,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,o9,t3,t8,t7,ut,ay,ezr,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,t7,o5,o2,ay,ezr,q4,q5,q0,q8,q1]
    ·linarith only[t0,t1,t5,o6,o8,o5,t6,re,ut,av,ay,q4,q5,q0,q7,q8,j5]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩
     ·linarith only[t0,t1,t5,o6,o8,t8,o5,yn,ay,ezr,az,q4,q5,q0,q8,q1,j0]
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,o4,av,yn,ay,q4,q5,q0,q8,j0]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j6⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[t0,t1,t5,o6,h.q.hs,h.b0,h.so,t8,o5,o2,ur,yn,ay,q4,q5,q0,q8,q3]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,ut,ay,hz.hw,q4,q5,q0,q8,q1,j2,q3]
      ·linarith only[t0,t1,t5,o6,o8,t8,o5,ut,ay,ezr,erz,q4,q5,q0,q8,q1,q3]
      ·linarith only[t0,t1,t5,t8,o5,ut,yn,ay,ezr,erz,hz.hw,q4,q5,q0,q8,j3,q3]
      ·linarith only[t0,t1,t5,o6,t8,o5,ut,ay,ezr,az,hz.hw,q4,q5,q8,q1,j2,q3]
      ·linarith only[t0,t1,t5,o9,t8,o5,ut,yn,ay,hz.hw,q4,q5,q0,q8,q1,j3,q3]
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,o2,ay,ezr,erz,az,q4,q5,q8,q3]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,t7,o5,o2,ay,ezr,q4,q5,q0,q8,j3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j6⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·linarith only[t0,t1,t5,o8,h.q.hs,t8,t7,o5,o2,av,ay,q4,q5,q0,q8,j3,q3]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,ut,ay,ezr,erz,q4,q5,q8,j2,j3,q3]
      ·linarith only[t0,t1,t5,o6,o8,t8,o5,ut,ay,ezr,erz,q4,q5,q8,q1,j3,q3]
      ·linarith only[t0,t1,t5,o6,o8,t8,o5,o2,yn,ay,ezr,erz,q4,q5,q8,j3,q3]
      ·linarith only[t0,t1,t5,o6,t8,o5,ut,av,ay,az,hz.hw,q4,q5,q8,q1,j2,q3]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,o5,ut,yn,erz,q4,q5,q8,q1,j3,q3]
      ·linarith only[t0,t1,t5,o6,o8,t3,t8,o5,ut,ay,erz,q4,q5,q8,q1,j2,q3]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,o5,ut,av,ay,erz,q4,q5,q0,q8,j3]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,o5,ut,av,ay,erz,q4,q5,q0,q8,j3]
    ·linarith only[t0,t1,t5,o6,o8,o5,o2,av,yn,ay,ezr,az,q4,q5,q0,q8,j5]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j0⟩|q1|q1|q1
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o5,ay,ezr,az,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,o4,ut,av,ay,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,o2,ut,ay,ezr,erz,q4,q5,q0,q8,q1]
     ·rcases h.uCases with q3|⟨q3,j6,f2,f8,g2⟩
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o5,ut,ay,erz,q4,q5,q0,q8,q1,q3]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o5,ay,ezr,az,q4,q5,q0,q8,j6]
     ·linarith only[t0,t1,t5,o6,o8,o9,t3,t8,t7,ut,yn,ezr,q4,q5,q8,q1,j0]
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,ut,yn,ay,ezr,hz.hw,q4,q5,q0,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,t7,o5,ut,ay,ezr,erz,q4,q5,q8,q1]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,o5,ut,ay,ezr,erz,az,q4,q5,q8,q1]
    ·linarith only[t0,t1,t5,o8,t3,t7,o5,ut,av,yn,ay,az,q4,q5,q0,q8,j5]
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q2,q8⟩|⟨q2,q8,j5⟩
    ·linarith only[t0,t1,t5,o6,o8,o9,t3,t8,ut,yn,ay,ezr,erz,q4,q5,q0,q8]
    ·linarith only[t0,t1,t5,o8,t3,t7,o5,ut,av,ay,ez,az,q4,q5,q0,q8,j5]
  ·have mixZ:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
    ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,av,ue,yn,ay,az,q4,q5,q7,j0]
     ·linarith only[t0,t1,t5,o7,o8,t8,t7,o5,o2,o4,av,yn,ay,q4,q5,q7,j0]
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o4,ut,av,yn,erz,az,q4,q5,q7,j3]
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,ue,yn,ay,rb,ezr,q4,q5,q7,j3]
     ·linarith only[t0,t1,t5,o8,h.q.hs,t8,o5,ut,ue,ay,erz,az,q4,q5,q7,j2,j3]
     ·linarith only[t0,t1,t5,o8,o9,t8,t7,o5,re,ut,ay,ezr,q4,q5,q7,q2,j3]
     ·linarith only[t0,t1,t5,o8,t8,t7,o5,o4,re,ut,av,ay,ezr,q4,q5,q7,j3]
    ·linarith only[t0,t1,t5,o8,t8,t7,o5,o2,av,ue,yn,ay,az,q4,q5,q7,q8]
    ·linarith only[t0,t1,t5,o6,o8,o9,t8,o5,ut,yn,ezr,erz,az,q4,q5,q7,q2]
  ·have mixZ:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t5,o6,o8,o9,t8,o4,ut,yn,rb,ezr,erz,az,q4,q5,q7]
  ·have mixZ:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1⟩|⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·linarith only[t0,t1,o7,o8,t8,o5,o2,ut,av,ay,kwz,az,q4,q5,q7,j1,q1]
     ·rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩|⟨q9,j7,f4,f3⟩
       ·linarith only[t0,t1,t2,o8,h.b0,h.so,t8,o5,av,uk,ay,q5,q0,q7,j1,q1,q9,j7]
       ·rcases step53 r (4) with j4|j4
        ·linarith only[t0,t1,t2,o8,h.b0,h.so,t8,o5,ut,yn,kwz,q5,q7,j1,q2,q1,j4]
        ·linarith only[t0,t1,t2,t8,o5,ut,yn,ay,q5,q0,q7,j1,q1,q3,q9,j7,j4]
       ·linarith only[t0,t1,o7,h.q.hs,h.b0,h.so,t8,o5,o4,ut,ay,q4,q5,q7,j1,q9,j7,f4]
       ·linarith only[t0,t1,o7,o8,h.q.hs,t8,o5,ut,av,ay,q4,q5,q7,j1,j7,f4,f3]
       ·linarith only[t0,t1,o7,h.q.hs,h.b0,h.so,t8,o5,o4,ut,ay,q4,q5,q7,j1,q9,j7,f4]
       ·linarith only[t0,t1,t2,o8,h.q.hs,t8,o5,ut,av,yn,ay,q5,q7,j1,q1,j7,f3]
       ·linarith only[t0,t1,t2,o8,h.q.hs,t8,o5,ut,av,ay,rb,q5,q7,j1,q1,j7,f3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t0,t1,t2,t8,o5,ut,av,yn,ay,kz,kwz,q5,q7,j1,q1,q3,ve]
    ·rcases h.fix with q1|⟨q1,j0,j2⟩
     ·exfalso;linarith only[q8,q1]
     ·linarith only[t0,t1,o7,h.b0,h.so,t8,o5,o4,uk,ay,kwz,q4,q5,q7,j1,q2,j5,j2]
   ·linarith only[t0,t1,t5,o7,t2,o8,o5,ut,av,uk,yn,ay,kwz,q4,q5,q7,j1]
   ·linarith only[t0,t1,t5,o7,t2,o8,h.b0,h.so,t8,o5,ut,av,yn,ay,kwz,q5,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j9⟩|⟨q4,q5,j9⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·obtain ⟨q2,q8⟩:=jointFarLeft73 mix q4
    rcases splitMultiple53 hb0 (by decide) (-13) with q1|q1
    ·linarith only[t0,t1,t5,o7,o8,h.q.hv.2,t4,t8,o2,o4,ut,uk,yn,hg,q5,q0,q8,q1]
    ·rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
     ·rcases step53 k (-1) with q9|q9
      ·linarith only[t0,t1,t5,o7,t8,o5,o2,o4,av,uk,yn,hg,q5,q0,q8,q1,q3,q9]
      ·linarith only[t0,t1,t5,o7,t8,o5,o2,o4,ut,av,uk,yn,hg,q5,q0,q8,q1,q9]
     ·linarith only[t0,t1,t5,o7,h.q.hv.2,t8,o5,o2,o4,ut,uk,yn,hg,q5,q0,q8,q3,j6]
   ·obtain ⟨q2,q8⟩:=jointFarLeft73 mix q4
    rcases step53 k (6) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (9) with q3|q3
     ·linarith only[t0,t1,t5,o7,o8,t4,w0,w1,t8,o5,o2,av,yn,hg,q5,q0,q8,q1,q3]
     ·rcases step53 k (5) with q9|q9
      ·linarith only[t0,t1,t5,o7,t2,o8,t4,w0,w1,t8,o5,o2,av,yn,hg,q5,q0,q8,q9]
      ·linarith only[t1,t5,o7,t2,o8,w0,w1,t8,o5,o2,ut,av,yn,cm,q5,q0,q8,q3,q9]
    ·rcases step53 r (19) with q3|q3
     ·exfalso;linarith only[t4,hg,q4,q0,q1,q3]
     ·rcases h.bucket hg with q9|⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7⟩
      ·rcases splitGap53 h.q.hp (by decide) (9) with j4|j4
       ·exfalso;linarith only[o7,q3,j4]
       ·linarith only[t1,t5,o7,t2,o8,w0,w1,t8,o5,o2,av,yn,ay,cm,q5,q0,q8,q1,j4]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,t7,o5,o2,o4,av,yn,rb,q5,q0,q8,q9,j7]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,t7,o5,o2,o4,av,yn,rb,q5,q0,q8,q9,j7]
      ·linarith only[t0,t1,t5,o7,o8,t4,h.q.hs,t8,o5,o2,o4,av,yn,hw,q5,q0,q8,q9]
  ·obtain ⟨q0,q7,j1⟩:=jointFarOne73 mix q4 (by decide)
   rcases h.far1 hg more q4 with q2|q2
   ·rcases h.uCases with q1|⟨q1,j0,j2,j3,f7⟩
    ·rcases hf with q3|q3
     ·linarith only[t0,t1,t5,o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hg,q4,q5,j1,q3]
     ·rcases step53 r (17) with q9|q9
      ·linarith only[t0,t1,o7,o8,t4,w0,w1,t8,o5,o2,av,yn,hg,q4,q5,j1,q2,q3,q9]
      ·rcases h.bucket hg with j4|⟨j4,g3⟩|⟨j4,g3⟩|⟨j4,g3⟩
       ·rcases splitGap53 h.q.hp (by decide) (8) with f0|f0
        ·exfalso;linarith only[o7,q9,f0]
        ·linarith only[t1,o7,t2,o8,w0,w1,t8,o5,ut,yn,cm,q4,q5,j1,q2,q1,j4,f0]
       ·linarith only[t0,t1,o7,t2,o8,t4,h.q.hs,t8,o5,o2,av,yn,q4,q5,j1,q2,q3,j4]
       ·linarith only[t1,t5,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,lf,q4,q5,j1,q3,j4,g3]
       ·linarith only[t0,t1,t5,o7,t2,o8,h.q.hs,t8,o5,o2,av,yn,lf,q4,q5,j1,q3,j4]
    ·rcases hf with q3|q3
     ·linarith only[t0,t1,t5,o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hg,q4,q5,j1,q3]
     ·linarith only[t0,t1,o7,t2,o8,w0,w1,t8,o5,av,ay,hg,q4,q5,j1,q2,j0,j2,q3]
   ·linarith only[t1,t5,o7,o8,w0,w1,t8,o5,o4,ut,av,yn,ay,cm,gr,q4,q5,j1,q2]
  ·rcases jointFarTwo73 mix q4 hp (by decide) with ⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases hf with q1|q1
     ·linarith only[t0,t1,t5,o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hg,q4,j9,j1,q1]
     ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
      ·linarith only[t5,o7,t2,o8,w0,t8,o5,ut,av,yn,ay,cm,ef,her,q4,j9,q7,j1,q3]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,rb,hw,j9,j1,q1,q3,j6]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,t7,o5,o2,o4,av,yn,lf,j9,j1,q1,q3,j6]
      ·linarith only[t0,t1,t5,o7,o8,t4,h.q.hs,t8,o5,o2,o4,av,yn,hw,j9,j1,q1,q3]
    ·rcases hf with q1|q1
     ·linarith only[t0,t1,t5,o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hg,q4,j9,j1,q1]
     ·linarith only[t0,t5,o7,t2,o8,w0,t8,o5,av,ay,hg,ef,q4,j9,q7,j1,q8,j5,q1]
   ·rcases h.uCases with q2|⟨q2,q8,j5,j8,f6⟩
    ·rcases hf with q1|q1
     ·linarith only[t0,t1,t5,o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hg,q4,j9,q7,q1]
     ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
      ·linarith only[t1,t5,o7,t2,h.q.hv.2,t8,o5,ut,yn,cm,her,hw,j9,q0,q7,q2,q3]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,rb,hw,j9,q7,q1,q3,j6]
      ·linarith only[t1,t5,o7,o8,h.q.hs,t8,t7,o5,o2,o4,av,yn,lf,j9,q7,q1,q3,j6]
      ·linarith only[t0,t1,t5,o7,o8,t4,h.q.hs,t8,o5,o2,o4,av,yn,hw,j9,q7,q1,q3]
    ·rcases h.fix with q1|⟨q1,j0,j2⟩
     ·exfalso;linarith only[ut,q2,q1]
     ·linarith only[t0,t1,t5,o7,t2,o8,w0,t8,o5,o4,av,ay,ef,gr,her,j9,q0,q7,j2]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,o8,w0,t8,o5,o4,ut,av,yn,ay,cm,ef,gr,her,q4,j9,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,t2,o8,h.q.hs,t8,o5,ut,av,yn,ay,cm,gr,her,q4,q5,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t2:=h.q.hi;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·obtain ⟨q2,q8⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.ha,w0,w1,t8,o5,o2,av,yn,hg,hs,hX,lmu,wax1,q0,q2,q8]
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,h.q.hX,o7,t2,o8,h.q.hs,t8,t7,o5,ut,av,yn,hg,hk,lmu,wax0,wax1,q0,j0]
   ·rcases nu with q0|q0
    ·obtain ⟨q2,q8,j5,j8⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.hs,t8,o5,o2,av,yn,rb,hg,hs,xmu,wax1,wax3,q0,q2,j8]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.hs,t8,t7,o5,ut,av,yn,hg,hk,xmu,wax0,wax1,wax3,q0,j3]
   ·rcases nu with q0|q0
    ·obtain ⟨q2,q8,j5,j8⟩:=mixCell
     linarith only[t0,o7,t2,o8,h.q.hs,t8,o5,o2,av,yn,rb,hg,hs,lmu,xmu,wax3,q0,q2,j8]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     rcases h.uCases with q3|⟨q3,j6,f2,f8,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q9|q9
      ·linarith only[t0,o7,o8,w0,w1,t8,o5,ut,av,yn,ay,hg,hk,lmu,xmu,wax0,wax3,q0,j3,q9]
      ·linarith only[t0,o7,t2,o8,w0,w1,t8,o5,ut,av,yn,ay,hk,lmu,xmu,wax0,wax3,q0,j3,q9]
     ·rcases splitGap53 h.q.hp (by decide) (3) with q9|q9
      ·linarith only[t0,o7,o8,w0,w1,t8,o5,ut,av,ay,hg,hk,lmu,xmu,wax0,wax3,q0,j3,f2,q9]
      ·linarith only[t0,o7,t2,o8,w0,w1,t8,o5,ut,av,ay,hk,lmu,xmu,wax0,wax3,q0,j3,f2,q9]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,h.q.hX,o7,o8,h.q.hs,t8,t7,o5,o2,o4,av,yn,cm,rb,hs,lmu,wax2,q0,j2]
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     rcases nearDiv53 nuq with q3|⟨q3,j6⟩
     ·linarith only[o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,cm,hk,lmu,xmu,q6,wax2,q0,j2,q3]
     ·have q9:=q3
      have j7:=j6
      rcases step53 k (0) with j4|j4
      ·linarith only[h.q.he.1,h.q.hs,w0,w1,t8,o5,o2,ut,ue,yn,cm,hk,q6,wax0,wax1,wax2,j2,j4]
      ·rcases h.vCases with f0|⟨f0,y1,y6,g7,y8,y9⟩
       ·linarith only[o7,t2,t8,o5,o2,ut,ue,yn,cm,hk,q6,wax0,wax1,wax2,j2,j4,f0]
       ·have vr:=hv f0
        linarith only[o7,t2,t8,o5,ut,av,yn,ay,cm,hk,q6,wax0,wax1,wax2,j2,f0,g7,vr]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q2|q2
    ·linarith only[t0,h.q.hL,h.q.hX,o7,o8,h.q.ha,h.q.hs,t8,o5,o2,o4,av,yn,hs,lmu2,q6,y2,y,q0,q2]
    ·linarith only[t0,h.q.hL,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,rb,hs,lmu2,xmu2,q6,y2,y,q0,q2]
   ·rcases nu with q2|q2
    ·linarith only[t0,h.q.hL,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,rb,hs,lmu,xmu,q6,y2,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exfalso;linarith only[q6,q1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,j6⟩
      ·linarith only[o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hk,lmu2,xmu2,q6,y2,y,q0,q2,j0,q3]
      ·linarith only[o7,t2,h.q.hs,w0,w1,t8,o5,ut,ue,yn,rb,hk,xmu2,q6,y2,y,q0,q2,j0,q3]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,j6⟩
      ·linarith only[o7,t2,o8,h.q.hs,t8,t7,o5,ut,av,yn,hk,lmu2,xmu2,y2,y,q0,q2,q1,j0,q3]
      ·rcases nearDiv53 nuq with q9|⟨q9,j7⟩
       ·linarith only[o7,o8,h.q.hs,t8,t7,o5,o4,ut,av,yn,hk,xmu2,y2,y,q0,q2,q1,j0,q3,q9]
       ·rcases step53 k (0) with j4|j4
        ·linarith only[h.q.he.1,h.q.hs,w0,w1,t8,o5,o2,ut,ue,yn,hk,xmu2,y2,y,q1,j0,q3,j6,j7,j4]
        ·rcases h.vCases with f0|⟨f0,y1,y6,g7,y8,y9⟩
         ·linarith only[o7,t2,t8,o5,o2,ut,ue,yn,hk,xmu2,y2,y,q1,j0,q3,j6,j7,j4,f0]
         ·have vr:=hv f0
          linarith only[o7,t2,t8,o5,ut,av,yn,ay,hk,xmu2,y2,y,q1,j0,q3,j6,j7,f0,g7,vr]
     ·linarith only[o7,t2,o8,h.q.hs,t8,t7,o5,ut,av,yn,cm,rb,hk,lmu2,xmu2,y2,y,q0,q2,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[o6,o8,h.q.hv.2,w0,h.so,hg,la,hw,high.eq,wax0]
   ·exfalso;linarith only[o6,o8,h.q.hv.2,w0,h.so,hg,la,hw,high.eq,wax0]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    linarith only[t0,t5,o7,t2,o8,w0,t8,o5,o2,av,ay,hg,la,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q0,q7⟩:=mixCell
    rcases step53 r (14) with q2|q2
    ·linarith only[t0,t1,t5,o7,o8,t4,w0,t8,o5,o2,av,yn,la,high.eq,q6,wax0,wax1,q7,q2]
    ·rcases h.uCases with q1|⟨q1,j0,j2,j3,f7⟩
     ·linarith only[t1,t5,o7,t2,o8,w0,t8,o5,ut,yn,cm,la,high.eq,q6,wax0,wax1,q7,q2,q1]
     ·linarith only[t0,t1,t5,o7,t2,o8,w0,h.so,t8,o5,av,ay,high.eq,q6,wax0,wax1,q7,j0,j2]
   ·obtain ⟨q0,q7,j1,f5⟩:=mixCell
    linarith only[t0,o7,t2,o8,w0,t8,o5,o2,av,yn,ay,hg,lm,la,high.eq,wax1,wax2,wax3,f5]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    rcases step53 r (11) with q2|q2
    ·rcases step53 i (0) with q1|q1
     ·linarith only[t0,t1,o8,t4,w0,t8,o5,o2,av,yn,hg,la,high.eq,wax0,wax1,wax2,j1,q2,q1]
     ·linarith only[t0,t1,o7,o8,w0,h.so,t8,o5,o2,av,yn,hg,la,high.eq,wax0,wax1,wax2,j1,q1]
    ·rcases h.uCases with q1|⟨q1,j0,j2,j3,f7⟩
     ·rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with q9|q9
       ·exfalso;linarith only[o7,q2,q9]
       ·linarith only[t1,o6,t2,t8,o5,ut,yn,ay,cm,high.eq,q6,wax0,wax1,wax2,j1,q1,q3,q9]
      ·rcases step53 r (12) with q9|q9
       ·linarith only[t0,t1,o7,t4,w0,t8,o5,o2,av,yn,hg,la,high.eq,wax0,wax1,wax2,j1,q3,q9]
       ·linarith only[t1,o7,t2,t8,o5,o2,av,ay,cm,high.eq,q6,wax1,wax2,q0,j1,q3,j6,q9]
     ·linarith only[t0,t1,o7,t2,o8,w0,h.so,t8,o5,ut,av,ay,hg,high.eq,wax0,wax1,wax2,j1,j2]
   ·obtain ⟨q0,q7,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8,f6⟩|⟨q2,q8,j5,j8,f6⟩
    ·linarith only[t5,o8,t4,w0,t8,o5,o4,av,yn,cm,lm,la,high.w5,q6,wax0,wax1,wax2,j1,q8]
    ·rcases splitGap53 h.q.hp (by decide) (4) with q1|q1
     ·linarith only[t5,o8,t4,t8,o5,ut,av,yn,cm,high.eq,q6,wax0,wax1,wax2,j1,j5,j8,q1]
     ·rcases step53 a (0) with q3|q3
      ·linarith only[t5,o8,t8,ut,av,yn,cm,ie,lm,high.eq,q6,wax0,wax1,wax2,j1,j8,q1,q3]
      ·rcases step53 i (0) with q9|q9
       ·linarith only[t5,o8,t8,ut,av,yn,cm,high.eq,q6,wax0,wax1,wax2,j1,q8,j5,j8,q3,q9]
       ·linarith only[t0,t5,o7,o8,t8,o5,ut,yn,cm,high.eq,wax0,wax1,wax2,j1,q2,j5,q3,q9]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·rcases h.highCash64 high with ⟨q3,j6⟩|q3|⟨q3,j6,f2,f8⟩|⟨q3,j6,f2,f8⟩
      ·linarith only[t5,o7,t2,t8,o5,av,yn,ay,cm,lm,high.w5,q6,wax0,wax1,wax2,j1,j5,j6]
      ·rcases step53 i (0) with q9|q9
       ·rcases step53 k (13) with j4|j4
        ·linarith only[t5,o8,t8,ut,ay,cm,lm,high.w2,high.w5,q6,wax0,wax1,wax2,j1,q2,j8,q9,j4]
        ·linarith only[t5,o7,t2,t8,ut,ay,cm,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q2,j8,q3,j4]
       ·linarith only[t5,o7,t8,o5,ut,av,yn,cm,lm,high.w2,q6,wax0,wax1,wax2,j1,q8,j8,q9]
      ·linarith only[t5,o8,t8,o5,ut,av,yn,cm,high.eq,high.w5,q6,wax0,wax1,wax2,j1,j6,f2,f8]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q9|q9
       ·linarith only[t5,o7,t8,o5,ut,ay,cm,lm,high.w2,high.w5,wax0,wax1,wax2,j1,q2,j6,f8,q9]
       ·linarith only[t5,t2,t8,o5,ut,ay,cm,high.eq,high.w5,q6,wax0,wax1,wax2,j1,q2,q1,f8,q9]
     ·linarith only[t5,o7,t2,t8,o5,ut,av,ay,cm,high.eq,high.w2,q6,wax0,wax1,wax2,j1,j8,q1]
    ·linarith only[t5,o8,t8,o5,o2,av,yn,cm,ie,lm,high.w5,q6,wax0,wax1,wax2,j1,j8,f6]
    ·linarith only[t5,o8,t8,o5,o2,av,yn,cm,ie,lm,high.w5,q6,wax0,wax1,wax2,j1,j8,f6]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q0,q7⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8,f6⟩|⟨q2,q8,j5,j8,f6⟩
     ·linarith only[t1,t5,o8,t4,h.q.hs,t8,o5,o4,av,yn,cm,lm,high.w5,q6,wax0,wax1,q7,q8]
     ·linarith only[t1,t5,o7,o8,t4,t8,o5,ut,av,yn,cm,lm,high.w5,q6,wax0,wax1,q7,j8]
     ·linarith only[t1,t5,o7,h.q.hv.2,t8,o5,o4,ut,av,yn,cm,lm,high.w5,q6,wax0,y7,q7,j8]
     ·linarith only[t1,t5,o8,t8,o5,o2,av,ay,cm,lm,high.w5,q6,wax0,y7,q7,q8,j8,f6]
     ·linarith only[t1,t5,o6,o8,t4,t8,o5,ut,av,yn,cm,lm,high.w5,q6,wax0,wax1,q7,j8]
    ·obtain ⟨q0,q7⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8⟩|⟨q2,q8,j5,j8,f6⟩|⟨q2,q8,j5,j8,f6⟩
     ·linarith only[t1,t5,o8,t4,h.q.hs,t8,o5,o4,av,yn,cm,lm,high.w5,q6,wax1,ge8,q7,q8]
     ·linarith only[t1,t5,o7,o8,t4,t8,o5,ut,av,yn,cm,lm,high.w5,q6,wax1,ge8,q7,j8]
     ·linarith only[t1,t5,o7,t8,o5,o2,o4,ut,av,yn,cm,lm,high.w5,q6,wax1,ge8,q7,j8]
     ·linarith only[t1,t5,o8,t8,o5,o2,o4,av,ay,cm,lm,high.w5,q6,wax1,ge8,q7,q8,f6]
     ·linarith only[t1,t5,o8,t4,t8,o5,o4,ut,av,yn,cm,lm,high.w5,q6,wax1,ge8,q7,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,t2,o8,t4,h.q.hs,t8,o5,o2,av,yn,lm,high.eq,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,t2,o8,h.q.hs,w0,t8,o5,o2,av,yn,lm,la,high.eq,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,o8,h.q.hs,t8,o5,o2,o4,av,yn,cm,lm,lb,high.eq,f1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem pay71ScoreEarly60x117z10:MixRules62 .aux 16 ⟨10598995443,4799499222,-5082333272,1903621035,1827251388,-1750952677,-516506612,0,788762890,682317879,0,60000006000,-1718921110,397020723,149984257,7565531,11526881⟩ 66170104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.q.he.1;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j9,g1⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1,f5⟩|⟨q0,q7,j1,f5,g5⟩
   ·linarith only[t0,t2,o8,h.q.hs,t9,h.so,t8,un,ut,ezr,kz,q5,j9,g1,f5]
   ·linarith only[t0,t2,o8,h.q.hs,t9,h.so,un,ut,ezr,kz,q5,j9,g1,f5,g5]
  ·have mixZ:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩|⟨q0,q7,j1⟩
   ·linarith only[t0,t1,t5,o6,t2,o8,t9,t8,un,ut,ezr,erz,q4,q5,q7]
   ·linarith only[t0,t1,t5,o6,t2,o8,t9,un,ut,ezr,erz,q4,q5,q7,j1]
  ·have mixZ:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t5,o6,t2,h.q.hr,t9,t8,un,ut,ezr,erz,q4,q5,q7]
  ·have mixZ:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t5,o6,t2,h.q.hr,t9,t8,un,ut,ezr,erz,q4,q5,q7]
  ·have mixZ:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1⟩|⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
    ·exfalso;linarith only[o8,ez,kwz,q4,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·linarith only[t0,t1,t2,t9,h.so,t8,un,ut,kwz,q5,q0,q7,j1,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q3|⟨q3,j6⟩
      ·linarith only[t0,t1,t2,t9,t8,h.pay.pole.1,q5,q0,q7,j1,q1,j3,f9,ve,q3]
      ·linarith only[t0,t1,t2,t9,t8,h.pay.pole.1,kz,q4,q5,q7,j1,q1,f9,ve,j6]
   ·linarith only[t0,t1,t5,t2,t9,h.so,un,ut,ez,kz,kwz,q4,q5,q7,j1]
   ·linarith only[t0,t1,t5,t2,t9,h.so,t8,un,ut,ez,kz,kwz,q5,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.q.he.2;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j9⟩|⟨q4,q5,j9⟩|⟨q4,q5⟩
  ·obtain ⟨q0,q7⟩:=jointFarLeft73 mix q4
   rcases hf with q2|q2
   ·linarith only[t1,t5,o7,t2,h.q.hK,t9,w1,t8,un,ut,uv,cm,hg,q5,q7,q2]
   ·linarith only[t1,t5,o7,t2,h.q.ha,t9,w1,t8,un,ut,av,cm,hg,q4,q5,q7,q2]
  ·rcases h.far1 hg more q4 with q0|q0
   ·obtain ⟨q2,q8,j5⟩:=jointFarOne73 mix q4 (by decide)
    rcases hf with q1|q1
    ·linarith only[t1,o7,t2,t9,w1,t8,un,ut,uv,cm,hg,q4,q5,q0,j5,q1]
    ·rcases step53 w (14) with q3|q3
     ·linarith only[t1,o7,t2,t9,w1,t8,un,ut,av,cm,hg,q4,q5,q0,j5,q1,q3]
     ·linarith only[t1,o7,t2,h.q.hv.1,h.q.ha,t9,w1,t8,un,ut,cm,q4,q5,q0,j5,q1,q3]
   ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
    ·exfalso;linarith only[q0,q2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,gr,q4,q5,q0,q8,j2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,gr,q4,q5,q2,q8,j2]
    ·rcases hf with q1|q1
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,q4,q5,q2,q8,q1,f2]
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,t5,o7,t2,h.q.ha,t9,w1,t8,un,ut,av,q4,q5,q2,q8,q1,f2]
  ·rcases jointFarTwo73 mix q4 hp (by decide) with ⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases hf with q2|q2
    ·linarith only[t5,o7,t2,t9,w1,t8,un,ut,uv,cm,hg,q4,j9,q7,j1,q2]
    ·linarith only[t5,o7,t2,t9,w1,t8,un,ut,av,cm,hg,her,j9,q0,q7,j1,q2]
   ·linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,j9,q0,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,q4,j9,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,q4,q5,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o7:=h.q.he.2;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,t4,t9,w1,t8,un,ut,av,hg,hk,hL,hX,wax1,q0,q1,j0]
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,t9,w1,t8,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,j0]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,t4,t9,w1,t8,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,t9,w1,t8,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,j3]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,t4,t9,w1,t8,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·rcases step53 w (5) with q9|q9
      ·linarith only[t0,o7,h.q.hv.2,t9,t8,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,j3,q3,q9]
      ·exfalso;linarith only[o7,h.q.hv.1,h.q.hv.2,hs,q3,q9]
     ·rcases step53 w (4) with q9|q9
      ·linarith only[t0,t2,t9,t8,un,ut,uv,ie,hk,q6,wax1,wax2,wax3,j3,q3,q9]
      ·rcases h.vCases with j4|⟨j4,g3,g8,g9,y4,y3⟩
       ·rcases step53 k (2) with f0|f0
        ·linarith only[t0,h.q.hv.1,h.q.hv.2,w1,t8,un,ut,ie,hk,q6,wax1,wax2,wax3,j3,q3,f0]
        ·linarith only[t0,h.q.he.1,t2,t9,t8,un,ut,hk,q6,wax1,wax2,wax3,j3,q3,j4,f0]
       ·have vr:=hv j4
        rcases step53 k (4) with f0|f0
        ·exfalso;linarith only[q9,g9,f0]
        ·linarith only[t0,o7,t2,t9,t8,o2,hk,q6,wax1,wax2,wax3,j3,q9,j4,y3,f0]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,o7,t2,t9,w1,t8,un,ut,av,ue,hk,rv,lmu,xmu,q6,wax2,q0,j2]
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,t2,h.q.hs,t9,w1,t8,re,un,ut,hk,rv,q6,wax0,wax1,wax2,j2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q2|q2
    ·linarith only[o7,t2,t4,t9,w1,t8,un,ut,av,cm,hs,hX,lmu2,xmu2,q6,y2,y,q0,q2]
    ·linarith only[o7,t2,t4,t9,w1,t8,re,un,ut,av,cm,hk,lmu2,xmu2,q6,y2,y,q0,q2]
   ·rcases nu with q2|q2
    ·linarith only[o7,t2,t9,w1,t8,re,un,ut,av,cm,hk,rv,lmu,xmu,q6,y2,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o7,t2,t9,w1,t8,re,un,ut,hk,rv,lmu2,xmu2,q6,y2,y,q0,q2,j0]
     ·rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
      ·rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·linarith only[o7,t2,t9,w1,t8,un,ut,hk,lmu2,xmu2,y2,y,q0,q2,q1,j0,q3,q9]
       ·linarith only[t2,h.q.hr,h.q.hs,t9,t8,un,ut,ue,hk,xmu2,y2,y,q2,q1,j0,q3,q9,j7]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·linarith only[o7,t2,t9,w1,t8,o2,hk,lmu2,xmu2,y2,y,q0,q2,q1,j0,q3,g0,q9]
       ·linarith only[o7,t2,t9,w1,t8,o2,hk,xmu2,y2,y,q2,q1,j0,q3,g0,vr,q9,j7]
     ·linarith only[o7,t2,t9,w1,t8,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,q0,q2,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[o8,o9,t4,h.b0,w1,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o8,o9,t4,h.b0,w1,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    linarith only[t0,t5,o8,o9,w1,t8,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q0,q7⟩:=mixCell
    linarith only[t0,t1,t5,t2,t4,t9,w1,t8,un,ut,av,hg,la,high.eq,wax0,wax1,q7]
   ·obtain ⟨q0,q7,j1,f5⟩:=mixCell
    linarith only[t0,t2,t4,t9,w1,t8,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,f5]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
    ·linarith only[t0,t1,o7,o8,t9,t8,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,j1,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·rcases h.highCash64 high with ⟨q3,j6⟩|q3|⟨q3,j6,f2,f8⟩|⟨q3,j6,f2,f8⟩
      ·linarith only[t0,t1,o6,t2,t9,w1,t8,av,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,q3]
      ·linarith only[t0,t1,o6,t2,t9,t8,un,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·exfalso;linarith only[ay,j6,q9]
       ·rcases step53 r (12) with j4|j4
        ·exfalso;linarith only[o8,h.b0,w1,hg,ie,high.eq,wax0,q2,j6,j4]
        ·linarith only[t0,t1,o7,t2,t9,w1,t8,o2,ut,q6,wax0,wax1,wax2,j1,q1,j4]
      ·linarith only[t0,t1,t2,t9,w1,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,f2]
     ·linarith only[t0,t1,t2,t9,t8,o2,ie,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,j0,f9]
   ·obtain ⟨q0,q7,j1,_⟩:=mixCell
    rcases h.vCases with q2|⟨q2,q8,j5,j8,f6,g4⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3,f7⟩|⟨q1,j0,j2,j3,f7⟩
     ·linarith only[t0,t5,o7,t2,t4,t9,t8,av,lm,high.eq,q6,wax0,wax1,wax2,j1,q2,q1]
     ·rcases step53 k (13) with q3|q3
      ·rcases step53 r (10) with q9|q9
       ·exfalso;linarith only[o8,o9,t4,hg,lm,high.eq,j0,q9]
       ·linarith only[t0,t5,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,j0,j2,q3,q9]
      ·linarith only[t0,t5,t2,t4,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,j2,q3]
     ·rcases step53 k (13) with q3|q3
      ·exfalso;linarith only[o7,lm,high.eq,q6,wax0,q2,j0,q3]
      ·linarith only[t0,t5,o7,t2,t4,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q3]
     ·linarith only[t0,t5,o6,t9,t8,o2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,j1,q2,j0]
     ·linarith only[t0,t5,o6,t9,t8,o2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,j1,q2,j0]
    ·linarith only[t0,t5,o7,t2,t9,t8,o2,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q2,q8,g4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q0,q7⟩:=mixCell
     linarith only[t0,t1,t5,o7,t2,t9,t8,un,ut,av,lm,high.eq,high.w2,q6,wax0,y7,q7]
    ·obtain ⟨q0,q7⟩:=mixCell
     linarith only[t0,t1,t5,o7,t2,t9,t8,un,ut,av,lm,high.eq,high.w2,q6,wax1,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,av,lm,la,high.eq,high.w2,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,av,lm,la,high.eq,high.w2,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,av,lm,la,high.eq,high.w2,q6,f1,y,y2]
theorem pay71ScoreEarly60x117z3:MixRules62 .aux 16 ⟨28428476341,13714239670,-14909548853,5837151819,5658361580,-5622249210,-1589824253,0,2543382926,3403514939,0,60000006000,-5313880431,1283102802,428569896,1737991,42959569⟩ 213850450:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.q.he.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j9,g1⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1,f5⟩|⟨q0,q7,j1,f5,g5⟩
   ·linarith only[t0,t2,h.q.hv.1,t3,t9,t8,un,ut,ezr,erz,kz,q5,j9,g1,f5]
   ·linarith only[t0,t2,h.q.hv.1,t3,t9,un,ut,ezr,erz,kz,q5,j9,g1,f5,g5]
  ·have mixZ:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩|⟨q0,q7,j1⟩
   ·linarith only[t0,t1,t5,o6,t2,t3,t9,t8,un,ut,ezr,erz,q4,q5,q7]
   ·linarith only[t0,t1,t5,o6,t2,t3,t9,un,ut,ezr,erz,q4,q5,q7,j1]
  ·have mixZ:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t5,o6,t2,t3,t9,t8,un,ut,ezr,erz,q4,q5,q7]
  ·have mixZ:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7⟩
   ·linarith only[t0,t1,t5,o6,t2,t3,t9,t8,un,ut,ezr,erz,q4,q5,q7]
  ·have mixZ:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q7,j1⟩|⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,q4,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·linarith only[t0,t1,t2,h.q.hK,t9,h.so,t8,un,ut,q5,q0,q7,j1,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q3|⟨q3,j6⟩
      ·linarith only[t0,t1,t2,t9,t8,h.pay.pole.1,q5,q0,q7,j1,q1,j3,f9,ve,q3]
      ·linarith only[t0,t1,t2,t9,t8,h.pay.pole.1,kz,q4,q5,q7,j1,q1,f9,ve,j6]
   ·linarith only[t0,t1,t5,h.q.he.2,t2,t9,un,ut,ez,kz,kwz,q4,q5,q7,j1]
   ·linarith only[t0,t1,t5,h.q.he.2,t2,t9,t8,un,ut,ez,kz,kwz,q5,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.q.he.2;have o8:=h.q.hv.1;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j9⟩|⟨q4,q5,j9⟩|⟨q4,q5⟩
  ·obtain ⟨q0,q7⟩:=jointFarLeft73 mix q4
   rcases hf with q2|q2
   ·linarith only[t1,t5,o7,t2,h.q.hK,t9,w1,t8,un,ut,uv,cm,hg,q5,q7,q2]
   ·linarith only[t1,t5,o7,t2,o8,t4,t9,w1,t8,un,ut,cm,hg,q4,q5,q7,q2]
  ·rcases h.far1 hg more q4 with q0|q0
   ·obtain ⟨q2,q8,j5⟩:=jointFarOne73 mix q4 (by decide)
    rcases hf with q1|q1
    ·linarith only[t1,o7,t2,t9,w1,t8,un,ut,uv,cm,hg,q4,q5,q0,j5,q1]
    ·rcases step53 w (14) with q3|q3
     ·linarith only[t1,o7,t2,t9,w1,t8,un,ut,av,cm,hg,q4,q5,q0,j5,q1,q3]
     ·rcases h.bucket hg with q9|⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7⟩
      ·linarith only[h.q.hc,t1,o7,t2,o8,t9,w1,t8,un,ut,q4,q5,q0,j5,q3,q9]
      ·linarith only[t1,o7,t2,o8,t4,t9,w1,t8,un,ut,q4,q5,q0,j5,q1,q9,j7]
      ·linarith only[t1,o7,t2,o8,t4,t9,w1,t8,un,ut,q4,q5,q0,j5,q1,q9,j7]
      ·linarith only[t1,o7,t2,o8,t4,t9,w1,t8,un,ut,q4,q5,q0,j5,q1,q9,j7]
   ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
    ·exfalso;linarith only[q0,q2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,gr,q4,q5,q0,q8,j2]
    ·obtain ⟨q1,j0,j2⟩:=jointFarOne73 mix q4 (by decide)
     linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,gr,q4,q5,q2,q8,j2]
    ·rcases hf with q1|q1
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,t5,o7,t2,t9,w1,t8,un,ut,uv,q4,q5,q2,q8,q1,f2]
     ·obtain ⟨q3,j6,f2⟩:=jointFarOne73 mix q4 (by decide)
      linarith only[t1,t5,o7,t2,o8,t4,t9,w1,t8,un,ut,q4,q5,q2,q8,q1,f2]
  ·rcases jointFarTwo73 mix q4 hp (by decide) with ⟨q0,q7,j1⟩|⟨q0,q7⟩
   ·rcases hf with q2|q2
    ·linarith only[t5,o7,t2,t9,w1,t8,un,ut,uv,cm,hg,q4,j9,q7,j1,q2]
    ·linarith only[t5,t2,t9,w1,t8,un,ut,av,cm,ie,ef,her,q4,j9,q7,j1,q2]
   ·linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,j9,q0,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,q4,j9,q7]
  ·obtain ⟨q0,q7⟩:=jointFarRest73 mix q4 (by decide) (by decide)
   linarith only[t1,t5,o7,t2,t9,t8,un,ut,uv,cm,gr,her,hw,q4,q5,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,o8,t4,t9,w1,t8,un,ut,hg,hk,hL,hX,wax1,q0,q1,j0]
    ·have q2:=q0
     obtain ⟨q1,j0⟩:=mixCell
     linarith only[t0,o7,t2,t9,w1,t8,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,j0]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o8,t4,t9,w1,t8,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,t9,w1,t8,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,j3]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     linarith only[t0,o7,t2,o8,t4,t9,w1,t8,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,j3]
    ·have q2:=q0
     obtain ⟨q1,j0,j2,j3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·rcases step53 w (5) with q9|q9
      ·linarith only[t0,o7,h.q.hv.2,t9,t8,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,j3,q3,q9]
      ·exfalso;linarith only[o7,o8,h.q.hv.2,hs,q3,q9]
     ·rcases step53 w (4) with q9|q9
      ·linarith only[t0,t2,t9,t8,un,ut,uv,ie,hk,q6,wax1,wax2,wax3,j3,q3,q9]
      ·rcases h.vCases with j4|⟨j4,g3,g8,g9,y4,y3⟩
       ·rcases step53 k (2) with f0|f0
        ·linarith only[t0,o8,w1,t8,un,ut,ie,hk,hs,q6,wax1,wax2,wax3,j3,q3,f0]
        ·linarith only[t0,h.q.he.1,t2,t9,t8,un,ut,hk,q6,wax1,wax2,wax3,j3,q3,j4,f0]
       ·have vr:=hv j4
        linarith only[t0,o7,t2,t9,w1,t8,o2,hk,q6,wax1,wax2,wax3,j3,q9,j4,y3]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,t2,h.q.hr,t4,t9,w1,t8,re,un,ut,hk,rv,lmu,xmu,q6,wax2,q0,j2]
    ·have q2:=q0
     obtain ⟨q1,j0,j2⟩:=mixCell
     linarith only[t0,t2,h.q.hr,t9,w1,t8,re,un,ut,hk,rv,q6,wax0,wax1,wax2,j2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q2|q2
    ·linarith only[o7,t2,o8,t4,t9,w1,t8,un,ut,cm,hk,hL,hX,lmu2,q6,y2,y,q0,q2]
    ·linarith only[o7,t2,t4,t9,w1,t8,re,un,ut,av,cm,hk,lmu2,xmu2,q6,y2,y,q0,q2]
   ·rcases nu with q2|q2
    ·linarith only[o7,t2,t4,t9,w1,t8,re,un,ut,av,cm,hk,lmu,xmu,q6,y2,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exfalso;linarith only[q6,q1]
     ·linarith only[o7,t2,t9,w1,t8,un,ut,ue,hk,rv,lmu2,xmu2,q6,y2,y,q0,q2,j0]
     ·rcases h.vCases with q3|⟨q3,j6,f2,f8,g2,g0⟩
      ·rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·linarith only[o7,t2,t9,w1,t8,un,ut,hk,lmu2,xmu2,y2,y,q0,q2,q1,j0,q3,q9]
       ·linarith only[t2,h.q.hr,h.q.hs,t9,t8,un,ut,ue,hk,xmu2,y2,y,q2,q1,j0,q3,q9,j7]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·linarith only[o7,t2,t9,w1,t8,o2,hk,lmu2,xmu2,y2,y,q0,q2,q1,j0,q3,g0,q9]
       ·linarith only[o7,t2,t9,w1,t8,o2,hk,xmu2,y2,y,q2,q1,j0,q3,g0,vr,q9,j7]
     ·linarith only[o7,t2,t9,w1,t8,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,q0,q2,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f1⟩|⟨q6,f1⟩|⟨q6,f1⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[o8,h.q.hv.2,t4,h.b0,w1,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o8,h.q.hv.2,t4,h.b0,w1,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    linarith only[t0,t5,o8,t4,w1,t8,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q0,q7⟩:=mixCell
    linarith only[t0,t1,t5,t2,o8,t4,t9,w1,t8,un,ut,hg,la,high.eq,wax0,wax1,q7]
   ·obtain ⟨q0,q7,j1,f5⟩:=mixCell
    linarith only[t0,t2,o8,t4,t9,w1,t8,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,f5]
   ·obtain ⟨q0,q7,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
    ·linarith only[t0,t1,o7,o8,t9,t8,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,j1,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j2,j3,f7,f9⟩
     ·rcases h.highCash64 high with ⟨q3,j6⟩|q3|⟨q3,j6,f2,f8⟩|⟨q3,j6,f2,f8⟩
      ·linarith only[t0,t1,o6,t2,t9,w1,t8,av,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,q3]
      ·linarith only[t0,t1,o6,t2,t9,t8,un,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·exfalso;linarith only[ay,j6,q9]
       ·rcases step53 r (12) with j4|j4
        ·exfalso;linarith only[o8,h.b0,w1,hg,ie,high.eq,wax0,q2,j6,j4]
        ·linarith only[t0,t1,o7,t2,t9,w1,t8,o2,ut,q6,wax0,wax1,wax2,j1,q1,j4]
      ·linarith only[t0,t1,t2,t9,w1,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,f2]
     ·linarith only[t0,t1,t2,t9,t8,o2,ie,high.eq,q6,wax0,wax1,wax2,j1,q2,q1,j0,f9]
   ·obtain ⟨q0,q7,j1,_⟩:=mixCell
    rcases h.vCases with q2|⟨q2,q8,j5,j8,f6,g4⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3⟩|⟨q1,j0,j2,j3,f7⟩|⟨q1,j0,j2,j3,f7⟩
     ·linarith only[t0,t5,o6,t2,t9,t8,av,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·rcases step53 k (13) with q9|q9
       ·rcases step53 r (10) with j4|j4
        ·exfalso;linarith only[o8,h.q.hv.2,t4,hg,lm,high.eq,j0,j4]
        ·linarith only[t0,t5,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,j2,q3,q9,j4]
       ·linarith only[t0,t5,o7,t2,t4,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q9]
      ·linarith only[t0,t5,o6,t2,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,j0,q3]
     ·rcases step53 k (13) with q3|q3
      ·exfalso;linarith only[o7,lm,high.eq,q6,wax0,q2,j0,q3]
      ·linarith only[t0,t5,o7,t2,t4,t9,t8,o2,ut,high.eq,q6,wax0,wax1,wax2,j1,q2,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exfalso;linarith only[o8,ay,ie,lm,high.eq,j0,q3]
      ·rcases step53 p (71) with q9|q9
       ·linarith only[t0,t5,o8,t9,t8,o2,ut,ya,ie,lm,high.eq,q6,wax0,wax1,wax2,j1,j3,q3,q9]
       ·rcases step53 w (22) with j4|j4
        ·exfalso;linarith only[o6,ya,hg,high.eq,j0,q3,j4]
        ·linarith only[t0,t5,o6,t2,t9,t8,o2,ut,lm,high.eq,q6,wax0,wax1,wax2,j1,q2,j4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exfalso;linarith only[o8,ay,ie,lm,high.eq,j0,q3]
      ·rcases step53 p (71) with q9|q9
       ·linarith only[t0,t5,o8,t9,t8,o2,ut,ya,ie,lm,high.eq,q6,wax0,wax1,wax2,j1,j3,q3,q9]
       ·rcases step53 w (22) with j4|j4
        ·exfalso;linarith only[o6,ya,hg,high.eq,j0,q3,j4]
        ·linarith only[t0,t5,o6,t2,t9,t8,o2,ut,lm,high.eq,q6,wax0,wax1,wax2,j1,q2,j4]
    ·linarith only[t0,t5,o7,t2,t9,t8,o2,high.eq,high.w2,q6,wax0,wax1,wax2,j1,q2,q8,g4]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q0,q7⟩:=mixCell
     linarith only[t0,t1,t5,o7,t2,t9,t8,un,ut,av,lm,high.eq,high.w2,q6,wax0,y7,q7]
    ·obtain ⟨q0,q7⟩:=mixCell
     linarith only[t0,t1,t5,o7,t2,t9,t8,un,ut,av,lm,high.eq,high.w2,q6,wax1,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,t2,t4,t9,w1,t8,un,ut,lm,la,high.eq,high.w2,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,t2,t4,t9,w1,t8,un,ut,lm,la,high.eq,high.w2,q6,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[t1,t5,t2,t4,t9,w1,t8,un,ut,lm,la,high.eq,high.w2,q6,f1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
