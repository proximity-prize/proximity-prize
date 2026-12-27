import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem F128Mass73x260m0:RulesB72 .f 128 ⟨149225245565713710332311450999124480,134291854209268632033403341552176128,-113266563130163878798534637042675200,5990325568567741247250669875025972,81506943996724788463031359472240588,-87497269565292529710282029347266560,5990325568567741247250669875025972,0,25556778437677209943610363065834178,0,3410769644248665991429809339842560,0,-59789072638918007657083867080053954,0,4054792307499121810619537813568902,254418959859001002240463665057752,1426888217644817246929477494353503⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y1:=h.q.hv.1;have y2:=h.q.hv.2;have y3:=h.q.hc;have y4:=h.q.hL;have y5:=h.q.hi;have y6:=h.q.hr;have y9:=h.q.hX;have o0:=h.oddLimit;have o1:=h.limit;have o3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y3,y5,o3,g7,re,un,ezr,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
   ·linarith only[y3,y4,y9,y1,y2,o3,g7,ut,ez,az,hz.hw,boost0,boost1,t0,y0,q2]
   ·linarith only[y3,y4,y9,y2,o3,o1,g7,re,ezr,erz,az,boost0,boost1,t0,y0,q9]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j1,q7⟩|⟨q1,q5,j1,q7⟩|⟨q1,q5,j1,q7⟩|⟨q1,q5,j1,q7⟩|⟨q1,q5,j1,q7⟩
    ·linarith only[y3,y4,y9,y2,o3,o1,g7,re,ezr,erz,az,boost0,boost1,t0,y0,q5]
    ·linarith only[y3,y4,y9,o3,o1,g7,ue,rb,ez,ezr,boost0,boost1,t0,y0,q2,q5]
    ·linarith only[y3,y4,y9,g8,y1,y6,o3,o1,ut,ur,erz,boost0,t0,y0,q1,q7]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[y3,y4,y9,o3,o1,g7,ue,rb,ez,ezr,boost0,boost1,t0,y0,q2,q0]
     ·linarith only[y3,y4,y9,g8,y1,o3,o1,ut,ur,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[y3,y4,y9,g8,y1,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q8]
     ·linarith only[y3,y4,y9,g8,y6,o3,ut,av,ur,erz,boost0,t0,y0,q1,q7,q0]
     ·linarith only[y3,y4,y9,g8,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q7,q0]
     ·linarith only[y3,y4,y9,g8,y6,o3,o1,o0,ut,yn,ezr,erz,boost0,t0,y0,q1,q0]
    ·linarith only[y3,y4,y9,g9,o3,re,ut,av,erz,az,boost0,t0,y0,q1,j1,q7]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[y3,y4,y9,g9,y5,y6,o3,o1,ez,ezr,boost0,t0,y0,q2,q0]
     ·linarith only[y3,y4,y9,g8,y5,y1,o3,o1,ut,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[y3,y4,y9,g8,y1,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q8]
     ·linarith only[y3,y4,y9,g8,y6,o3,o0,ut,av,yn,erz,boost0,t0,y0,q1,q7,q0]
     ·linarith only[y3,y4,y9,g8,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q7,q0]
     ·linarith only[y3,y4,y9,g8,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q7,q0]
    ·rcases h.zero67 with q0|q0|q0|⟨q0,q8⟩|q0|q0|q0
     ·linarith only[q1,q0]
     ·linarith only[y3,y4,y9,g9,y5,y6,o3,o1,ez,ezr,boost0,t0,y0,q2,q0]
     ·linarith only[y3,y4,y9,g8,y5,y1,o3,o1,ut,ezr,erz,boost0,t0,y0,q1,q0]
     ·linarith only[y3,y4,y9,g8,y5,y1,y6,o3,o1,ezr,erz,boost0,t0,y0,q8]
     ·linarith only[y3,y4,y9,g8,y6,o3,ut,av,ur,erz,boost0,t0,y0,q1,q7,q0]
     ·linarith only[y3,y4,y9,g8,y6,o3,o1,ur,ezr,erz,boost0,t0,y0,q7,q0]
     ·linarith only[y3,y4,y9,g8,o3,o1,o0,ur,yn,ezr,erz,boost0,t0,y0,q7,q0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q2|⟨q2,q9,j2⟩
   ·rcases h.neg hz with q1|⟨q1,q5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·linarith only[y3,y4,y9,g9,o3,g7,ut,ez,kwz,boost0,tf,y0,q2,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[y3,y4,y9,g9,h.b0,h.so,g7,g6,ut,av,kwz,boost0,boost1,y0,q1,q3]
      ·rcases h.vCases with q6|⟨q6,j7,f4,f1,f5,f6⟩
       ·linarith only[y3,y4,y9,y5,o3,g7,ut,boost0,y0,q2,q0,q3,q6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[y3,y4,y9,h.b0,h.so,g7,g6,av,boost0,tf,y0,q1,j7,f1,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·linarith only[y3,y4,y9,g9,o3,g7,ut,ez,kwz,boost0,tf,y0,q2,q0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[y3,y4,y9,g9,h.q.ha,o3,h.so,g7,g6,uv,ez,kwz,boost0,y0,q3]
      ·rcases h.vCases with q6|⟨q6,j7,f4,f1,f5,f6⟩
       ·linarith only[y3,y4,y9,y5,o3,g7,ut,boost0,y0,q2,q0,q3,q6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        rcases splitGap53 h.q.hp (by decide) (16) with j8|j8
        ·linarith only[tf,q5,q6,ve,j8]
        ·linarith only[y3,y4,y9,g8,y5,y2,o3,h.so,g6,av,boost0,y0,q3,j7,j8]
   ·rcases h.uCases with q1|⟨q1,q5,j1,q7,j9⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·linarith only[y1,ez,kwz,tf,q0]
     ·rcases h.neg hz with q3|⟨q3,j4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·linarith only[q2,q1,q6]
       ·linarith only[y3,y4,y9,g9,h.q.ha,h.b0,h.so,g7,un,ez,kwz,boost1,y0,j2,q0,q6]
      ·linarith only[y3,y4,y9,h.q.ha,o3,g7,ez,kwz,boost0,boost1,y0,q9,j2,q1,q0,q3]
    ·linarith only[y3,y4,y9,o3,g7,uv,uk,ez,kwz,boost0,boost1,tf,y0,j2,q1,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.floor;have g7:=h.pay.pos;have g9:=h.q.he.2;have y4:=h.q.hL;have y9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j3⟩|⟨j6,j3⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,y4,y9,g9,h.q.ha,h.q.hs,h.b0,h.so,g7,g6,av,hg,boost0,j3,q2,q1]
    ·linarith only[h.q.hc,y4,y9,g9,h.bi,h.so,g7,g6,uv,av,hg,lf,boost0,boost1,j3,q2,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,y4,y9,g9,h.q.hi,h.q.ha,h.b0,h.so,g7,g6,av,hg,boost0,j6,j3,q1]
    ·linarith only[h.q.hc,y4,y9,g9,h.q.hv.2,h.b0,h.so,g7,g6,av,hg,boost0,j6,j3,q2,q1]
  ·linarith only[y4,y9,g9,h.q.hi,h.bi,h.so,g7,g6,uv,av,cm,gr,her,boost0,j6,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.floor;have g7:=h.pay.pos;have g9:=h.q.he.2;have y2:=h.q.hv.2;have y3:=h.q.hc;have y5:=h.q.hi;have o3:=h.bi;have o5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[y3,g9,h.q.ha,h.q.hs,o3,o5,g7,g6,av,hg,hs,boost0,lmu,xmu,wax0,wax1,q2]
    ·linarith only[y3,g9,o3,o5,g7,g6,uv,av,rb,hg,hk,hX,boost0,boost1,lmu,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[y3,g9,h.q.ha,h.q.hs,o3,o5,g7,g6,av,hg,hs,boost0,xmu,wax0,wax1,wax3,q2]
    ·linarith only[y3,g9,o3,o5,g7,g6,uv,av,rb,hg,hk,boost0,boost1,xmu,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[y3,g9,h.q.ha,h.q.hs,o3,o5,g7,g6,av,hg,hs,boost0,lmu,xmu,wax0,wax3,q2]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·rcases h.fix with q0|⟨q0,q8,f7⟩
      ·linarith only[y3,g9,y2,o3,g7,ut,hg,hk,boost0,lmu,xmu,wax0,wax3,q2,q1,q0]
      ·rcases h.cash67 with q3|⟨q3,j4⟩
       ·linarith only[q0,q3]
       ·rcases step53 k (20) with q6|q6
        ·linarith only[y3,g9,y2,h.b0,o5,g7,ut,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2,q6]
        ·linarith only[y3,g9,y2,o3,um,av,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,q2,q1,j4,q6]
     ·linarith only[y5,y2,o3,g7,uv,cm,hk,boost0,q4,wax1,wax2,wax3,q1]
   ·rcases nu with q2|q2
    ·linarith only[y3,g9,h.q.hv.1,y2,h.q.hK,o5,h.limit,g6,av,cm,hs,rv,boost0,lmu,xmu,wax2,q2]
    ·rcases h.vCases with q1|⟨q1,q5,j1,q7,j9,f2⟩
     ·linarith only[y5,o3,g7,ue,cm,hk,boost0,q4,wax0,wax1,wax2,q1]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q0|⟨q0,q8⟩
      ·linarith only[g9,o3,o5,g7,g6,av,cm,hk,rv,boost0,q4,wax0,wax1,wax2,q2,q5,q0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·linarith only[g9,rv,q1,q3]
       ·linarith only[y5,y2,o3,g7,av,cm,hk,boost0,q4,wax1,wax2,q5,q0,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[g9,y5,y2,h.q.hr,h.q.ha,h.q.hs,o3,g7,av,cm,hs,boost0,lmu,xmu,q4,y,q2]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[g9,o3,o5,g7,g6,uv,av,cm,rb,hk,boost0,boost1,lmu,xmu,q4,y,q2,q1]
    ·rcases h.bucket hg with q0|⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8⟩
     ·linarith only[q4,q0]
     ·linarith only[g9,o3,o5,g6,re,ut,av,rb,hk,rv,boost0,boost1,xmu,q4,y,q1,q5,q8]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f8,f9,g0⟩
      ·linarith only[y5,o3,g7,ue,hk,boost0,xmu,y,q1,q5,q0,q8,q3]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·linarith only[g9,rv,q3,q6]
       ·linarith only[y5,y2,o3,g7,av,hk,boost0,xmu,y,q1,q5,q0,q8,j4,q6]
     ·linarith only[g9,y5,o3,o5,g6,re,ut,av,cm,hk,rv,boost0,boost1,xmu,y,q1,q5,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.floor;have g7:=h.pay.pos;have g9:=h.q.he.2;have y2:=h.q.hv.2;have y3:=h.q.hc;have y4:=h.q.hL;have y5:=h.q.hi;have y8:=h.q.ha;have y9:=h.q.hX;have o3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y3,g9,y8,h.q.hs,h.b0,h.so,g7,g6,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[y3,y4,g9,h.q.hs,h.b0,g7,g6,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[y3,y9,g9,h.q.hs,h.b0,g7,g6,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·rcases step53 r (116) with q2|q2
    ·rcases h.vCases with q1|⟨q1,q5,j1,q7,j9,f2⟩
     ·rcases step53 r (115) with q0|q0
      ·linarith only[y3,y4,y9,g9,h.q.hv.1,y8,h.b0,g7,av,hg,la,high.eq,boost0,wax0,wax1,q0]
      ·rcases h.uCases with q3|⟨q3,j4,f3,f8,f9⟩
       ·linarith only[y4,y9,g9,y5,o3,g7,cm,boost0,q4,wax0,wax1,q1,q0,q3]
       ·linarith only[y3,y4,y9,g9,h.q.hv.1,h.b0,h.so,g7,av,hg,high.eq,boost0,wax0,wax1,q2,f3]
     ·linarith only[hg,high.eq,wax0,q2,q5,q7]
    ·linarith only[y4,y9,g9,y5,y2,o3,g7,uv,cm,boost0,q4,wax0,wax1,q2]
   ·linarith only[y3,g9,y8,h.q.hs,h.b0,g7,g6,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[y3,y4,g9,y5,y2,h.b0,g7,un,av,hg,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q2,q9⟩|⟨q2,q9,j2,j0⟩|⟨q2,q9,j2,j0⟩|⟨q2,q9,j2,j0,f0⟩|⟨q2,q9,j2,j0,f0⟩
    ·linarith only[y3,y9,g9,y8,o3,g7,av,lm,high.w2,high.w5,boost0,boost1,q4,wax0,wax1,wax2,q9]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[y9,g9,y2,y8,o3,ut,cm,high.eq,boost0,q4,wax0,wax1,wax2,q2,q9,j0,q1]
     ·rcases h.vCases with q0|⟨q0,q8,f7,g1,g2,g3⟩
      ·rcases step53 b (0) with q3|q3
       ·linarith only[y9,g9,y8,av,cm,high.eq,high.w2,boost0,q4,wax0,wax1,wax2,j2,j0,q1,q3]
       ·linarith only[y3,y9,g9,y8,o3,av,cm,lm,boost0,wax0,wax1,wax2,q1,q0,q3]
      ·linarith only[y9,g9,o3,av,cm,high.eq,high.w2,boost0,q4,wax0,wax1,wax2,j2,j0,q1,q8]
    ·rcases h.vCases with q1|⟨q1,q5,j1,q7,j9,f2⟩
     ·rcases step53 r (85) with q0|q0
      ·linarith only[y3,y9,g9,y8,o3,av,hg,lm,high.w2,boost0,wax0,wax1,wax2,q9,j0,q0]
      ·linarith only[y9,g9,y5,o3,ut,cm,lm,high.eq,boost0,q4,wax0,wax1,wax2,q2,j0,q1,q0]
     ·linarith only[y9,g9,y5,o3,av,cm,high.eq,high.w2,boost0,q4,wax0,wax1,wax2,j0,q1,q5]
    ·linarith only[y9,y2,y8,o3,av,cm,lm,high.w2,high.w5,boost0,q4,wax0,wax1,wax2,j0,f0]
    ·linarith only[y9,y2,o3,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,q4,wax0,wax1,wax2,j0,f0]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y4,y9,g9,y2,y8,o3,g6,av,cm,lm,high.w2,high.w5,boost0,q4,wax0,y7]
    ·linarith only[y4,y9,g9,y2,y8,o3,g6,av,cm,lm,high.w2,high.w5,boost0,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,h.q.hs,g7,g6,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,q4,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,h.q.hs,g7,g6,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,q4,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y4,y9,g9,h.q.hs,h.limit,g7,g6,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,j5,y]
