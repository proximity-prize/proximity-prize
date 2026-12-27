import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.JoinPrices73more44a29fd2
set_option Elab.async false
set_option linter.all false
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
theorem pay71ScoreEarly60x1170q0:MixRules62 .aux 16 ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o7:=h.q.hX;have t0:=h.cz;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,j6,f6⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q5,q9,f0⟩|⟨q0,q5,q9,f0,g3⟩
   ·linarith only[o2,o4,o0,t1,t3,t0,un,ut,ezr,erz,q3,q8,j6,f6,f0]
   ·linarith only[o2,o4,o0,t1,t3,un,ut,ezr,erz,q3,q8,j6,f6,f0,g3]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q5⟩|⟨q0,q5,q9⟩
   ·linarith only[o2,o3,o7,h.q.he.1,o4,o0,t1,t0,un,ut,ezr,erz,q3,q8,q5]
   ·linarith only[o2,o3,o7,h.q.he.1,o4,o0,t1,un,ut,ezr,erz,q3,q8,q5,q9]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q5⟩
   ·linarith only[o2,o3,o7,o4,o0,h.q.hr,t1,t0,re,un,ut,erz,q3,q8,q5]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q5⟩
   ·linarith only[o2,o3,o7,o4,o0,h.q.hr,t1,t0,re,un,ut,erz,q3,q8,q5]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q0,q5,q9⟩|⟨q0,q5,q9⟩|⟨q0,q5⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
    ·exfalso;linarith only[o0,ez,kwz,q3,q1]
    ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3⟩
     ·rcases h.vCases with q6|⟨q6,j7,j8,f2,f7,f3⟩
      ·rcases h.uCases with q4|⟨q4,j4,f4,f8,f9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
        ·exfalso;linarith only[q2,q4,j2]
        ·linarith only[o2,o3,y9,o4,t2,t3,t0,un,q8,q0,q5,q9,q1,q6,j2]
       ·linarith only[o2,o3,y9,o4,t1,t0,uk,q3,q8,q5,q9,q1,q2,q6,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       exfalso;linarith only[q2,f7]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
      ·rcases h.vCases with q4|⟨q4,j4,f4,f8,f9,g4⟩
       ·rcases step53 w (0) with j2|j2
        ·linarith only[o2,o3,o4,h.q.hK,t1,t0,y3,ut,q8,q0,q5,q9,q1,q4,j2]
        ·linarith only[o2,o3,o0,h.q.hK,t3,t0,y3,ut,ay,ez,q8,q5,q9,q1,q7,q6,j2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[o2,o3,o4,t1,t0,y3,kz,q3,q8,q5,q9,q1,q4,g4,ve]
      ·rcases step53 w (0) with q4|q4
       ·rcases h.vCases with j2|⟨j2,g0,g5,g6,g7,g1⟩
        ·linarith only[o2,o3,o4,t1,t0,y3,ut,kwz,q8,q0,q5,q9,q1,q4,j2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j2
         exfalso;linarith only[ya,q6,g0]
       ·rcases step53 k (0) with j2|j2
        ·linarith only[o2,o3,o0,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q4,j2]
        ·linarith only[o2,o3,t2,t1,t3,t0,y3,ut,ez,q3,q8,q5,q9,q4,j2]
     ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q7,j1]
     ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q7,j1]
     ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q7,j1]
     ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q7,j1]
     ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,ez,q3,q8,q5,q9,q7,j1]
   ·linarith only[o2,o3,o7,y9,o4,o0,t1,un,ut,kz,kwz,q3,q8,q5,q9]
   ·linarith only[o2,o3,o7,y9,o4,o0,t1,t0,un,ut,kz,kwz,q8,q0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.q.he.2;have o0:=h.q.hv.1;have o3:=h.q.hL;have o4:=h.q.hi;have o6:=h.q.ha;have o7:=h.q.hX;have t0:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j6⟩|⟨q3,q8,j6⟩|⟨q3,q8⟩
  ·obtain ⟨q0,q5⟩:=jointFarLeft73 mix q3
   rcases hf with q1|q1
   ·linarith only[o3,o7,y9,o4,h.q.hK,h.bi,t3,t0,un,ut,uv,cm,hg,q8,q5,q1]
   ·linarith only[o3,o7,y9,o4,o0,o6,t2,t3,t0,un,ut,cm,hg,q3,q8,q5,q1]
  ·rcases h.far1 hg more q3 with q0|q0
   ·obtain ⟨q1,j5,j9⟩:=jointFarOne73 mix q3 (by decide)
    rcases hf with q2|q2
    ·linarith only[o3,y9,o4,t2,t3,t0,un,ut,uv,cm,hg,q3,q8,q0,j9,q2]
    ·rcases step53 w (14) with q6|q6
     ·linarith only[o3,y9,o4,h.bi,t3,t0,un,ut,av,cm,hg,q3,q8,q0,j9,q2,q6]
     ·rcases h.bucket hg with q4|⟨q4,j4⟩|⟨q4,j4⟩|⟨q4,j4⟩
      ·linarith only[h.q.hc,o3,y9,o0,t2,t3,t0,un,ut,her,q3,q8,q0,j9,q6,q4]
      ·linarith only[o3,y9,o4,o0,o6,t2,t3,t0,un,ut,q3,q8,q0,j9,q2,q4,j4]
      ·linarith only[o3,y9,o4,o0,o6,t2,t3,t0,un,ut,q3,q8,q0,j9,q2,q4,j4]
      ·linarith only[o3,y9,o4,o0,o6,t2,t3,t0,un,ut,q3,q8,q0,j9,q2,q4,j4]
   ·rcases h.bucket hg with q1|⟨q1,j5⟩|⟨q1,j5⟩|⟨q1,j5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q2,q7,j1⟩:=jointFarOne73 mix q3 (by decide)
     linarith only[o3,o7,y9,o4,t2,t3,t0,un,ut,uv,gr,q3,q8,q0,j5,j1]
    ·obtain ⟨q2,q7,j1⟩:=jointFarOne73 mix q3 (by decide)
     linarith only[o3,o7,y9,o4,t2,t3,t0,un,ut,uv,gr,q3,q8,q1,j5,j1]
    ·rcases hf with q2|q2
     ·obtain ⟨q6,j7,j8⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[o3,o7,y9,o4,t2,t3,t0,un,ut,uv,q3,q8,q1,j5,q2,j8]
     ·obtain ⟨q6,j7,j8⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[o3,o7,y9,o4,o0,o6,t2,t3,t0,un,ut,q3,q8,q1,j5,q2,j8]
  ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q0,q5,q9⟩|⟨q0,q5⟩
   ·rcases hf with q1|q1
    ·linarith only[o7,y9,o4,t2,t3,t0,un,ut,uv,cm,hg,q3,j6,q5,q9,q1]
    ·linarith only[o7,o4,t2,t3,t0,un,ut,av,cm,hg,ef,her,q3,j6,q5,q9,q1]
   ·linarith only[o3,o7,y9,o4,h.bi,t0,un,ut,uv,cm,gr,her,hw,j6,q0,q5]
  ·obtain ⟨q0,q5⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   linarith only[o3,o7,y9,o4,h.bi,t0,un,ut,uv,cm,gr,her,hw,q3,j6,q5]
  ·obtain ⟨q0,q5⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   linarith only[o3,o7,y9,o4,h.bi,t0,un,ut,uv,cm,gr,her,hw,q3,q8,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o2:=h.q.hc;have o4:=h.q.hi;have o6:=h.q.ha;have t0:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,q7⟩:=mixCell
     linarith only[o2,y9,o4,o0,o6,t2,t3,t0,un,ut,hg,hk,hL,hX,wax1,q0,q2,q7]
    ·have q1:=q0
     obtain ⟨q2,q7⟩:=mixCell
     linarith only[o2,y9,o4,t2,t3,t0,un,ut,uv,hg,hk,hL,hX,wax1,q0,q2,q7]
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,q7,j1,j3⟩:=mixCell
     linarith only[o2,y9,o4,o0,o6,t2,t3,t0,un,ut,hg,hk,wax1,wax2,wax3,q0,q2,j3]
    ·have q1:=q0
     obtain ⟨q2,q7,j1,j3⟩:=mixCell
     linarith only[o2,y9,o4,t2,t3,t0,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q2,j3]
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,q7,j1,j3⟩:=mixCell
     linarith only[o2,y9,o4,o0,o6,t2,t3,t0,un,ut,hg,hk,wax1,wax2,wax3,q0,q2,j3]
    ·have q1:=q0
     obtain ⟨q2,q7,j1,j3⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
     ·rcases step53 w (5) with q4|q4
      ·linarith only[o2,y9,h.bi,t0,un,ut,hg,ie,hk,wax1,wax2,wax3,q0,q2,j3,q6,q4]
      ·exfalso;linarith only[y9,o0,h.q.hv.2,hs,q6,q4]
     ·rcases step53 w (4) with q4|q4
      ·linarith only[o2,o4,h.bi,t0,un,ut,uv,ie,hk,j0,wax1,wax2,wax3,j3,q6,q4]
      ·rcases h.vCases with j2|⟨j2,g0,g5,g6,g7,g1⟩
       ·rcases step53 k (2) with f5|f5
        ·linarith only[o2,o0,t3,t0,un,ut,ie,hk,hs,j0,wax1,wax2,wax3,j3,q6,f5]
        ·linarith only[o2,h.q.he.1,o4,h.bi,t0,un,ut,hk,j0,wax1,wax2,wax3,j3,q6,j2,f5]
       ·have vr:=hv j2
        linarith only[o2,y9,h.q.hv.2,t2,t3,t0,y3,hk,j0,wax1,wax2,wax3,j3,q4,j2,g1]
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,q7,j1⟩:=mixCell
     linarith only[o2,y9,o4,o6,t2,t3,t0,un,ut,av,ue,hk,lmu,xmu,j0,wax2,q0,j1]
    ·have q1:=q0
     obtain ⟨q2,q7,j1⟩:=mixCell
     linarith only[o2,o4,h.q.hs,t2,t3,t0,re,un,ut,hk,rv,j0,wax0,wax1,wax2,j1]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·linarith only[y9,o4,o0,o6,t2,t3,t0,un,ut,cm,hk,hL,hX,lmu2,j0,y2,y,q0,q1]
    ·linarith only[y9,o4,o0,o6,t2,t3,t0,re,un,ut,cm,hk,lmu2,xmu2,j0,y2,y,q0,q1]
   ·rcases nu with q1|q1
    ·linarith only[y9,o4,o6,t2,t3,t0,re,un,ut,av,cm,hk,lmu,xmu,j0,y2,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
     ·exfalso;linarith only[j0,q2]
     ·linarith only[y9,o4,t2,t3,t0,re,un,ut,hk,rv,lmu2,xmu2,j0,y2,y,q0,q1,q7]
     ·rcases h.vCases with q6|⟨q6,j7,j8,f2,f7,f3⟩
      ·rcases nearDiv53 nuq2 with q4|⟨q4,j4⟩
       ·linarith only[y9,o4,t2,t3,t0,un,ut,hk,lmu2,xmu2,y2,y,q0,q1,q2,q7,q6,q4]
       ·linarith only[o4,h.q.hr,h.q.hs,h.bi,t0,re,un,ut,hk,xmu2,y2,y,q1,q2,q7,q6,q4,j4]
      ·have vr:=hv q6
       rcases nearDiv53 nuq2 with q4|⟨q4,j4⟩
       ·linarith only[y9,o4,t2,t3,t0,y3,hk,lmu2,xmu2,y2,y,q0,q1,q2,q7,q6,f3,q4]
       ·linarith only[y9,o4,t2,t3,t0,y3,hk,xmu2,y2,y,q1,q2,q7,q6,f3,vr,q4,j4]
     ·linarith only[y9,o4,t2,t3,t0,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,q0,q1,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y8:=h.q.he.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o6:=h.q.ha;have o7:=h.q.hX;have t0:=h.cz;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f1⟩|⟨j0,f1⟩|⟨j0,f1⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[o0,o1,o6,t2,t3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o0,o1,o6,t2,t3,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q5,q9⟩:=mixCell
    linarith only[o2,o7,o0,o6,t2,t3,t0,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q9]
   ·obtain ⟨q0,q5⟩:=mixCell
    linarith only[o2,o3,o7,o4,o0,o6,t2,t3,t0,un,ut,hg,la,high.eq,wax0,wax1,q5]
   ·obtain ⟨q0,q5,q9,f0⟩:=mixCell
    linarith only[o2,o4,o0,o6,t2,t3,t0,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,f0]
   ·obtain ⟨q0,q5,q9⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q1|q1
    ·rcases step53 i (0) with q2|q2
     ·exfalso;linarith only[y9,o0,o6,t2,hg,la,high.eq,wax0,q1,q2]
     ·rcases step53 r (10) with q6|q6
      ·exfalso;linarith only[o0,o1,o6,t2,t3,hg,high.eq,wax0,q6]
      ·rcases step53 k (9) with q4|q4
       ·exfalso;linarith only[o0,o1,t2,t3,wax0,q6,q4]
       ·linarith only[o2,o3,y9,o1,t1,t0,un,ut,j0,wax1,wax2,q0,q9,q2,q6,q4]
    ·rcases h.vCases with q2|⟨q2,q7,j1,j3,g2,g8⟩
     ·rcases h.highCash64 high with ⟨q6,j7⟩|q6|⟨q6,j7,j8,f2⟩|⟨q6,j7,j8,f2⟩
      ·rcases h.uCases with q4|⟨q4,j4,f4,f8,f9⟩
       ·linarith only[o2,o3,y8,o4,t2,t3,t0,j0,wax0,wax1,wax2,q9,q1,q2,q6,q4]
       ·linarith only[o2,o3,y9,o4,o0,t2,t3,t0,um,hg,high.eq,wax0,wax1,wax2,q9,q6,f4]
      ·linarith only[o2,o3,y8,o4,t1,t0,un,ut,high.eq,j0,wax0,wax1,wax2,q9,q1,q2,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·exfalso;linarith only[ay,j7,q4]
       ·rcases step53 r (12) with j2|j2
        ·exfalso;linarith only[o0,t2,t3,hg,ie,high.eq,wax0,q1,j7,j2]
        ·linarith only[o2,o3,y9,o4,t2,t3,t0,y3,ut,j0,wax0,wax1,wax2,q9,q2,j2]
      ·linarith only[o2,o3,o4,t2,t3,t0,y3,ut,high.eq,j0,wax0,wax1,wax2,q9,q1,q2,j8]
     ·linarith only[o2,o3,o4,t1,t0,y3,ie,high.eq,j0,wax0,wax1,wax2,q9,q1,q2,q7,g8]
   ·obtain ⟨q0,q5,q9,_⟩:=mixCell
    rcases h.vCases with q1|⟨q1,j5,j9,y0,y1,g9⟩
    ·rcases h.mains60 high with ⟨q2,q7⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3⟩|⟨q2,q7,j1,j3,g2⟩|⟨q2,q7,j1,j3,g2⟩
     ·linarith only[o2,o7,y9,o4,o6,t1,t0,av,lm,high.eq,j0,wax0,wax1,wax2,q9,q1,q2]
     ·rcases step53 k (13) with q6|q6
      ·rcases step53 r (10) with q4|q4
       ·exfalso;linarith only[o0,o1,o6,hg,lm,high.eq,q7,q4]
       ·linarith only[o2,o7,t1,t0,y3,ut,high.eq,j0,wax0,wax1,wax2,q9,q1,q7,j1,q6,q4]
      ·linarith only[o2,o7,y9,o4,o6,t1,t0,y3,ut,high.eq,j0,wax0,wax1,wax2,q9,q1,q6]
     ·rcases step53 k (13) with q6|q6
      ·exfalso;linarith only[y9,lm,high.eq,j0,wax0,q1,q7,q6]
      ·linarith only[o2,o7,y9,o4,o6,t1,t0,y3,ut,high.eq,j0,wax0,wax1,wax2,q9,q1,q6]
     ·linarith only[o2,o7,y8,t1,t0,y3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q9,q1,q7]
     ·linarith only[o2,o7,y8,t1,t0,y3,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q9,q1,q7]
    ·linarith only[o2,o7,y9,o4,t1,t0,y3,high.eq,high.w2,j0,wax0,wax1,wax2,q9,q1,j5,g9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q0,q5⟩:=mixCell
     linarith only[o2,o3,o7,y9,o4,t1,t0,un,ut,av,lm,high.eq,high.w2,j0,wax0,y7,q5]
    ·obtain ⟨q0,q5⟩:=mixCell
     linarith only[o2,o3,o7,y9,o4,t1,t0,un,ut,av,lm,high.eq,high.w2,j0,wax1,ge8,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o3,o7,o4,o0,o6,t2,t0,un,ut,lm,la,high.eq,high.w2,j0,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o3,o7,o4,o0,o6,t2,t0,un,ut,lm,la,high.eq,high.w2,j0,f1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[o3,o7,o4,t2,t3,t0,un,ut,av,lm,la,high.eq,high.w2,j0,f1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
