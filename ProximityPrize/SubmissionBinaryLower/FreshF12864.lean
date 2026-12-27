import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshF128_0_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨186878661,174679378,-164059230,38677442,96880393,-69617485,-9998628,0,31514509,32775786,2466274,37147963,-70269260,4741,4436303,0,1750803⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ezr,kz,t0,l0,y0]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ezr,erz,t0,y0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,hmin,ez,ezr,t0,y0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,t0,y0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,erz,az,t0,y0,q0,q3]
   ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
    ·rcases h.noGPay with q4|⟨q4,j2⟩|q4
     ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q4]
     ·exfalso;linarith only[q0,q4]
     ·rcases step53 k (35) with q7|q7
      ·rcases step53 p (479) with q5|q5
       ·rcases step53 e (0) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,t0,y0,q0,q3,q1,q7,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,t0,y0,q0,q3,q7,q5,q8]
       ·rcases step53 e (0) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,t0,y0,q0,q3,q1,q7,q8]
        ·rcases splitMultiple53 h.hd (by decide) (8) with j0|j0
         ·rcases step53 k (34) with j5|j5
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,t0,y0,q0,q3,q1,j5]
          ·rcases splitMultiple53 hb0 (by omega) (1) with f1|f1
           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,re,ut,y0,q0,q1,q5,q8,j0,j5,f1]
           ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,hmin,hz.hw,q7,f1]
         ·exfalso;linarith only[h.q.hv.1,ez,erz,t0,q7,q8,j0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
       ·rcases splitMultiple53 hb0 (by omega) (1) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,re,ut,y0,q0,q3,q1,q4,q7,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,y0,q0,q3,q1,q4,q8]
       ·rcases step53 k (40) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,t0,y0,q0,q3,q1,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,t0,y0,q0,q3,q1,q4,q8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,hmin,t0,y0,q3,q1,j1,j6,ve,vr]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,hmin,ez,ezr,t0,y0,q3]
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases h.vCases with q0|⟨q0,q6,q9,q3,f2,f4⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,kwz,tf,y0,q0,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,kz,kwz,tf,y0,q0,f4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have y8:=h.q.he.2;have o2:=h.q.hL;have o3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j3⟩|⟨j4,j3⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,y8,o3,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,un,av,hmin,hg,j3,q0,q1]
    ·linarith only[h.q.hc,o2,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,hmin,hg,j4,j3,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,y8,o3,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,av,hmin,hg,j4,j3,q1]
    ·linarith only[h.q.hc,o2,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,hmin,hg,j4,j3,q1]
  ·linarith only[o2,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,cm,hmin,ie,gr,her,j4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.hv.1,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,lmu,wax0,wax1,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hmin,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.hv.1,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[o1,y8,o3,o0,t2,t3,o9,y5,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.hv.1,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[o1,y8,o0,t2,t3,o9,y5,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
      ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,ie,hk,q2,wax1,wax3,q1,q4]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q7|q7
       ·linarith only[o1,y8,o0,t2,t3,o9,y5,um,ut,hg,hk,lmu,wax0,wax3,q0,q4,q7]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q5|q5
        ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,ie,hk,q2,wax1,wax3,q7,q5]
        ·rcases splitGap53 h.q.hp (by decide) (39) with q8|q8
         ·linarith only[o1,y8,o0,t2,t3,o9,y5,um,ut,hg,hk,lmu,wax0,wax3,q0,q5,q8]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j0|j0
          ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,ie,hk,q2,wax1,wax3,q8,j0]
          ·rcases splitGap53 h.q.hp (by decide) (43) with j5|j5
           ·linarith only[o1,y8,o0,t2,t3,o9,y5,um,ut,hg,hk,lmu,wax0,wax3,q0,j0,j5]
           ·rcases splitMultiple53 h.hd (by decide) (11) with f1|f1
            ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,ie,hk,q2,wax1,wax3,j5,f1]
            ·rcases splitGap53 h.q.hp (by decide) (47) with f5|f5
             ·linarith only[o1,y8,o0,t2,t3,o9,y5,um,ut,hg,hk,lmu,wax0,wax3,q0,f1,f5]
             ·rcases splitMultiple53 h.hd (by decide) (12) with f6|f6
              ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,ie,hk,q2,wax1,wax3,f5,f6]
              ·linarith only[o1,y8,o3,o0,t2,t3,o9,y5,ut,uv,hg,hk,lmu,wax0,wax3,q0,f6]
   ·linarith only[o1,o3,h.q.hs,h.bi,t3,o9,y5,y2,ut,ue,hmin,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y8,o3,h.q.ha,t2,t3,o9,y5,y2,un,av,ue,cm,hmin,hk,lmu,q2,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j1⟩
    ·linarith only[y8,o3,t2,t3,o9,y5,y2,un,uv,cm,hmin,hk,lmu,q2,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·exfalso;linarith only[hmin,q2,q4]
     ·linarith only[o3,t2,t3,o9,y5,y2,ut,ue,hmin,hk,rv,q2,y,q0,q1,j1,j2]
     ·linarith only[o3,t2,t3,o9,y5,y2,ut,ue,cm,hmin,hk,rv,y,q0,q1,j1,q4]
     ·linarith only[o3,t2,t3,o9,y5,re,ut,ue,cm,hmin,hk,rv,y,q0,q1,j1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.bi;have t2:=h.b0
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
  rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y9,h.q.hv.2,o5,t2,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y9,h.q.hv.2,o5,t2,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o1,y9,t2,o9,y5,y2,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o1,o2,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[o1,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith only[o1,o2,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3,f2⟩|⟨q0,q6,q9,q3,f2⟩
    ·linarith only[o1,o3,t1,o9,y4,uv,av,hmin,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q6]
    ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q4|q4
      ·linarith only[o1,y6,o3,t1,o9,ut,hmin,high.eq,q2,wax0,wax1,wax2,q0,q6,q3,q1,q4]
      ·rcases splitMultiple53 hkpe (by decide) (27) with q7|q7
       ·linarith only[o1,y8,y9,o5,t1,o9,ut,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q3,q4,q7]
       ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
        ·exfalso;linarith only[y8,wax0,q4,q7,q5]
        ·rcases step53 p (454) with q8|q8
         ·rcases splitMultiple53 hgre (by decide) (0) with j0|j0
          ·linarith only[o1,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3,q1,q5,q8,j0]
          ·linarith only[o1,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q9,q3,q1,q5,j0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
          ·rcases splitMultiple53 hgre (by decide) (0) with j5|j5
           ·linarith only[o1,y6,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q1,q8,j0,j5]
           ·linarith only[o1,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q9,q1,q8,j0,j5]
          ·linarith only[o1,o3,o5,t1,o9,ut,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q3,q1,j0]
     ·linarith only[o1,y8,o3,t1,o9,y2,hmin,high.eq,high.w2,q2,wax0,wax1,wax2,q3,q1,j1,j6]
    ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
     ·rcases step53 r (85) with q4|q4
      ·exfalso;linarith only[y8,o5,hmin,hg,lm,q6,q1,q4]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
       ·linarith only[o1,y8,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q4,q7]
       ·rcases splitMultiple53 hrp (by decide) (-25) with q5|q5
        ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
         ·exfalso;linarith only[y8,o5,lm,high.eq,high.w2,q2,q6,q5,q8]
         ·rcases splitMultiple53 hgre (by decide) (1) with j0|j0
          ·linarith only[o1,y8,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q8,j0]
          ·exfalso;linarith only[y8,o5,lm,high.eq,high.w2,q6,j0]
        ·linarith only[o1,y8,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q7,q5]
     ·exfalso;linarith only[y8,o3,high.w2,q9,q1,j1]
    ·linarith only[o1,y6,y9,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
    ·linarith only[o1,y6,y9,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o1,o2,y8,y9,t1,o9,y4,un,ut,av,hmin,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[o1,o2,y8,h.q.hv.2,t1,o9,y2,y4,ut,av,hmin,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,cm,hmin,lm,la,high.eq,high.w2,q2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
theorem freshF128_1_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,hmin,ez,ezr,erz,az,hz.hw,t0,y0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,hmin,ez,ezr,t0,y0,q0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,erz,t0,y0,q0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ue,hmin,erz,t0,y0,q9,q3]
   ·rcases h.noGPay with q1|⟨q1,j1⟩|q1
    ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases step53 w (-3) with q4|q4
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,t0,y0,q3,q1,q4]
     ·rcases step53 p (479) with q7|q7
      ·rcases h.vCases with q5|⟨q5,f7,g2,g3,g5,g6⟩
       ·rcases step53 a (3) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,t0,y0,q0,q3,q4,q7,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,t0,y0,q0,q3,q4,q5,q8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exfalso;linarith only[h.q.he.1,h.q.hv.2,hmin,t0,q3,q4,q7,q5,f7,vr]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
       ·rcases step53 k (34) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,y0,q3,q8]
        ·rcases splitMultiple53 hb0 (by omega) (1) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,y0,q4,q7,q5,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,y0,q3,q4,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,q3,q4,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,t0,y0,q3]
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,hmin,tf,y0,q0,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q4|⟨q4,j2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,j8,j6,ve,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,j6,ve,q4,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have y8:=h.q.he.2;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j3⟩|⟨j4,j3⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,un,av,hmin,hg,j3,q0,q1]
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,hmin,hg,j4,j3,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,av,hmin,hg,j4,j3,q1]
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,hmin,hg,j4,j3,q1]
  ·linarith only[o2,o6,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,cm,hmin,ie,gr,her,j4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,un,ut,av,hmin,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,un,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,un,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·linarith only[o1,o3,h.q.hs,t2,t3,o9,y5,y2,ut,ue,hmin,hk,rv,q2,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y8,o3,h.q.ha,t2,t3,o9,y5,y2,un,av,ue,cm,hmin,hs,lmu,xmu,q2,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j1⟩
    ·linarith only[y8,o3,t2,t3,o9,y5,y2,un,uv,cm,hmin,hk,lmu,xmu,q2,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·exfalso;linarith only[hmin,q2,q4]
     ·linarith only[o3,t2,t3,o9,y5,y2,ut,ue,hmin,hk,rv,xmu,q2,y,q0,q1,j1,j2]
     ·linarith only[o3,t2,t3,o9,y5,y2,ut,ue,cm,hmin,hk,rv,xmu,y,q0,q1,j1,q4]
     ·linarith only[o3,t2,t3,o9,y5,un,ut,ue,cm,hmin,hk,rv,xmu,y,q0,q1,j1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t1:=h.bi;have t2:=h.b0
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
  rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y9,o0,o5,t2,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y9,o0,o5,t2,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o1,o6,y9,t2,o9,y5,y2,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o1,o2,o6,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[o1,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o1,o2,y6,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3,f2⟩|⟨q0,q6,q9,q3,f2⟩
    ·linarith only[o1,o6,o0,t1,o9,y4,uv,av,hmin,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q6]
    ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q4|q4
      ·linarith only[o1,o6,y6,o3,t1,o9,ut,hmin,high.eq,q2,wax0,wax1,wax2,q0,q6,q3,q1,q4]
      ·rcases splitMultiple53 hkpe (by decide) (27) with q7|q7
       ·rcases step53 p (373) with q5|q5
        ·exfalso;linarith only[y8,y9,o0,hmin,high.eq,q2,wax0,q6,q3,q7,q5]
        ·linarith only[o1,o6,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q1,q4,q7,q5]
       ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
        ·exfalso;linarith only[y8,wax0,q4,q7,q5]
        ·rcases step53 p (454) with q8|q8
         ·rcases splitMultiple53 hgre (by decide) (0) with j0|j0
          ·linarith only[o1,o6,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3,q1,q5,q8,j0]
          ·linarith only[o1,o6,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q9,q3,q1,q5,j0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
          ·rcases splitMultiple53 hgre (by decide) (0) with j5|j5
           ·linarith only[o1,o6,o3,y9,o5,t1,o9,ut,lm,high.w2,q2,wax0,wax1,wax2,q0,q8,j0,j5]
           ·linarith only[o1,o6,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q9,q1,q8,j0,j5]
          ·linarith only[o1,o6,o3,o5,t1,o9,ut,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q3,q1,j0]
     ·linarith only[o1,o6,y8,o3,t1,o9,y2,hmin,high.eq,high.w2,q2,wax0,wax1,wax2,q3,q1,j1,j6]
    ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
     ·rcases step53 r (85) with q4|q4
      ·exfalso;linarith only[y8,o5,hmin,hg,lm,q6,q1,q4]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
       ·rcases splitMultiple53 hgap (by decide) (21) with q5|q5
        ·linarith only[o1,o6,o3,t1,o9,ut,hmin,lm,high.eq,high.w5,q2,wax0,wax1,wax2,q0,q3,q1,q5]
        ·exfalso;linarith only[y8,high.eq,q2,q4,q7,q5]
       ·rcases splitMultiple53 hrp (by decide) (-25) with q5|q5
        ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
         ·exfalso;linarith only[y8,o5,lm,high.eq,high.w2,q2,q6,q5,q8]
         ·rcases splitMultiple53 hgre (by decide) (1) with j0|j0
          ·linarith only[o1,o6,y8,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q8,j0]
          ·exfalso;linarith only[y8,o5,lm,high.eq,high.w2,q6,j0]
        ·linarith only[o1,o6,y8,o3,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q7,q5]
     ·exfalso;linarith only[y8,o3,high.w2,q9,q1,j1]
    ·linarith only[o1,o6,y6,y9,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
    ·linarith only[o1,o6,y6,y9,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o1,o2,o6,y8,y9,o5,t1,o9,y4,ut,av,hmin,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[o1,o2,o6,y8,y9,o5,t1,o9,y4,ut,av,hmin,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,cm,hmin,lm,la,high.eq,high.w2,q2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
theorem freshF128_2_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,hmin,ez,ezr,erz,az,hz.hw,t0,y0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,hmin,ez,ezr,t0,y0,q0,q6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,erz,t0,y0,q0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,t0,y0,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,ue,hmin,erz,t0,y0,q9,q3]
   ·rcases h.noGPay with q1|⟨q1,j1⟩|q1
    ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases step53 w (-3) with q4|q4
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,t0,y0,q3,q1,q4]
     ·rcases step53 p (479) with q7|q7
      ·rcases h.vCases with q5|⟨q5,f7,g2,g3,g5,g6⟩
       ·rcases step53 a (3) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,t0,y0,q0,q3,q4,q7,q5,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,t0,y0,q0,q3,q4,q5,q8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exfalso;linarith only[h.q.he.1,h.q.hv.2,hmin,t0,q3,q4,q7,q5,f7,vr]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
       ·rcases step53 k (34) with q8|q8
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,y0,q3,q8]
        ·rcases splitMultiple53 hb0 (by omega) (1) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,y0,q4,q7,q5,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,y0,q3,q4,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,q3,q4,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,t0,y0,q3]
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,hmin,tf,y0,q0,q1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q4|⟨q4,j2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,j8,j6,ve,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,tf,y0,q1,j6,ve,q4,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j3⟩|⟨j4,j3⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.ha,h.b0,h.so,h.cz,y5,y2,un,av,hmin,hg,j3,q0,q1]
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.b0,h.so,h.cz,y5,un,ut,uv,hmin,hg,j4,j3,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y5,y2,av,hmin,hg,j4,j3,q1]
    ·linarith only[h.q.hc,o2,o6,y8,o3,h.b0,h.so,h.cz,y5,un,ut,uv,hmin,hg,j4,j3,q1]
  ·linarith only[o2,o6,y8,o3,h.b0,h.so,h.cz,y5,y2,un,uv,cm,hmin,gr,her,j4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,y9,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,hX,lmu,wax0,wax1,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,y9,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o1,y8,o3,h.q.hv.2,t2,t3,o9,y5,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o1,y8,o3,y9,h.q.ha,t2,t3,o9,y5,y2,av,hmin,hg,hk,lmu,wax0,wax2,wax3,q0]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,q9,q3,f2,f4⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[o1,o3,h.q.hr,h.bi,o9,y5,y2,un,ue,hmin,hk,q2,wax0,wax1,wax2,q0,q1]
     ·linarith only[o1,y8,y9,t2,t3,o9,y5,re,ut,ue,hmin,hs,q2,wax0,wax1,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[y8,vr,q1]
     ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,hmin,hk,q2,wax0,wax1,wax2,q0,f4,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y8,o3,h.q.ha,t2,t3,o9,y5,y2,un,av,ue,cm,hmin,hs,lmu,xmu,q2,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j1⟩
    ·linarith only[y8,o3,t2,t3,o9,y5,ut,uv,cm,hmin,ie,hk,lmu,xmu,q2,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·exfalso;linarith only[hmin,q2,q4]
     ·linarith only[y8,o3,t2,t3,o9,y5,y2,ut,ue,hmin,hk,rv,xmu,q2,y,q1,j1,j2]
     ·rcases h.vCases with q7|⟨q7,f3,f8,g0,g1,f9⟩
      ·rcases step53 w (0) with q5|q5
       ·linarith only[o3,h.bi,o9,y5,y2,un,ue,cm,hmin,hk,xmu,y,q0,q1,j1,q4,q7,q5]
       ·linarith only[y8,y9,t2,t3,o9,y5,re,ut,ue,cm,hmin,hs,xmu,y,q1,j1,q4,q5]
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[y8,vr,q5]
       ·linarith only[y8,o3,t2,t3,o9,y5,y2,cm,hmin,hk,xmu,y,q1,j1,q4,q7,f9,q5]
     ·linarith only[y8,o3,t2,t3,o9,y5,y2,ut,ue,cm,hmin,hk,rv,xmu,y,q1,j1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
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
  rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o1,o6,y8,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-44) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·rcases h.vCases with q4|⟨q4,j2,g8,g7,g9,y1⟩
      ·rcases h.uCases with q7|⟨q7,f3,f8,g0,g1⟩
       ·rcases splitMultiple53 hkpe (by decide) (18) with q5|q5
        ·linarith only[o1,o2,o6,o3,t2,o9,y5,y2,la,high.eq,q2,wax0,wax1,q0,q1,q4,q7,q5]
        ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y5,y2,high.eq,q2,wax0,wax1,q1,q4,q7,q5]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y5,um,hmin,high.eq,q2,wax0,wax1,q4,f3,f8]
      ·rcases splitMultiple53 hgre (by decide) (-46) with q7|q7
       ·linarith only[o1,o2,o6,o3,o0,t1,o9,y5,y2,uv,ie,high.eq,q2,wax0,wax1,q1,j2,q7]
       ·exfalso;linarith only[y8,hmin,hg,high.eq,wax0,j2,g7,q7]
     ·rcases splitMultiple53 hgap (by decide) (7) with q4|q4
      ·linarith only[o1,o2,o6,y8,o3,o0,t2,t3,o9,y5,y2,av,hg,high.eq,wax0,wax1,q1,q4]
      ·rcases splitMultiple53 hkpe (by decide) (21) with q7|q7
       ·linarith only[o1,o2,o6,y8,y9,o5,t2,o9,y5,y2,av,hg,la,high.eq,wax0,wax1,q4,q7]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q5|q5
        ·exfalso;linarith only[y8,wax0,q4,q7,q5]
        ·linarith only[o1,o2,o6,y8,o3,y9,t2,o9,y5,y2,ut,av,hg,la,high.eq,wax0,wax1,q5]
    ·rcases step53 i (0) with q1|q1
     ·exfalso;linarith only[y8,y9,o5,t2,hmin,hg,la,high.eq,wax0,q0,q1]
     ·linarith only[o1,o2,o6,y8,y9,o5,t2,t3,o9,y5,y2,av,hmin,hg,high.eq,wax0,wax1,q1]
   ·linarith only[o1,y8,o3,y9,t2,o9,y5,y2,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (21) with q0|q0
    ·linarith only[o1,o2,y8,y9,t2,t3,o9,y5,y2,un,av,hmin,hg,high.eq,wax0,wax1,wax2,q0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,y2,un,av,high.eq,q2,wax0,wax1,wax2,q0,q1]
     ·linarith only[o1,o2,y8,o3,y9,t2,o9,y5,y2,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3⟩|⟨q0,q6,q9,q3,f2⟩|⟨q0,q6,q9,q3,f2⟩
    ·linarith only[o1,o6,y8,o0,t1,o9,y4,uv,av,hmin,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q6]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[o1,o6,y9,o0,t1,o9,ut,hmin,high.eq,q2,wax0,wax1,wax2,q0,q6,q9,q3,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
      ·rcases h.vCases with q7|⟨q7,f3,f8,g0,g1,f9⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with q5|q5
        ·linarith only[o1,o6,o5,t1,o9,ut,hmin,lm,high.eq,q2,wax0,wax1,wax2,q0,q9,q3,q7,q5]
        ·linarith only[o1,o6,y8,o5,t1,o9,ut,high.eq,q2,wax0,wax1,wax2,q0,q9,q1,q4,q7,q5]
       ·linarith only[o1,o6,y8,o3,t1,o9,y2,hmin,high.eq,high.w2,q2,wax0,wax1,wax2,q3,q7,f3,f9]
      ·linarith only[o1,o6,y8,y9,o5,t1,o9,ut,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q9,q3,q4]
    ·rcases h.vCases with q1|⟨q1,j1,j9,j8,f0,j6⟩
     ·rcases step53 r (85) with q4|q4
      ·exfalso;linarith only[y8,o5,hmin,hg,lm,q6,q1,q4]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
       ·rcases splitMultiple53 hgap (by decide) (21) with q5|q5
        ·linarith only[o1,o6,y8,o3,t1,o9,ut,hmin,lm,high.w5,q2,wax0,wax1,wax2,q0,q3,q1,q5]
        ·exfalso;linarith only[y8,high.eq,q2,q4,q7,q5]
       ·linarith only[o1,o6,y8,o3,o5,t1,o9,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q1,q7]
     ·exfalso;linarith only[y8,o3,high.w2,q9,q1,j1]
    ·linarith only[o1,o6,y9,o0,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
    ·linarith only[o1,o6,y8,y9,t1,o9,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q6,q3]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o1,o2,o6,y8,y9,o5,t1,o9,y4,ut,av,hmin,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[o1,o2,o6,y8,y9,o5,t1,o9,y4,ut,av,hmin,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,cm,hmin,lm,la,high.eq,high.w2,q2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y8,o3,t2,o9,y5,y2,ut,av,hmin,lm,la,high.eq,high.w2,q2,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
