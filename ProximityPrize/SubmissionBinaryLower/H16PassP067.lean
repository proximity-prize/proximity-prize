import ProximityPrize.SubmissionBinaryLower.SB73P16x236n0
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
section ProofsH16PassP067
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP067:Rules53 .p 16 ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.q.hv.1;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y3:=h.q.hX;have y8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q5,j2,j8⟩|⟨q6,q5,j2,j8,f2⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·linarith only[g8,y0,g6,y8,h.so,h.cz,un,ut,ezr,erz,q6,q5,j2,j8]
  ·linarith only[g8,y0,g6,y8,h.so,un,ut,ezr,erz,q6,q5,j2,j8,f2]
  ·linarith only[g8,g9,y3,y0,g6,h.q.hr,y8,h.cz,un,ut,ezr,erz,q6,q5]
  ·linarith only[g8,g9,y3,y0,g6,h.q.hr,y8,un,ut,ezr,erz,q6,q5,j2]
  ·linarith only[g8,g9,y3,y0,g6,h.q.hr,y8,h.cz,un,ut,ezr,erz,q6,q5]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[g6,ez,kwz,q6,q0]
   ·linarith only[g8,g9,y0,y8,h.so,h.cz,un,ut,ez,kz,q6,q5,j2,q0]
  ·linarith only[g8,g9,y3,h.q.he.2,g6,y8,un,ut,ez,kz,kwz,q6,q5,j2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith only[g6,ez,kwz,q6,q0]
   ·linarith only[g8,g9,y3,h.b0,y8,h.so,h.cz,un,ut,ez,kz,q6,q5,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q5,j2]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q6,q5,j2,q0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.cz,un,ut,av,cm,hg,ie,ef,gr,q6,q5,j2,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.q.he.1;have g8:=h.q.hc;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[g8,g4,h.q.hi,h.q.hr,y8,o0,y6,un,ut,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g4,h.q.ha,y8,o0,y6,un,ut,av,cm,ie,hs,hX,lmu,xmu,q1,y,q0]
   ·linarith only[g4,h.q.hi,h.q.hr,y8,o0,y6,un,ut,cm,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g4:=h.q.he.1;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g7:=h.q.hv.2;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y2:=h.q.ha;have y3:=h.q.hX;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j6⟩|⟨q1,j6⟩|⟨q1,j6⟩
  ·specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·linarith only[g8,y3,g5,g6,o0,y6,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[g8,g9,y3,g6,y2,o0,y6,un,ut,hg,ie,la,high.eq,wax0,wax1,q0]
    ·linarith only[g8,g9,y3,y0,y8,o0,y6,un,ut,av,hg,ie,high.eq,wax0,wax1,q0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith only[g8,g6,y2,y8,y6,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,g4,h.b0,y8,o0,y6,un,ut,ie,q1,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[g8,g9,g6,y2,y8,y6,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases step53 k (10) with q7|q7
     ·linarith only[g8,g9,g5,g6,o0,y6,un,ut,ie,q1,wax0,wax1,wax2,q0,q7]
     ·rcases h.vCases with q2|⟨q2,f5,f7,f8,f9,f6⟩
      ·linarith only[g8,g9,g4,y0,y8,y6,un,ut,q1,wax0,wax1,wax2,q0,q7,q2]
      ·linarith only[g8,g9,y0,y8,y6,g0,ie,high.eq,q1,wax0,wax1,wax2,q0,q2,f5,f6]
   ·rcases h.vCases with q0|⟨q0,j4,j9,f3,f1,f0⟩
    ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
     ·linarith only[g8,y3,g4,y8,y6,av,ie,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q0,q7]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·linarith only[g8,y3,g6,y2,y8,y6,g0,ut,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q2]
      ·linarith only[g8,y3,g4,y0,y8,y6,g0,ut,high.eq,q1,wax0,wax1,wax2,q0,q4,q2]
     ·linarith only[g8,y3,y0,y2,y8,y6,g0,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
     ·linarith only[g8,y3,g4,y8,y6,g0,ut,ie,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
     ·linarith only[g8,y3,g4,y8,y6,g0,ut,ie,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
    ·linarith only[g8,y3,y0,y8,y6,g0,ie,high.eq,high.w2,q1,wax0,wax1,wax2,q0,j4,f0]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j4,j9,f3,f1,f0⟩
     ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
      ·linarith only[g8,g9,y3,g4,y8,y6,av,ie,lm,high.eq,high.w2,q1,wax0,wax1,q0,q7]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with j5|j5
        ·linarith only[g6,g7,y2,hg,lm,high.eq,q4,j5]
        ·linarith only[g8,g9,y3,y2,y8,y6,g0,ut,high.eq,q1,wax0,wax1,q0,q8,q2,j5]
       ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.eq,q1,wax0,wax1,q0,q4,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith only[g5,lm,high.eq,q1,wax0,q0,q4,q2]
       ·linarith only[g8,g9,y3,y0,y2,y8,y6,g0,ut,hg,high.eq,wax1,eq7,q0,q8,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[g6,ay,ie,lm,high.eq,q4,q2]
       ·rcases step53 p (231) with j5|j5
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,g6,ya,hg,ie,high.eq,wax0,j3,q2,j5,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,ya,hg,high.eq,q4,q2,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax1,eq7,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[g6,ay,ie,lm,high.eq,q4,q2]
       ·rcases step53 p (231) with j5|j5
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,g6,ya,hg,ie,high.eq,wax0,j3,q2,j5,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,ya,hg,high.eq,q4,q2,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax1,eq7,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
     ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
      ·linarith only[f1,q7]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·linarith only[g5,g7,hg,high.eq,high.w2,q0,j4,q2]
       ·linarith only[g8,g9,y3,y0,y8,y6,g0,ie,high.eq,q1,wax0,wax1,q0,j4,f0,q2]
      ·linarith only[g5,y0,high.w2,q0,j4,q8]
      ·linarith only[ie,high.w2,q0,j4,q4]
      ·linarith only[ie,high.w2,q0,j4,q4]
    ·linarith only[g8,g9,y3,y0,y8,y6,un,ut,uv,ie,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g9,y3,g4,y2,h.b0,y8,o0,y6,un,ut,lm,high.eq,high.w2,q1,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j4,j9⟩|q0
   ·linarith only[g9,y3,g4,y2,h.b0,y8,o0,y6,un,ut,av,high.eq,q1,j6,y,q0]
   ·linarith only[g4,y2,h.b0,y8,o0,y6,un,ut,lm,high.eq,high.w2,q1,j6,y,j4,j9]
   ·linarith only[g9,y3,h.b0,y8,y6,un,ut,uv,ie,high.w2,high.w5,q1,j6,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g9,y3,g4,y0,y8,o0,y6,un,ut,cm,lm,la,high.eq,high.w2,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP067 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (ly:x 15-2*x 19≤11200) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP067⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[gate.short41b,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,ly,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,ly,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.tight42,b.r0,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.tight42,b.r0,b.r3,gate.short41b,gate.cross13,mn,ly,fee,row,band.cc,band.xx,cap]
  ·have paySB73P16x236n0:=prices ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩ ⟨by decide,by decide,by decide,SB73P16x236n0⟩
   norm_num[Line53.total,Line53.offset] at paySB73P16x236n0
   linarith only[fee,ly,cap,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,paySB73P16x236n0]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[gate.short41b,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,ly,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,ly,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,b.tight42,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.tight42,b.r0,gate.short41b,gate.cross13,mn,ly,fee,row,band.cc,band.xx,cap]
  ·have cc73:=band.cutAll73 (by decide)
   norm_num at cc73
   have paySB73P16x236n0:=prices ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩ ⟨by decide,by decide,by decide,SB73P16x236n0⟩
   norm_num[Line53.total,Line53.offset] at paySB73P16x236n0
   linarith only[fee,ly,cap,mn,sig,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,cc73,paySB73P16x236n0]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassP067
section ProofsH16PassP167
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP167:Rules53 .p 16 ⟨463444129,179775701,-388814458,100000200,120385583,-149794431,-79775281,0,23916583,190404483,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.q.hv.1;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y3:=h.q.hX;have y8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q5,j2,j8⟩|⟨q6,q5,j2,j8,f2⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·linarith only[g8,y0,g6,y8,h.so,h.cz,un,ut,ezr,erz,q6,q5,j2,j8]
  ·linarith only[g8,y0,g6,y8,h.so,un,ut,ezr,erz,q6,q5,j2,j8,f2]
  ·linarith only[g8,g9,y3,h.q.he.1,y0,h.q.hr,y8,h.cz,un,ut,ezr,erz,q6,q5]
  ·linarith only[g8,g9,y3,h.q.he.1,y0,h.q.hr,y8,un,ut,ezr,erz,q6,q5,j2]
  ·linarith only[g8,g9,y3,h.q.he.1,y0,h.q.hr,y8,h.cz,un,ut,ezr,erz,q6,q5]
  ·linarith only[g8,g9,h.q.he.2,g6,y8,h.cz,un,ut,ez,kz,kwz,q6,q5,j2]
  ·linarith only[g8,g9,y3,h.q.he.2,g6,y8,un,ut,ez,kz,kwz,q6,q5,j2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith only[g6,ez,kwz,q6,q0]
   ·linarith only[g8,g9,y3,h.b0,y8,h.so,h.cz,un,ut,ez,kz,q6,q5,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q5,j2]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q6,q5,j2,q0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,q6,q5,j2,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.q.he.1;have g8:=h.q.hc;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g4,h.q.ha,y8,o0,y6,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,h.q.hv.2,y8,o0,y6,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[g8,g4,h.q.hi,h.q.hr,y8,o0,y6,un,ut,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g4,h.q.ha,y8,o0,y6,un,ut,av,cm,ie,hs,hX,lmu,xmu,q1,y,q0]
   ·linarith only[g4,h.q.hi,y8,o0,y6,un,ut,cm,ie,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g4:=h.q.he.1;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g7:=h.q.hv.2;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y2:=h.q.ha;have y3:=h.q.hX;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j6⟩|⟨q1,j6⟩|⟨q1,j6⟩
  ·specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·linarith only[g8,y3,g5,g6,o0,y6,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[g8,g9,y3,g6,y2,o0,y6,un,ut,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q7|⟨q7,q4,q8,j3,j7,f4⟩
     ·linarith only[g8,g9,y3,g4,y0,y8,o0,y6,un,ut,q1,wax0,wax1,q0,q7]
     ·linarith only[g8,g9,y3,y0,y8,o0,y6,g0,hg,ie,high.eq,wax0,wax1,q7,q4,f4]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith only[g8,g6,y8,y6,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,g5,h.b0,y8,o0,y6,un,ut,ie,q1,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[g8,g9,g6,y2,y8,y6,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q7|⟨q7,q4,q8,j3,j7,f4⟩
     ·rcases step53 k (10) with q2|q2
      ·linarith only[g8,g9,g5,g6,o0,y6,un,ut,ie,q1,wax0,wax1,wax2,q0,q2]
      ·linarith only[g8,g9,g4,y0,y8,y6,un,ut,q1,wax0,wax1,wax2,q0,q7,q2]
     ·linarith only[g8,g9,y0,y8,y6,g0,ie,high.eq,q1,wax0,wax1,wax2,q0,q7,q4,f4]
   ·rcases h.vCases with q0|⟨q0,j4,j9,f3,f1,f0⟩
    ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
     ·linarith only[g8,y3,g4,y8,y6,av,ie,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q0,q7]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·linarith only[g8,y3,g6,y2,y8,y6,g0,ut,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q2]
      ·linarith only[g8,y3,g4,y0,y8,y6,g0,ut,high.eq,q1,wax0,wax1,wax2,q0,q4,q2]
     ·linarith only[g8,y3,y0,y2,y8,y6,g0,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
     ·linarith only[g8,y3,g4,y8,y6,g0,ut,ie,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
     ·linarith only[g8,y3,g4,y8,y6,g0,ut,ie,lm,high.eq,q1,wax0,wax1,wax2,q0,q4]
    ·linarith only[g8,y3,y0,y8,y6,g0,ie,high.eq,high.w2,q1,wax0,wax1,wax2,q0,j4,f0]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j4,j9,f3,f1,f0⟩
     ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
      ·linarith only[g8,g9,y3,g4,y8,y6,av,ie,lm,high.eq,high.w2,q1,wax0,wax1,q0,q7]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with j5|j5
        ·linarith only[g6,g7,y2,hg,lm,high.eq,q4,j5]
        ·linarith only[g8,g9,y3,y2,y8,y6,g0,ut,high.eq,q1,wax0,wax1,q0,q8,q2,j5]
       ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.eq,q1,wax0,wax1,q0,q4,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith only[g5,lm,high.eq,q1,wax0,q0,q4,q2]
       ·linarith only[g8,g9,y3,y0,y2,y8,y6,g0,ut,hg,high.eq,wax1,eq7,q0,q8,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[g6,ay,ie,lm,high.eq,q4,q2]
       ·rcases step53 p (231) with j5|j5
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,g6,ya,hg,ie,high.eq,wax0,j3,q2,j5,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,ya,hg,high.eq,q4,q2,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax1,eq7,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[g6,ay,ie,lm,high.eq,q4,q2]
       ·rcases step53 p (231) with j5|j5
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,g6,ya,hg,ie,high.eq,wax0,j3,q2,j5,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
        ·rcases step53 w (22) with q9|q9
         ·linarith only[g4,ya,hg,high.eq,q4,q2,q9]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q3|q3
           ·linarith only[g6,ie,lm,high.eq,q1,q9,j0,q3]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j1|j1
            ·linarith only[g5,g6,g7,ya,lm,high.eq,q2,q9,j1]
            ·linarith only[j0,q3,j1]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
           ·linarith only[g8,g9,y3,y8,y6,g0,ut,high.w5,q1,wax1,eq7,q0,q8,j0,q3]
           ·linarith only[g8,g9,y3,g4,y0,y8,y6,g0,ut,high.w5,q1,wax0,wax1,q0,q3]
     ·rcases h.mains60 high with ⟨q7,q4⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3⟩|⟨q7,q4,q8,j3,j7⟩|⟨q7,q4,q8,j3,j7⟩
      ·linarith only[f1,q7]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·linarith only[g5,g7,hg,high.eq,high.w2,q0,j4,q2]
       ·linarith only[g8,g9,y3,y0,y8,y6,g0,ie,high.eq,q1,wax0,wax1,q0,j4,f0,q2]
      ·linarith only[g5,y0,high.w2,q0,j4,q8]
      ·linarith only[ie,high.w2,q0,j4,q4]
      ·linarith only[ie,high.w2,q0,j4,q4]
    ·linarith only[g8,g9,y3,y0,y8,y6,un,ut,uv,ie,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g9,y3,g4,y2,h.b0,y8,o0,y6,un,ut,lm,high.eq,high.w2,q1,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j4,j9⟩|q0
   ·linarith only[g9,y3,g4,h.b0,y8,o0,y6,un,ut,av,ie,high.eq,q1,j6,y,q0]
   ·linarith only[g4,y2,h.b0,y8,o0,y6,un,ut,lm,high.eq,high.w2,q1,j6,y,j4,j9]
   ·linarith only[g9,y3,h.b0,y8,y6,un,ut,uv,ie,high.w2,high.w5,q1,j6,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g9,y3,g4,y0,y8,o0,y6,un,ut,cm,lm,la,high.eq,high.w2,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP167 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:11200≤x 15-2*x 19) (ly:x 15-2*x 19<31000) (cap:320*joint≤2097152+133*(x 15-2*x 19)):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have joint72:=((band.joint16 rfl).resolve_left (not_le.mpr ly)).2
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨463444129,179775701,-388814458,100000200,120385583,-149794431,-79775281,0,23916583,190404483,0,100000000,-51845857,20,2487961,3130016,5417335⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP167⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n1,b.n3,b.r0,b.r3,gate.short41b,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·rcases joint72 with hj|hj
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
   ·have paySB73P16x236n0:=prices ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩ ⟨by decide,by decide,by decide,SB73P16x236n0⟩
    norm_num[Line53.total,Line53.offset] at paySB73P16x236n0
    linarith only[le,fee,hy,hj,gate.short41b,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,paySB73P16x236n0]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.hz,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,gate.short41b,gate.cross15,band.cc,band.xx,fee,ly,cap,mn,row,sig]
  ·rcases joint72 with hj|hj
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
   ·have cc73:=band.cutAll73 (by decide)
    norm_num at cc73
    have paySB73P16x236n0:=prices ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩ ⟨by decide,by decide,by decide,SB73P16x236n0⟩
    norm_num[Line53.total,Line53.offset] at paySB73P16x236n0
    linarith only[fee,hy,mn,sig,hj,gate.short41b,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,cc73,paySB73P16x236n0]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassP167
