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
theorem P2048Ray73x483m0:RulesB72 .p 2048 ⟨16604605871471151542300055490433524,20128603059807117882536070039501104,-42744728919937876787261436898221376,5020850921912937648743963127175804,16351513538056000744886755321934884,-21372364459968938393630718449110688,-5556896678377006116414192412480888,0,26117672653160440134389536338472559,30653647493040948215944990556344712,550693429558681951024748298846208,0,-7277365460573809462929959025475390,0,208281433418692578835895596318147,416562866837385157671791192636294,865758521064480612428500510382320⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f1:=h.pay.pos;have f2:=h.q.he.1;have f3:=h.q.he.2;have f5:=h.q.hv.2;have f6:=h.q.hc;have f7:=h.q.hL;have g1:=h.q.hX;have g2:=h.oddLimit;have g3:=h.limit;have g6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,q8,j4⟩|⟨q1,q2,q8,j4,j5⟩|⟨q1,q2⟩|⟨q1,q2,q8⟩|⟨q1,q2⟩|⟨q1,q2,q8⟩|⟨q1,q2,q8⟩|⟨q1,q2⟩
  ·linarith only[f6,h.q.hi,g6,f1,un,ezr,erz,boost0,q1,q2,q8,j4]
  ·linarith only[f6,h.q.hi,g6,f1,un,ezr,erz,boost0,q1,q2,q8,j5]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·linarith only[f6,f7,g1,h.q.hv.1,f5,g6,g3,f1,ut,high73,ez,az,boost0,boost1,q1,q2,q0]
   ·linarith only[f6,f7,g1,f5,g6,g3,f1,re,ut,high73,erz,az,boost0,boost1,q1,q2,q6]
   ·rcases h.zeros60 with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩
    ·linarith only[f6,f7,g1,f5,g6,g3,f1,re,ut,high73,erz,az,boost0,boost1,q1,q2,q4]
    ·linarith only[f6,f7,g1,f2,g6,h.so,g3,g2,uv,yn,high73,ez,boost0,q1,q2,q0,q4]
    ·linarith only[f6,f7,g1,f5,g6,g3,h.pay.floor,ut,high73,ez,erz,az,boost0,boost1,q1,q2,q5]
    ·linarith only[f6,f7,g1,f2,g6,g3,g2,av,yn,rb,high73,ez,erz,boost0,boost1,q1,q2,q5]
    ·linarith only[f6,f7,g1,f5,g6,g3,ut,high73,ez,erz,az,boost0,boost1,q1,q2,j0,q5]
    ·linarith only[f6,f7,g1,f2,h.q.hi,g6,g3,g2,uv,yn,rb,high73,ez,boost0,boost1,q1,q2,q5]
    ·linarith only[f6,f7,g1,f2,h.q.ha,g6,g3,uv,rb,high73,ez,erz,boost0,boost1,q1,q2,q5]
  ·linarith only[f6,f7,g1,f2,h.q.ha,g6,g3,f1,rb,high73,ez,ezr,erz,boost0,boost1,q1,q8]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·linarith only[f2,h.q.hv.1,f5,g6,h.so,high73,erz,az,q1,q0]
   ·linarith only[f6,f7,g1,f5,g6,g3,f1,re,ut,high73,erz,az,boost0,boost1,q1,q2,q6]
   ·rcases h.zeros60 with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩|⟨q3,q4,j0,q5⟩
    ·linarith only[f6,f7,g1,f5,g6,g3,f1,re,ut,high73,erz,az,boost0,boost1,q1,q2,q4]
    ·linarith only[f6,f7,g1,g6,h.so,g3,f1,g2,uv,yn,high73,ez,boost0,q1,q2,q0,q4]
    ·linarith only[f6,f7,g1,f5,g6,g3,f1,ut,high73,ez,erz,az,boost0,boost1,q1,q2,q5]
    ·linarith only[f6,f7,g1,f3,h.q.hi,f5,h.q.hr,h.q.hs,g6,g3,high73,ezr,boost0,q1,q2,q5]
    ·linarith only[f6,f7,g1,f2,g6,g3,f1,ut,high73,ez,erz,boost0,boost1,q1,q2,j0,q5]
    ·linarith only[f6,f7,g1,f2,g6,g3,uv,av,rb,high73,ez,erz,boost0,boost1,q1,q2,q5]
    ·linarith only[f6,f7,g1,f2,g6,g3,uv,av,rb,high73,ez,erz,boost0,boost1,q1,q2,q5]
  ·linarith only[f6,f7,f3,g6,h.so,f1,uv,rb,high73,ez,kwz,boost0,boost1,q1,q2,q8]
  ·linarith only[f6,f7,g1,f3,g6,h.so,f1,uv,rb,high73,ez,kwz,boost0,boost1,q1,q8]
  ·linarith only[f6,f7,g1,f3,h.q.ha,g6,h.so,f1,h.pay.floor,uv,high73,ez,kwz,boost0,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f0:=h.pay.floor;have f1:=h.pay.pos;have f3:=h.q.he.2;have f6:=h.q.hc;have f8:=h.q.hi;have g1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,q8⟩|⟨q1,q2,q8⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[f6,h.q.hL,g1,f3,f8,h.q.ha,h.q.hK,h.q.hs,h.b0,f0,um,high73,hg,ie,boost0,q2,q0]
   ·linarith only[f6,h.q.hL,g1,f3,h.q.ha,h.b0,h.so,f1,f0,av,high73,hg,ie,boost0,q1,q2,q0]
  ·linarith only[f6,h.q.hL,g1,f3,f8,h.b0,h.so,f1,uv,high73,hg,ie,gr,boost0,q2,q8]
  ·rcases hf with q0|q0
   ·linarith only[f6,g1,f3,f8,h.q.ha,h.q.hs,h.b0,f0,uv,high73,hg,ie,boost0,q1,q2,q8,q0]
   ·linarith only[f6,g1,h.q.he.1,f8,h.b0,h.so,f1,un,av,hg,ie,boost0,q1,q2,q8,q0]
  ·linarith only[f6,h.q.hL,g1,f8,h.q.ha,h.b0,f0,uv,cm,high73,ie,ef,her,hw,boost0,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f0:=h.pay.floor;have f1:=h.pay.pos;have f2:=h.q.he.1;have f4:=h.q.hv.1;have f5:=h.q.hv.2;have f6:=h.q.hc;have f8:=h.q.hi;have g0:=h.q.ha;have g6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[f6,h.q.he.2,f4,g0,g6,h.so,f0,av,high73,hg,ie,hs,hL,hX,boost0,wax0,wax1,q0]
    ·linarith only[f6,f2,f8,f5,h.q.hs,g6,f1,ut,high73,hg,hs,hL,hX,boost0,boost1,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[f6,f2,f4,f5,g0,g6,h.so,f0,av,high73,hg,hs,boost0,xmu,wax0,wax1,wax3,q0]
    ·linarith only[f6,f2,f8,f5,h.q.hs,g6,f1,ut,high73,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[f6,f2,f8,f5,h.q.hr,g0,h.q.hK,g6,f1,av,high73,hk,boost0,lmu,xmu,wax0,wax3,q0]
    ·linarith only[f6,f2,f4,f5,g0,h.q.hK,g6,f0,uv,high73,hg,hs,boost0,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[f6,f2,f4,f5,g6,h.so,h.limit,f0,av,cm,high73,hs,rv,boost0,lmu,xmu,wax2,q0]
    ·rcases h.vCases with q3|⟨q3,q4,j0,q5,j6,j7⟩
     ·linarith only[f6,f8,g6,h.so,f1,ur,cm,ie,hs,rv,boost0,wax0,wax1,wax2,q3]
     ·have vr:=hv q3
      linarith only[f6,g6,h.so,f1,f0,av,cm,ie,hs,rv,boost0,wax0,wax1,wax2,q4,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.hL,f2,f8,f5,h.q.hr,g0,h.q.hK,g6,f1,av,cm,high73,hs,hX,boost0,q9,y,q0]
   ·linarith only[h.q.hL,h.q.hX,f2,f8,f5,h.q.hK,g6,f1,uv,cm,high73,hs,rv,boost0,q9,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f0:=h.pay.floor;have f1:=h.pay.pos;have f2:=h.q.he.1;have f4:=h.q.hv.1;have f5:=h.q.hv.2;have f6:=h.q.hc;have f7:=h.q.hL;have g0:=h.q.ha;have g1:=h.q.hX;have g6:=h.b0;have g7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,j2⟩|⟨q9,j2⟩|⟨q9,j2⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[f6,g0,g6,g7,f1,av,high73,hg,ie,lb,hw,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·linarith only[f6,f7,f2,g0,g6,g7,f1,av,high73,hg,ie,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[f6,g1,f4,g0,g6,g7,f1,av,hg,ie,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[f6,f7,g1,h.q.he.2,g0,g6,g7,f1,f0,av,high73,hg,ie,high.eq,boost0,wax0,wax1]
   ·linarith only[f6,f2,h.q.hi,g6,g7,f1,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[f6,f7,h.q.hi,g0,g6,g7,f1,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[f6,g1,g6,f1,f0,ut,av,cm,high73,ie,lm,high.w2,high.w5,boost0,boost1,wax0,wax1,wax2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q7⟩|⟨q0,q6,j1,q7⟩|⟨q0,q6,j1,q7,j3⟩|⟨q0,q6,j1,q7,j3⟩
     ·linarith only[f7,g1,f2,f4,f5,g6,av,cm,high73,high.eq,high.w2,high.w5,boost0,boost1,q9,wax0,wax1,q6]
     ·linarith only[f6,f7,g1,g6,ut,cm,high73,ie,lm,high.eq,high.w2,boost0,wax0,wax1,q0,q6,q7]
     ·rcases h.vCases with q3|⟨q3,q4,j0,q5,j6,j7⟩
      ·linarith only[f6,f7,g1,h.q.he.2,g6,ut,cm,high73,lm,high.eq,high.w5,boost0,wax0,wax1,q0,q6,q7,q3]
      ·linarith only[f6,f7,g1,h.q.he.2,f5,g6,ut,cm,high73,high.eq,high.w2,boost0,wax0,wax1,q0,q7,q3,q4]
     ·linarith only[f7,g1,f2,f4,f5,g6,av,cm,high73,lm,high.w2,high.w5,boost0,q9,wax0,wax1,q7]
     ·linarith only[f7,g1,f2,f4,f5,g0,g6,g7,h.pay.pole.1,av,cm,high73,lm,high.eq,boost1,wax0,wax1,q7]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j1,q7⟩|⟨q0,q6,j1,q7⟩|⟨q0,q6,j1,q7,j3⟩|⟨q0,q6,j1,q7,j3⟩
     ·linarith only[f7,g1,f2,f4,f5,g0,g6,g7,um,cm,high73,high.w2,high.w5,boost0,boost1,wax1,ge8,q6]
     ·linarith only[f6,f7,g1,f2,g6,av,cm,high73,ie,high.eq,high.w2,boost0,wax1,ge8,q6,j1,q7]
     ·linarith only[f6,f7,g1,g6,f1,f0,ut,cm,high73,ie,lm,high.w2,high.w5,boost0,boost1,wax1,ge8,q7]
     ·linarith only[f7,g1,f2,f4,f5,g6,g7,h.limit,av,cm,high73,high.w2,high.w5,boost0,wax1,ge8,q7]
     ·linarith only[f7,g1,f2,f4,f5,g0,h.q.hs,g6,h.pay.pole.1,av,cm,high73,lm,high.eq,boost1,wax1,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[f7,g1,f2,g6,g7,f1,f0,ut,av,high73,hw,high.eq,high.w2,boost0,boost1,q9,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[f7,g1,f2,g6,g7,f1,f0,ut,av,high73,hw,high.eq,high.w2,boost0,boost1,q9,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[f7,g1,f2,h.q.hi,f5,h.q.hr,g6,g7,f1,av,cm,high73,lm,high.w2,boost0,j2,y]
