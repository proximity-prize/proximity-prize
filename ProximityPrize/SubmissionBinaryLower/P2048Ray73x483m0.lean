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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,un,ezr,erz,boost0,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,un,ezr,erz,boost0,z0x0,z0x1,z0x2,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.limit,h.pay.pos,ut,high73,ez,az,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.pos,re,ut,high73,erz,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.pos,re,ut,high73,erz,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.limit,h.oddLimit,uv,yn,high73,ez,boost0,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.floor,ut,high73,ez,erz,az,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.limit,h.oddLimit,av,yn,rb,high73,ez,erz,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,ut,high73,ez,erz,az,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.limit,h.oddLimit,uv,yn,rb,high73,ez,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.limit,uv,rb,high73,ez,erz,boost0,boost1,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.limit,h.pay.pos,rb,high73,ez,ezr,erz,boost0,boost1,z0x0,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,high73,erz,az,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.pos,re,ut,high73,erz,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.pos,re,ut,high73,erz,az,boost0,boost1,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.limit,h.pay.pos,h.oddLimit,uv,yn,high73,ez,boost0,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.limit,h.pay.pos,ut,high73,ez,erz,az,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.q.hs,h.b0,h.limit,high73,ezr,boost0,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.limit,h.pay.pos,ut,high73,ez,erz,boost0,boost1,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.limit,uv,av,rb,high73,ez,erz,boost0,boost1,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.limit,uv,av,rb,high73,ez,erz,boost0,boost1,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,uv,rb,high73,ez,kwz,boost0,boost1,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,uv,rb,high73,ez,kwz,boost0,boost1,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,high73,ez,kwz,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.q.hs,h.b0,h.pay.floor,um,high73,hg,ie,boost0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high73,hg,ie,boost0,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,uv,high73,hg,ie,gr,boost0,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.pay.floor,uv,high73,hg,ie,boost0,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,av,hg,ie,boost0,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.pay.floor,uv,cm,high73,ie,ef,her,hw,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.floor,av,high73,hg,ie,hs,hL,hX,boost0,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.b0,h.pay.pos,ut,high73,hg,hs,hL,hX,boost0,boost1,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.floor,av,high73,hg,hs,boost0,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.b0,h.pay.pos,ut,high73,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.b0,h.pay.pos,av,high73,hk,boost0,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.b0,h.pay.floor,uv,high73,hg,hs,boost0,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,h.pay.floor,av,cm,high73,hs,rv,boost0,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,ur,cm,ie,hs,rv,boost0,wax0,wax1,wax2,d1x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,ie,hs,rv,boost0,wax0,wax1,wax2,d1x1,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.b0,h.pay.pos,av,cm,high73,hs,hX,boost0,g0x0,y,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.pay.pos,uv,cm,high73,hs,rv,boost0,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.ha,h.b0,h.so,h.pay.pos,av,high73,hg,ie,lb,hw,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,av,high73,hg,ie,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high73,hg,ie,high.eq,boost0,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.b0,h.pay.pos,h.pay.floor,ut,av,cm,high73,ie,lm,high.w2,high.w5,boost0,boost1,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,av,cm,high73,high.eq,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,ut,cm,high73,ie,lm,high.eq,high.w2,boost0,wax0,wax1,d0x0,d0x1,d0x3]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,ut,cm,high73,lm,high.eq,high.w5,boost0,wax0,wax1,d0x0,d0x1,d0x3,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,ut,cm,high73,high.eq,high.w2,boost0,wax0,wax1,d0x0,d0x3,d1x0,d1x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,av,cm,high73,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pole.1,av,cm,high73,lm,high.eq,boost1,wax0,wax1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,um,cm,high73,high.w2,high.w5,boost0,boost1,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,av,cm,high73,ie,high.eq,high.w2,boost0,wax1,ge8,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.pay.pos,h.pay.floor,ut,cm,high73,ie,lm,high.w2,high.w5,boost0,boost1,wax1,ge8,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,av,cm,high73,high.w2,high.w5,boost0,wax1,ge8,d0x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hs,h.b0,h.pay.pole.1,av,cm,high73,lm,high.eq,boost1,wax1,ge8,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,high73,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,high73,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.b0,h.so,h.pay.pos,av,cm,high73,lm,high.w2,boost0,g0x1,y]
