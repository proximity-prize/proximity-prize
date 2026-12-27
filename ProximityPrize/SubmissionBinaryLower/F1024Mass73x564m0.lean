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
theorem F1024Mass73x564m0:RulesB72 .f 1024 ⟨272218058917230982862514739116315907676160,272218058917230982862514739116315907676160,-327029863493415976843987756374584726268224,61193543257183826971640592738749799370640,204465211782020678415326941542653178549360,-265658755039204505386967534281402977920000,-20216775655857930343848602222138220873840,0,42376503642227988130457248348580217504905,0,6205161478385053665571666396104026818560,0,-137973437173990791249666067464409423892270,0,10873269496294901594581508791242864834230,6222483422199444692324683056992417925350,2527096964073761693145532770948690359310⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,ue,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.limit,h.pay.pos,ez,ezr,az,boost0,boost1,t0,y0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,rb,ez,ezr,boost0,boost1,t0,y0,d0x1]
   ·rcases h.zero67plus with d1x0|d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,ezr,erz,boost0,t0,y0,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,re,ut,erz,boost0,t0,y0,d0x0,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,boost0,t0,y0,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,erz,hz.hw,boost0,t0,y0,d0x0,d0x2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d1x0]
   ·rcases h.zero66 with d1x0|d1x0|d1x0|d1x0
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,h.pay.floor,rb,ezr,boost0,boost1,t0,y0,d1x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,h.pay.floor,rb,ezr,boost0,boost1,t0,y0,d1x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,rb,ezr,erz,boost0,boost1,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ut,erz,hz.hw,boost0,t0,y0,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,re,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,ut,av,ez,erz,boost0,t0,y0,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,ezr,erz,boost0,t0,y0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,t0,y0,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.oddLimit,yn,ezr,erz,hz.hw,boost0,t0,y0,d0x2,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,boost0,t0,y0,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,ut,av,ez,erz,boost0,t0,y0,d0x0,d0x2,d0x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,ezr,erz,boost0,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,ut,av,ez,erz,boost0,t0,y0,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,ezr,erz,boost0,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,un,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ez,ezr,erz,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.pay.pos,rb,ezr,erz,boost0,boost1,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.oddLimit,re,ut,av,yn,erz,boost0,t0,y0,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.oddLimit,ue,yn,ezr,erz,boost0,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,ezr,erz,az,boost0,t0,y0,d0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,av,ue,ezr,erz,boost0,t0,y0,d0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.oddLimit,re,ut,av,yn,erz,boost0,t0,y0,d0x0,d0x2,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,re,ut,ez,erz,hz.hw,boost0,t0,y0,d0x0,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.limit,ut,rb,ez,boost0,boost1,t0,y0,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.limit,h.pay.pos,re,ezr,erz,boost0,boost1,t0,y0,d0x3,d1x1]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,rb,ezr,erz,boost0,boost1,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,rb,ezr,boost0,boost1,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,re,ezr,erz,hz.hw,boost0,t0,y0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,erz,boost0,t0,y0,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ez,ezr,erz,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,boost0,t0,y0,d0x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.limit,re,ezr,boost0,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,t0,y0,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.limit,h.pay.pos,h.oddLimit,yn,ez,ezr,erz,boost0,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,t0,y0,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,erz,hz.hw,boost0,t0,y0,d0x0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,ut,rb,ez,boost0,boost1,t0,y0,d0x2,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.limit,re,ez,ezr,erz,boost0,boost1,t0,y0,d0x3,d1x1]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,rb,ezr,erz,boost0,boost1,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ez,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,rb,ezr,boost0,boost1,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,ezr,erz,boost0,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,erz,boost0,t0,y0,d0x0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ez,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ut,erz,boost0,t0,y0,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.limit,re,ezr,boost0,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,t0,y0,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.limit,h.pay.pos,h.oddLimit,yn,ez,ezr,erz,boost0,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ut,ezr,erz,boost0,t0,y0,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,re,ezr,erz,hz.hw,boost0,t0,y0,d0x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,re,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,ut,uk,ez,kwz,boost0,tf,y0,d0x0,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,uv,rb,ez,kwz,boost0,boost1,y0,d2x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·linarith only[d0x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (256) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d4x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ut,ay,ez,boost0,y0,d0x0,d2x0,d4x0,d5x1,d6x0,d7x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d4x0,d7x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d5x1,d5x2,d5x3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,av,boost0,tf,y0,d5x1,d5x2,d5x3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hs,h.pay.pos,av,ez,boost0,tf,y0,d5x1,d5x2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.pay.floor,ut,boost0,boost1,y0,d1x0,d5x1,d5x3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,av,ez,boost0,tf,y0,d5x1,d5x2,d5x3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d3x0,d4x1,d4x3,ve]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ut,kz,boost0,tf,y0,d0x0,d3x1,d4x0,ve]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[d0x0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,un,av,ez,kwz,boost1,y0,d0x2,d2x0,d3x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,uk,ez,kwz,boost0,boost1,tf,y0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,uv,uk,boost0,boost1,tf,y0,d0x2,d1x0,d1x2,d2x1,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,uv,hg,lf,boost0,boost1,z0x1,d0x0,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,hg,lf,boost0,boost1,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x0,z0x1,d0x0,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,ut,uv,av,cm,gr,her,boost0,boost1,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,uv,hg,hk,rv,boost0,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,uv,hg,hk,rv,boost0,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,uv,rb,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,re,av,cm,hs,boost0,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,ut,cm,rb,hk,rv,boost0,boost1,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.b0,h.so,h.pay.pos,re,ue,cm,hk,boost0,g0x0,wax0,wax1,wax2,d1x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.pay.pos,uk,cm,hk,boost0,g0x0,wax1,wax2,d1x0,d2x0,d3x0,d4x3]
       ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ue,cm,hk,boost0,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.pay.pos,um,cm,boost0,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,vr,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,hk,boost0,g0x0,wax1,wax2,d1x1,d2x0,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,av,cm,rb,hs,boost0,boost1,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,uv,cm,hk,rv,boost0,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.limit,h.pay.pos,av,rb,hk,rv,boost0,boost1,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (0) with d4x0|d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.b0,h.so,h.pay.pos,re,ue,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.pay.pos,uk,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x3]
       ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,ue,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x1,d4x0]
     ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.limit,h.pay.pos,av,cm,rb,hk,rv,boost0,boost1,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (357) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,cm,la,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,av,hg,high.eq,boost0,wax0,wax1,wax2,d2x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,d1x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·linarith only[h.q.hX,h.q.he.2,h.q.ha,av,cm,lm,high.w2,boost0,wax0,wax1,wax2,d0x1,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.ha,av,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,d0x1,d0x3,d1x0,d5x0]
         ·linarith only[high.eq,g0x0,wax0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.ha,av,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x2,d0x3,d2x0,d4x0]
       ·rcases step53 p (3358) with d4x0|d4x0
        ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d4x0]
        ·rcases step53 k (853) with d5x0|d5x0
         ·linarith only[h.q.hX,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hi,ut,cm,lm,boost0,g0x0,wax1,wax2,d0x0,d0x2,d0x3,d2x0,d3x0,d5x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·linarith only[lm,high.eq,high.w2,high.w5,g0x0,wax0,d0x1,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,ut,av,cm,high.eq,boost0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.2,d0x1,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,d0x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,av,cm,ie,lm,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,av,cm,ie,lm,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x1,y]
