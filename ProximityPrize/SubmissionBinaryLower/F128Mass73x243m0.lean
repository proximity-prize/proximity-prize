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
theorem F128Mass73x243m0:RulesB72 .f 128 ⟨38475149855408861130834802772356391985664,38475149855408861130834802772356391985664,-57648528203821730748870388581050122363392,2145570048510138538276617503738624229804,29781528719159505959612996365202275015252,-31927098767669644497889613868940899245056,2145570048510138538276617503738624229804,0,32732686275745864894292150558021997239116,57648528203821730748870388581050122363392,1241133866303511649381767831366335225344,0,-22053029593978331385357912168511230951078,0,1453952213798712394217838743183326704582,0,541240691292782726949551906525930804425⟩:=by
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
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,boost0,t0,l0,y0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,h.pay.pos,re,ezr,erz,az,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,h.pay.pos,h.pay.floor,rb,ez,ezr,boost0,boost1,t0,y0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.limit,h.pay.floor,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ut,erz,hz.hw,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,hz.hw,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d2x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,erz,az,t0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.limit,h.pay.pole.1,um,boost1,t0,y0,d1x2,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ez,ezr,boost0,t0,y0,d0x0,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.limit,h.pay.pos,rb,ezr,boost0,boost1,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ezr,erz,boost0,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.limit,ez,ezr,boost0,t0,y0,d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,un,ezr,erz,boost0,t0,y0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ezr,erz,boost0,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,ezr,erz,boost0,t0,y0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,h.pay.pole.1,h.pay.floor,rb,ez,ezr,boost1,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,un,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ezr,boost0,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.q.ha,ut,erz,boost0,t0,y0,d1x0,d1x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ezr,boost0,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ezr,boost0,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,boost0,t0,y0,d0x0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.limit,re,ut,ez,boost0,boost1,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hs,h.limit,h.pay.pole.1,um,ez,boost1,t0,y0,d1x2,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ez,ezr,boost0,t0,y0,d0x0,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.limit,h.pay.pos,rb,ezr,boost0,boost1,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,re,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.limit,ez,ezr,boost0,t0,y0,d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ezr,erz,boost0,t0,y0,d0x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,un,ezr,erz,boost0,t0,y0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,h.pay.pole.1,h.pay.floor,rb,ez,ezr,boost1,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,un,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ezr,boost0,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ezr,boost0,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,ut,boost0,boost1,t0,y0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,re,ut,av,erz,boost0,boost1,t0,y0,d1x3,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ez,ezr,boost0,t0,y0,d0x0,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.limit,h.pay.pos,rb,ezr,boost0,boost1,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.limit,rb,ezr,boost0,boost1,t0,y0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,un,ezr,erz,boost0,t0,y0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ezr,boost0,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.limit,ezr,boost0,t0,y0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,un,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d1x3,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.limit,h.pay.pos,ezr,boost0,t0,y0,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.limit,un,ezr,erz,boost0,t0,y0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d1x3,d4x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.limit,h.pay.pos,re,un,av,erz,boost0,boost1,t0,y0,vw,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,h.pay.pos,re,rb,ezr,boost0,boost1,t0,y0,d0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,ezr,erz,az,boost0,t0,y0,d0x1,vr,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,av,ez,boost0,t0,y0,d0x1,vr,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.limit,h.pay.pole.1,re,um,boost1,t0,y0,d0x1,d1x2,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x4,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,h.pay.pos,rb,ez,ezr,boost0,boost1,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,av,rb,erz,boost0,boost1,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,ezr,erz,boost0,t0,y0,d0x1,vr,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,ezr,erz,boost0,t0,y0,d0x1,ve,vr,d1x2,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,av,rb,ez,boost0,boost1,t0,y0,d0x1,vr,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.limit,h.pay.pole.1,um,ez,boost1,t0,y0,d0x1,d1x2,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x4,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,rb,ez,ezr,boost0,boost1,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,av,rb,erz,boost0,boost1,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,ezr,erz,boost0,t0,y0,d0x1,vr,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,av,ezr,erz,boost0,t0,y0,d0x1,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,av,rb,ez,boost0,boost1,t0,y0,d0x1,vr,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.limit,re,av,erz,boost0,boost1,t0,y0,d0x1,d1x2,d2x1]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x4,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,h.pay.pos,rb,ez,ezr,boost0,boost1,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,av,rb,erz,boost0,boost1,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,rb,ezr,erz,boost0,boost1,t0,y0,d0x1,vr,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,ezr,erz,boost0,t0,y0,d0x1,vr,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,av,ezr,erz,boost0,t0,y0,d0x1,vr,d3x0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.pay.pos,ut,ez,kwz,boost0,tf,y0,d0x0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,ut,ez,kwz,boost0,boost1,y0,d1x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,boost0,y0,d0x0,d2x0,d3x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d1x0,d4x1,d4x3,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.pay.pos,ut,ez,kwz,boost0,tf,y0,d0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,ez,kwz,boost0,y0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,boost0,y0,d0x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·linarith only[tf,d1x1,d3x0,ve,d4x0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,y0,d1x1,d3x1,ve,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.pay.pos,av,boost0,y0,d3x1,d4x0,d5x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,un,av,ez,boost1,y0,d0x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.pay.pos,av,ez,kwz,boost0,boost1,y0,d0x1,d0x2,d1x0,d2x0,d3x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[ut,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,uv,uk,kwz,boost0,boost1,tf,y0,d0x2,d1x0,d1x2,d2x1]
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
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.floor,av,hg,ie,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,hg,ie,boost0,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,hg,ie,boost0,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,uv,hg,ie,gr,boost0,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,hs,hL,boost0,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,hg,hk,rv,boost0,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,hs,boost0,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,hg,hk,rv,boost0,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,hs,boost0,lmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,uv,hg,ie,hk,boost0,lmu,wax0,wax3,d0x0,d1x0]
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.pay.pos,ut,cm,ie,hk,boost0,wax1,wax3,d1x0,d2x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,ie,hk,boost0,boost1,lmu,wax0,wax3,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,uv,av,ie,hk,boost0,boost1,lmu,wax0,wax3,d0x0,d2x2,d3x0]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,ur,cm,ie,hk,rv,boost0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,av,cm,hs,rv,boost0,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hs,h.limit,h.pay.pos,h.pay.floor,uv,av,cm,hk,rv,boost0,lmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,av,hg,la,hw,high.eq,high.w2,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,cm,ie,boost0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,hg,ie,high.eq,boost0,wax0,wax1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.pay.pos,h.pay.floor,av,hg,ie,la,lb,high.eq,boost0,boost1,wax0,wax1,wax3]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,cm,ie,boost0,wax0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax2,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,un,av,hg,ie,high.eq,boost0,wax0,wax2,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.he.1,h.q.ha,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,av,cm,ie,high.eq,boost0,wax0,wax1,wax2,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,un,av,hg,lm,boost0,wax0,wax1,wax2,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·linarith only[ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hi,ut,cm,ie,boost0,wax0,wax1,wax2,d0x0,d1x0,d3x0]
      ·linarith only[h.q.hi,av,cm,ie,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hi,ut,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.he.1,av,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3,d0x4]
    ·linarith only[h.q.he.1,av,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.pay.floor,av,cm,ie,high.eq,high.w2,high.w5,boost0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.pay.floor,av,cm,ie,lm,high.w2,high.w5,boost0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,lb,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,lb,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,cm,lb,hw,high.eq,high.w2,boost0,boost1,g0x1,y]
