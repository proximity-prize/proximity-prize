import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x169y0r1:Rules53 .f 128 ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,rb,ez,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d0x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d0x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,t0,y0,d0x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d2x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,t0,y0,d0x0,d1x2,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d0x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,d0x0,d4x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,t0,y0,d1x1]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,tf,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,ut,ez,kwz,y0,d0x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d0x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,ay,ez,tf,y0,d0x0,d3x1,d4x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,y0,d1x0,d5x0,d5x5,ve]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d5x0,d6x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[ya,d4x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,d0x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,d0x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,d0x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,d0x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,d0x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,d0x0,d3x1,d3x2,d3x3]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,kwz,y0,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,kwz,tf,y0,d0x1,d1x1,d2x0,d2x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,lf,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ef,gr,her,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,ue,hk,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,ue,hk,hs,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,ue,hk,hs,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,ue,cm,hk,hs,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases step53 k (83) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d4x1]
     ·rcases step53 r (91) with d2x0|d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d1x1,d3x0]
       ·rcases step53 T (2) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,d1x2,d2x0,d3x1,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x2,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,g0x0,wax0,wax1,wax2,d1x1,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x170:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,-1147651343,22252393467,-21104726124,-1147659343,0,1864944459,5000,1601268140,13942260869,-12037470168,100,702463411,1641301515,143457266⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.floor,av,erz,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ezr,erz,az,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ezr,erz,hz.hw,t0,y0,d1x3,d2x0]
     ·rcases step53 r (21) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d2x0,d4x0]
       ·linarith only[h.q.he.1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ez,erz,az,t0,y0,d2x0,d3x0,d4x0]
       ·rcases step53 p (135) with d5x0|d5x0
        ·rcases step53 a (44) with d6x0|d6x0
         ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,az,hz.hw,t0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,ut,ez,erz,t0,y0,d5x0,d6x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.zero66 with d7x0|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d1x1,d7x0]
          ·rcases step53 a (44) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,erz,t0,y0,d2x0,d3x0,d5x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,erz,y0,d3x0,d5x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,hz.hw,t0,y0,d2x0,d3x0,d5x0,d6x0,d7x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[ya,d4x0,d6x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,az,hz.hw,t0,y0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ezr,hz.hw,t0,y0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ez,az,hz.hw,t0,y0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ez,t0,y0,d0x0,d1x3]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,tf,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,y0,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,y0,d0x0,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d2x0,d2x3,d2x5,ve]
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hv.1,tf,d0x1,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,kwz,y0,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,kwz,y0,d0x0,d1x0,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·linarith only[tf,d0x1,d2x0,ve,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d0x1,d2x0,d2x5,ve,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,hs,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hk,hs,rv,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,hs,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,hs,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 w (172) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x3,d3x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x3,d3x0,d4x0]
        ·linarith only[h.q.he.2,d0x1,d1x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,y7,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x181:Rules53 .f 256 ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kwz,l0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,un,ezr,az,hz.hw,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,t0,y0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,tf,y0,d0x0,d1x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d1x0,d1x3,d1x5,ve]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,ez,tf,y0,d0x0,d0x1,d1x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,um,av,kwz,tf,y0,d0x0,d0x1,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d0x1,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·rcases step53 k (42) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,um,ut,hg,ie,hk,hs,wax0,wax1,wax3,d0x0,d1x0]
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d2x0,d3x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,um,av,hk,g0x0,wax0,wax1,wax3,d0x0,d1x0,d2x1,d3x1,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.cz,h.pay.pos,um,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0,d2x1,d4x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hk,hs,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hk,hs,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hk,hs,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,hs,rv,y,d0x0,d1x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d2x1,d3x0]
     ·rcases step53 k (141) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d1x1,d1x2,d2x0,d3x0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[d1x1,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,d1x2,d2x0,d3x1,d4x1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,d1x1,d1x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d1x0,d4x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[h.q.hc,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.cz,ut,high.eq,g0x0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·linarith only[lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d3x0]
      ·linarith only[h.q.he.2,d0x1,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x192:Rules53 .f 256 ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ezr,erz,az,t0,y0,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ezr,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,t0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,erz,az,t0,y0,d1x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.floor,ut,erz,az,t0,y0,d1x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,erz,az,hz.hw,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ez,erz,az,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,uv,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d1x0,d3x0,d3x3,d3x5,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,tf,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·linarith only[tf,d1x1,d3x0,ve,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d1x1,d3x0,d3x5,ve,d4x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,d0x1,d2x0,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,tf,y0,d0x1,d1x1,d2x0,d2x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,y0,d0x1,d1x1,d2x2,d3x0,d4x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu,y,d0x0,d1x0,d1x1,d2x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 a (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d6x2]
         ·linarith only[d0x0,d5x4]
       ·rcases step53 p (283) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (355) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d5x0,d9x0]
             ·linarith only[un,d8x0,d9x0]
            ·rcases step53 k (212) with d9x0|d9x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d2x0,d4x0,d9x0,d10x0]
              ·rcases step53 T (359) with d11x0|d11x0
               ·rcases splitGap53 h.modT (by decide) (89) with d12x0|d12x0
                ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d9x0,d10x0,d12x0]
                ·linarith only[un,d11x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d5x0,d6x0,d7x0,d9x0,d11x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d7x2]
          ·linarith only[un,d3x0,d6x4]
        ·rcases step53 r (170) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (352) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d2x0,d5x0,d9x0,d10x0]
              ·rcases step53 k (212) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,d1x1,d2x0,d8x0,d9x0,d10x0,d11x0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d5x0,d6x0,d7x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d3x0,d5x0,d6x0,d7x0,d9x0,d10x0]
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d2x0,d5x0,d6x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d7x2]
          ·linarith only[un,d3x0,d6x4]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d4x0,d5x0]
         ·rcases step53 r (172) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d5x0,d6x0]
          ·rcases step53 e (0) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ie,high.w5,g0x0,wax0,d4x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d6x0,d7x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d3x2,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases step53 r (170) with d2x0|d2x0
      ·linarith only[h.q.ha,hg,high.eq,d0x1,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d2x0,d3x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d0x0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x3,d3x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x223:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,ezr,erz,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,av,ezr,erz,az,t0,y0,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,ezr,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·rcases step53 r (85) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.he.1,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,ez,hz.hw,t0,y0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,az,hz.hw,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,erz,az,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d1x0,d3x0,d3x3,d3x5,ve]
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,tf,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,ut,ez,kwz,y0,d0x0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·linarith only[tf,d1x1,d3x0,ve,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d1x1,d3x0,d3x5,ve,d4x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,d0x1,d2x0,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uk,tf,y0,d0x1,d1x1,d2x0,d2x2,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,uk,ez,tf,y0,d0x1,d1x1,d2x0,d2x2,d5x0]
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·linarith only[um,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,y0,d0x1,d3x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,kwz,y0,d0x1,d1x1,d2x2,d3x0,d5x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,re,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,re,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0,d2x2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,cm,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,re,ut,hk,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,re,ue,hk,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,uk,ur,hk,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0,d4x1,d5x0,d5x2]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,hk,hs,xmu,g0x0,y,d1x0,d1x1,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,ue,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,ue,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (178) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (174) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0]
       ·linarith only[d0x0,d3x4]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0]
    ·rcases step53 p (1653) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,hg,lm,high.eq,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
