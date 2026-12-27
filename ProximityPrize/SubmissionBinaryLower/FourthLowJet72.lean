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
theorem F238r6144n369:RulesB72 .f 128 ⟨163546626821493293216352,147410199741559487829760,-173818297637381504397728,33726361942139622260920,107401450310528787863880,-141127812252668410124800,-11264609581603868014920,0,23946103462611695651345,221124992985159019014400,3318444931591603330560,-16583274311827816778240,-73180819405299881260320,0,5635731224575832977755,2798536191994014764450,1408076197700483501865⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
   ·linarith only[t0,ue,h.q.hi,erz,h.q.hc,h.bi,ezr,h.pay.pos,h.pay.pole.1,d0x0,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,l0,x0,y0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,t0]
   ·linarith only[d0x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,y0,d0x0,t0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,h.q.hL,h.q.hX,y0,ezr,d1x0,t0]
    ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,h.q.hX,y0,h.q.hi,bzero,t0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,d1x0,h.q.hv.2,h.q.hL,h.q.hX,y0,d2x0,bzero,t0]
     ·linarith only[d2x0,erz,h.limit,h.q.hc,h.bi,hz.hw,h.q.hv.2,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·linarith only[d2x0,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.limit,d2x1,d1x0,h.q.hr,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hv.1,ezr,d1x0,h.q.hc,h.bi,erz,h.q.he.1,d1x2,ut,h.q.hL,h.q.hX,y0,bzero,t0]
     ·linarith only[d2x0,d1x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
     ·linarith only[d2x0,d1x0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d1x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d4x0,bzero,t0]
       ·linarith only[d4x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[d4x0,h.q.hv.1,d4x1,h.q.he.1,h.q.hc,h.bi,ezr,h.limit,d1x0,h.q.hr,h.q.hL,h.q.hX,y0,erz,bzero,t0]
       ·linarith only[d4x0,h.q.hv.1,d1x3,ezr,h.q.hc,h.bi,h.q.he.1,erz,d1x0,un,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[d4x0,d1x0,re,h.limit,h.q.hc,h.bi,erz,ezr,h.q.he.1,h.q.hv.2,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[d4x0,d1x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d1x3,d3x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d4x0,bzero,t0]
       ·linarith only[d4x0,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,h.bi,d1x0,erz,h.q.he.1,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.limit,d4x1,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,ezr,d1x0,h.q.hL,h.q.hX,y0,ez,bzero,t0]
       ·linarith only[d4x0,h.q.hv.1,d1x3,h.q.hc,h.bi,d1x0,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hr,erz,h.q.hc,h.bi,ezr,h.limit,re,d1x0,ut,h.q.hL,h.q.hX,y0,bzero,t0]
       ·linarith only[d4x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hc,h.bi,d1x0,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d1x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d4x0,bzero,t0]
       ·linarith only[h.q.hv.2,h.q.he.1,d1x0,h.limit,erz,h.q.hc,h.bi,d4x0,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,y0,ut,bzero,t0]
       ·linarith only[erz,h.q.he.1,ut,ez,h.q.hc,h.bi,h.limit,d4x1,ezr,d1x0,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[ezr,h.q.hv.1,d1x3,h.q.hc,h.bi,erz,d4x0,h.q.he.1,d1x0,h.q.hr,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,re,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[d4x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d3x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d4x0,bzero,t0]
       ·linarith only[h.q.hr,d1x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d4x0,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.bi,un,h.q.he.1,ezr,d4x1,d1x0,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[erz,d4x0,d1x3,ezr,re,h.q.hc,h.bi,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ezr,h.q.he.1,h.q.hc,h.bi,un,h.q.hv.2,d4x0,d1x0,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[d4x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,d2x0,d3x0,d1x0,ut,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[d1x3,d3x1,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,d1x0,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[d1x3,d3x0,d2x0,h.q.hr,h.q.hc,h.bi,d1x0,h.q.hv.1,ezr,h.q.he.1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[d3x0,d2x0,ezr,h.q.hv.1,h.q.hc,h.bi,d1x3,h.q.he.1,d1x0,re,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[d3x0,d2x0,h.q.hi,h.q.he.1,d1x2,h.q.hc,h.bi,ut,ezr,d1x0,h.q.hL,h.q.hX,y0,erz,bzero,t0]
    ·linarith only[d1x3,d1x0,ez,h.q.hr,d1x2,h.q.hc,h.bi,erz,h.q.hv.1,re,ut,h.q.hL,h.q.hX,y0,bzero,t0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,d1x0,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d2x0,h.q.hr,erz,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[ezr,d3x1,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,erz,d1x0,h.limit,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d1x3,d3x0,h.q.he.1,re,erz,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d3x0,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,d1x0,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
      ·linarith only[d3x0,d1x0,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x1,erz,d2x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,d3x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[d3x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[d1x0,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,d3x0,ezr,un,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[d3x0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
     ·linarith only[d1x3,d2x0,h.q.he.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d1x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d3x0,h.q.hv.1,d1x0,h.q.hL,h.q.hX,y0,ut,bzero,t0]
      ·linarith only[ezr,h.q.hr,erz,d3x1,h.q.he.1,h.q.hc,h.bi,h.limit,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hr,erz,d3x0,h.q.hv.2,h.q.hc,h.bi,hz.hw,d1x3,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[d3x0,h.q.hv.2,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d1x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.q.hr,d1x0,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,d3x0,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,ezr,d3x1,d1x0,ut,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
      ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,d3x0,d1x3,h.q.hr,d1x0,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[erz,ezr,h.q.hv.2,d3x0,h.q.hc,h.bi,h.q.hv.1,h.limit,un,d1x0,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,d1x0,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d2x0,h.q.hr,erz,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[h.q.hv.2,d3x1,h.q.hr,h.q.hc,h.bi,h.q.hv.1,erz,ezr,d1x0,h.limit,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[d1x3,d3x0,erz,d1x0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[d3x0,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,d1x0,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
      ·linarith only[d3x0,d1x0,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,h.q.hX,y0,erz,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d1x3,d2x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,d3x0,d1x0,erz,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[d3x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[d1x0,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,re,h.limit,d3x0,ezr,ut,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
     ·linarith only[d1x3,d2x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d1x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,d3x0,h.q.hv.1,d1x0,h.q.hL,h.q.hX,y0,ut,bzero,t0]
      ·linarith only[erz,d3x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hv.1,d3x0,h.q.hr,erz,h.q.hc,h.bi,hz.hw,d1x3,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d3x0,h.q.hr,ezr,re,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[d3x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d2x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d1x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,y0,d3x0,bzero,t0]
      ·linarith only[h.q.hr,d1x0,h.q.he.1,h.limit,h.q.hc,h.bi,erz,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.he.1,ezr,re,ez,h.q.hc,h.bi,ut,erz,d3x1,d1x0,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
      ·linarith only[h.q.hr,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,d3x0,d1x3,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hv.1,h.q.hv.2,d3x0,h.q.he.1,h.q.hc,h.bi,erz,h.limit,d1x0,un,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[d3x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·linarith only[kwz,d1x0,h.q.hv.1,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,ut,h.q.hL,h.q.hX,y0,d0x0,bzero,d2x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·linarith only[d5x0,d0x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·linarith only[d0x0,d7x0,d1x0,d4x0,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,h.q.hK,ut,h.q.hL,h.q.hX,y0,bzero]
          ·linarith only[d4x0,h.q.he.2,d7x0,ay,h.q.hc,h.bi,d5x1,h.q.hi,h.pay.pos,d0x0,ut,h.q.hL,h.q.hX,y0,d6x0,bzero,d2x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.so,d7x0,h.q.hv.1,h.q.hc,h.b0,d1x0,h.q.he.1,h.pay.pos,d0x0,ut,h.q.hL,h.q.hX,y0,bzero,d2x0]
          ·linarith only[d4x0,ez,d1x0,h.q.hi,h.q.hc,h.bi,d7x0,h.pay.pos,d0x0,ut,h.q.hL,h.q.hX,y0,bzero,d2x0]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,h.pay.floor,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[d5x3,ez,h.so,d5x1,h.q.hc,h.b0,d5x2,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
        ·linarith only[ez,h.q.hi,h.so,d5x1,h.q.hc,h.b0,d5x2,h.pay.floor,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[h.q.hi,d4x0,h.so,d5x1,h.q.hc,h.b0,d5x3,d5x2,d0x0,ut,h.q.hL,h.q.hX,y0,h.q.he.2,bzero,tf]
        ·linarith only[h.q.he.2,ez,h.so,d5x1,h.q.hc,h.b0,d5x3,d5x2,d0x0,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x0,d4x0,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,ez,h.q.hL,h.q.hX,y0,d0x0,bzero,tf]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,d1x0,h.q.hc,h.bi,h.q.hi,ut,h.pay.pos,d0x0,d4x0,h.q.hL,h.q.hX,y0,bzero,d2x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[ut,d4x0,h.q.hi,h.q.hc,h.bi,kz,d3x1,h.pay.pos,d0x0,ez,h.q.hL,h.q.hX,y0,bzero,tf]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[kwz,h.q.hv.1,d2x0,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[d0x0,d1x0,d3x0]
      ·linarith only[d3x0,un,h.q.hK,d2x0,d0x1,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,bone,h.q.hL,h.q.hX,y0,h.q.he.2]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·linarith only[kwz,h.q.hv.1,ez,d3x0,tf]
      ·linarith only[h.q.he.2,d2x1,d3x0,h.q.hi,h.q.hc,h.bi,d1x4,bone,av,d0x1,h.q.hL,h.q.hX,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.q.ha,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.bi,z0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,hg]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[d1x0,h.q.hv.1,h.so,h.q.ha,h.q.hi,h.q.hc,h.b0,h.q.he.1,z0x0,h.pay.pos,av,bone,h.q.hL,h.q.hX,z0x1,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.bi,z0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.q.he.1,bzero,hg]
  ·linarith only[h.so,z0x0,h.q.hc,her,gr,h.bi,h.q.hi,ie,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,um,bzero,h.q.he.1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax0,hX,wax1,lmu,h.q.he.1,bzero,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,wax3,xmu,h.q.he.1,bzero,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hv.1,h.q.hi,h.pay.pos,av,bone,hg,d0x0,xmu,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,xmu,lmu,h.q.he.1,bzero,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,ie,d0x0,h.q.hc,h.b0,un,h.q.hi,h.pay.pos,av,bone,h.q.hr,cm,xmu,lmu,bzero,wax2]
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hi,g0x0,h.bi,h.q.he.1,ie,h.pay.pos,ur,d1x0,wax1,cm,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,h.q.hs,h.q.he.1,d1x0,h.q.hi,g0x0,h.bi,h.q.hv.1,h.pay.pos,bone,un,wax1,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,h.q.hv.1,cm,h.pay.pos,av,bone,y,xmu,h.q.hr,lmu,bzero,g0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.bi,cm,h.pay.pos,uv,bone,y,d1x0,xmu,lmu,h.q.he.1,bzero,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,g0x0]
     ·linarith only[ur,d1x0,re,ue,ie,d0x0,h.bi,h.so,h.q.hi,h.pay.pos,bone,uk,d2x1,xmu,y,bzero,g0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[ur,d1x0,re,ue,ie,uk,xmu,h.bi,h.so,h.q.hi,h.pay.pos,d3x0,d1x1,d2x1,y,bzero,d2x0]
      ·linarith only[d1x0,re,h.q.hK,ie,d0x0,xmu,h.bi,h.so,h.q.hi,h.pay.pos,bone,un,h.q.hr,d3x0,d2x1,y,d2x0]
     ·linarith only[ur,d1x0,re,ue,ie,d2x1,d0x0,h.bi,h.so,h.q.hi,h.pay.pos,bone,uk,xmu,y,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
    ·linarith only[h.q.hv.1,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,d0x0,un,h.q.hL,h.q.hX,wax1,bzero,wax0]
    ·linarith only[d0x0,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,h.q.hL,h.q.hX,wax1,av,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
    ·rcases step53 r (89) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.so,d1x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d0x0,h.q.hL,wax1,wax2,bzero,wax0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (83) with d4x0|d4x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d4x0,g0x0,h.b0,cm,d1x0,h.so,d2x0,d0x0,h.q.hL,wax1,wax2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d1x0,d2x0,g0x0,h.bi,d3x0,cm,h.pay.pos,d4x0,d0x0,h.q.hL,wax1,wax2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d3x1,h.pay.pos,h.q.hc,d3x0,h.b0,hg,d2x0,d0x0,h.q.hL,wax1,wax2,bzero,wax0]
      ·rcases step53 r (91) with d3x0|d3x0
       ·linarith only[high.eq,h.so,d2x2,h.q.hv.1,h.q.hc,d3x0,ie,hg,h.b0,um,d0x0,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
       ·linarith only[d3x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.bi,d0x0,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
    ·linarith only[h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d0x0,un,h.q.hv.1,h.q.hL,wax1,wax2,av,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[d0x1,h.q.hi,h.q.he.1,h.q.ha,lm,g0x0,h.bi,ie,cm,high.eq,bone,av,wax1,h.q.hX,wax2,d0x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d2x0,high.eq,g0x0,h.q.he.2,d1x0,wax0]
      ·linarith only[av,d0x2,d1x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d2x0,h.q.hv.2,d0x0,h.q.hv.1,wax1,h.q.hX,wax2,bzero,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·linarith only[d0x3,high.eq,d2x0,d3x0,ie,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d1x0,bzero,wax0]
       ·linarith only[h.q.he.1,high.eq,h.q.hi,d1x0,g0x0,h.bi,cm,d3x0,ie,d0x0,ut,wax1,h.q.hX,wax2,d0x1,bzero,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d2x0,h.q.hi,g0x0,h.bi,ie,cm,uv,d0x0,wax1,h.q.hX,wax2,d2x1,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,bzero,wax0]
     ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
    ·linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hv.1,lm,high.eq,ie,g0x0,h.bi,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,g0x0,h.bi,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,bzero,g0x0]

