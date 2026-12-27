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
  ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
   ·linarith only[t0,ue,h.q.hi,erz,h.q.hc,h.bi,ezr,h.pay.pos,h.pay.pole.1,q3,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,l0,x0,y0,q3]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·linarith only[hz.hw,h.q.he.1,az,q3,h.b0,h.q.hv.1,h.q.hv.2,h.so,t0]
   ·linarith only[q9,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,y0,q3,t0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,q5⟩|⟨q1,q6,j1,q5⟩|⟨q1,q6,j1,q5⟩|⟨q1,q6,j1,q5⟩|⟨q1,q6,j1,q5⟩
    ·linarith only[q6,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,h.q.hL,h.q.hX,y0,ezr,q1,t0]
    ·linarith only[q3,h.limit,ez,ezr,q1,h.q.hc,h.bi,q6,un,re,h.q.hL,h.q.hX,y0,h.q.hi,bzero,t0]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·linarith only[q5,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,q1,h.q.hv.2,h.q.hL,h.q.hX,y0,q2,bzero,t0]
     ·linarith only[q2,erz,h.limit,h.q.hc,h.bi,hz.hw,h.q.hv.2,h.q.he.1,q1,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·linarith only[q2,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.limit,q8,q1,h.q.hr,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
     ·linarith only[q2,h.q.hv.2,h.q.hv.1,ezr,q1,h.q.hc,h.bi,erz,h.q.he.1,j1,ut,h.q.hL,h.q.hX,y0,bzero,t0]
     ·linarith only[q2,q1,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
     ·linarith only[q2,q1,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·linarith only[q1,q4]
       ·linarith only[q6,q4]
       ·linarith only[q5,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q0,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q4,bzero,t0]
       ·linarith only[q4,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,q1,ut,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[q4,h.q.hv.1,j2,h.q.he.1,h.q.hc,h.bi,ezr,h.limit,q1,h.q.hr,h.q.hL,h.q.hX,y0,erz,bzero,t0]
       ·linarith only[q4,h.q.hv.1,q5,ezr,h.q.hc,h.bi,h.q.he.1,erz,q1,un,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[q4,q1,re,h.limit,h.q.hc,h.bi,erz,ezr,h.q.he.1,h.q.hv.2,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[q4,q1,h.q.he.1,h.limit,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q5,q7,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q4,bzero,t0]
       ·linarith only[q4,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,h.bi,q1,erz,h.q.he.1,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.limit,j2,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,ezr,q1,h.q.hL,h.q.hX,y0,ez,bzero,t0]
       ·linarith only[q4,h.q.hv.1,q5,h.q.hc,h.bi,q1,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[q4,h.q.hv.2,h.q.hr,erz,h.q.hc,h.bi,ezr,h.limit,re,q1,ut,h.q.hL,h.q.hX,y0,bzero,t0]
       ·linarith only[q4,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·linarith only[q5,q0,h.q.hv.1,h.q.hc,h.bi,q1,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q4,bzero,t0]
       ·linarith only[h.q.hv.2,h.q.he.1,q1,h.limit,erz,h.q.hc,h.bi,q4,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,y0,ut,bzero,t0]
       ·linarith only[erz,h.q.he.1,ut,ez,h.q.hc,h.bi,h.limit,j2,ezr,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[ezr,h.q.hv.1,q5,h.q.hc,h.bi,erz,q4,h.q.he.1,q1,h.q.hr,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[q4,erz,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,re,q1,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[q4,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j2⟩|q4|q4|q4
       ·linarith only[q4,q1]
       ·linarith only[q6,q4]
       ·linarith only[q0,h.q.hr,q5,h.q.he.1,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q4,bzero,t0]
       ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,erz,h.q.hc,h.bi,q4,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.bi,un,h.q.he.1,ezr,j2,q1,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[erz,q4,q5,ezr,re,h.q.hc,h.bi,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ezr,h.q.he.1,h.q.hc,h.bi,un,h.q.hv.2,q4,q1,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[q4,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,erz,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,q2,q0,q1,ut,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[q5,q7,q2,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,q1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q5,q0,q2,h.q.hr,h.q.hc,h.bi,q1,h.q.hv.1,ezr,h.q.he.1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q0,q2,ezr,h.q.hv.1,h.q.hc,h.bi,q5,h.q.he.1,q1,re,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q0,q2,h.q.hi,h.q.he.1,j1,h.q.hc,h.bi,ut,ezr,q1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
    ·linarith only[q5,q1,ez,h.q.hr,j1,h.q.hc,h.bi,erz,h.q.hv.1,re,ut,h.q.hL,h.q.hX,y0,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,h.q.hr,erz,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[ezr,q7,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,erz,q1,h.limit,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q5,q0,h.q.he.1,re,erz,h.q.hc,h.bi,h.q.hv.1,ezr,q1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q0,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,q1,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
      ·linarith only[q0,q1,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q8,erz,q2,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,q0,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[q7,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q5,q0,h.q.he.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q1,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[q1,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,q0,ezr,un,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[q0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,q1,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,h.q.he.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,q0,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,ut,bzero,t0]
      ·linarith only[ezr,h.q.hr,erz,q7,h.q.he.1,h.q.hc,h.bi,h.limit,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hr,erz,q0,h.q.hv.2,h.q.hc,h.bi,hz.hw,q5,q1,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[q0,h.q.hv.2,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,q1,ut,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[q0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.q.hr,q1,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,q0,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,ezr,q7,q1,ut,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
      ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,q0,q5,h.q.hr,q1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[erz,ezr,h.q.hv.2,q0,h.q.hc,h.bi,h.q.hv.1,h.limit,un,q1,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[q0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q0,q6]
      ·linarith only[q5,q1,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,h.q.hr,erz,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[h.q.hv.2,q7,h.q.hr,h.q.hc,h.bi,h.q.hv.1,erz,ezr,q1,h.limit,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
      ·linarith only[q5,q0,erz,q1,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[q0,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,q1,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
      ·linarith only[q0,q1,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,h.q.hX,y0,erz,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,q8,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,q0,q1,erz,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[q7,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q5,q0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q1,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
      ·linarith only[q1,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,re,h.limit,q0,ezr,ut,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[q0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,q1,ut,h.q.hL,h.q.hX,y0,hz.hw,bzero,t0]
     ·linarith only[q5,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,q0,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,ut,bzero,t0]
      ·linarith only[erz,q7,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hv.1,q0,h.q.hr,erz,h.q.hc,h.bi,hz.hw,q5,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q0,h.q.hr,ezr,re,h.q.hc,h.bi,erz,h.limit,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[q0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q1,q0]
      ·linarith only[q0,q6]
      ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q0,bzero,t0]
      ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,h.q.hc,h.bi,erz,q0,h.q.hv.1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.he.1,ezr,re,ez,h.q.hc,h.bi,ut,erz,q7,q1,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
      ·linarith only[h.q.hr,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,q0,q5,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
      ·linarith only[h.q.hv.1,h.q.hv.2,q0,h.q.he.1,h.q.hc,h.bi,erz,h.limit,q1,un,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·linarith only[q0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with q3|⟨q3,q9,j8⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[kwz,q1,h.q.hv.1,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,ut,h.q.hL,h.q.hX,y0,q3,bzero,q2]
     ·rcases h.neg hz with q0|⟨q0,q7⟩
      ·rcases h.vCases with q4|⟨q4,j2,f4,f5,f6,f7⟩
       ·rcases h.zeros60 with ⟨j5,j0⟩|⟨j5,j0⟩|⟨j5,j0,j3,j6⟩|⟨j5,j0,j3,j6⟩|⟨j5,j0,j3,j6⟩|⟨j5,j0,j3,j6⟩|⟨j5,j0,j3,j6⟩
        ·linarith only[j5,q3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
         ·rcases step53 r (32) with j7|j7
          ·linarith only[q3,j7,q1,q4,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,h.q.hK,ut,h.q.hL,h.q.hX,y0,bzero]
          ·linarith only[q4,h.q.he.2,j7,ay,h.q.hc,h.bi,j0,h.q.hi,h.pay.pos,q3,ut,h.q.hL,h.q.hX,y0,f1,bzero,q2]
         ·rcases step53 k (0) with j7|j7
          ·linarith only[h.so,j7,h.q.hv.1,h.q.hc,h.b0,q1,h.q.he.1,h.pay.pos,q3,ut,h.q.hL,h.q.hX,y0,bzero,q2]
          ·linarith only[q4,ez,q1,h.q.hi,h.q.hc,h.bi,j7,h.pay.pos,q3,ut,h.q.hL,h.q.hX,y0,bzero,q2]
        ·linarith only[ez,h.q.hi,h.so,j0,h.q.hc,h.b0,j3,h.pay.floor,h.q.he.2,q3,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[j6,ez,h.so,j0,h.q.hc,h.b0,j3,h.q.he.2,q3,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
        ·linarith only[ez,h.q.hi,h.so,j0,h.q.hc,h.b0,j3,h.pay.floor,h.q.he.2,q3,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[h.q.hi,q4,h.so,j0,h.q.hc,h.b0,j6,j3,q3,ut,h.q.hL,h.q.hX,y0,h.q.he.2,bzero,tf]
        ·linarith only[h.q.he.2,ez,h.so,j0,h.q.hc,h.b0,j6,j3,q3,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[q0,q4,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,ez,h.q.hL,h.q.hX,y0,q3,bzero,tf]
      ·rcases h.vCases with q4|⟨q4,j2,f4,f5,f6,f7⟩
       ·linarith only[q0,q1,h.q.hc,h.bi,h.q.hi,ut,h.pay.pos,q3,q4,h.q.hL,h.q.hX,y0,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[ut,q4,h.q.hi,h.q.hc,h.bi,kz,q7,h.pay.pos,q3,ez,h.q.hL,h.q.hX,y0,bzero,tf]
   ·rcases h.uCases with q1|⟨q1,q6,j1,q5,f2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[kwz,h.q.hv.1,q2,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q3,q1,q0]
      ·linarith only[q0,un,h.q.hK,q2,q9,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,bone,h.q.hL,h.q.hX,y0,h.q.he.2]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[kwz,h.q.hv.1,ez,q0,tf]
      ·linarith only[h.q.he.2,q8,q0,h.q.hi,h.q.hc,h.bi,f2,bone,av,q9,h.q.hL,h.q.hX,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f0,j9⟩|⟨f0,j9⟩
  ·rcases hf with q3|q3
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.so,q3,h.q.hi,av,h.q.hc,h.b0,ie,h.q.ha,h.pay.pos,bone,h.q.hL,h.q.hX,j9,h.q.he.1,bzero,hg]
    ·linarith only[h.so,q1,ie,h.q.hi,h.q.hc,h.bi,f0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j9,h.q.he.1,bzero,hg]
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.q.hv.1,h.so,h.q.ha,h.q.hi,h.q.hc,h.b0,h.q.he.1,f0,h.pay.pos,av,bone,h.q.hL,h.q.hX,j9,bzero,hg]
    ·linarith only[h.so,q1,ie,h.q.hi,h.q.hc,h.bi,f0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j9,h.q.he.1,bzero,hg]
  ·linarith only[h.so,f0,h.q.hc,her,gr,h.bi,h.q.hi,ie,h.pay.pos,bone,h.q.hL,h.q.hX,j9,um,bzero,h.q.he.1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y2:=h.q.he.1;have y4:=h.q.hv.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.bi;have o7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[hk,y2,o7,h.q.ha,q3,y6,h.b0,y4,y9,y1,av,bone,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[o7,hk,y9,q3,y6,o5,ie,y1,uv,bone,wax0,hX,wax1,lmu,y2,bzero,hg]
   ·rcases nu with q3|q3
    ·linarith only[hk,y2,o7,h.q.ha,q3,y6,h.b0,y4,y9,y1,av,bone,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[o7,hk,y9,q3,y6,o5,ie,y1,uv,bone,hg,wax0,wax3,xmu,y2,bzero,wax1]
   ·rcases nu with q3|q3
    ·linarith only[hk,y2,o7,h.q.ha,wax0,y6,h.b0,y4,y9,y1,av,bone,hg,q3,xmu,lmu,bzero,wax3]
    ·linarith only[o7,hk,y9,wax0,y6,o5,ie,y1,uv,bone,hg,q3,xmu,lmu,y2,bzero,wax3]
   ·rcases nu with q3|q3
    ·linarith only[hk,y2,o7,ie,q3,y6,h.b0,un,y9,y1,av,bone,h.q.hr,cm,xmu,lmu,bzero,wax2]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·linarith only[o7,hk,y9,g0x0,o5,y2,ie,y1,ur,q1,wax1,cm,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,h.q.hs,y2,q1,y9,g0x0,o5,y4,y1,bone,un,wax1,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[hk,y2,o7,h.q.ha,q3,y9,h.b0,y4,cm,y1,av,bone,y,xmu,h.q.hr,lmu,bzero,g0x0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[o7,hk,y9,q3,ie,o5,cm,y1,uv,bone,y,q1,xmu,lmu,y2,bzero,g0x0]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q2,g0x0]
     ·linarith only[ur,q1,re,ue,ie,q3,o5,o7,y9,y1,bone,uk,q8,xmu,y,bzero,g0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[ur,q1,re,ue,ie,uk,xmu,o5,o7,y9,y1,q0,q6,q8,y,bzero,q2]
      ·linarith only[q1,re,h.q.hK,ie,q3,xmu,o5,o7,y9,y1,bone,un,h.q.hr,q0,q8,y,q2]
     ·linarith only[ur,q1,re,ue,ie,q8,q3,o5,o7,y9,y1,bone,uk,xmu,y,bzero,cm]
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
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[h.q.hv.1,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,q3,un,h.q.hL,h.q.hX,wax1,bzero,wax0]
    ·linarith only[q3,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,h.q.hL,h.q.hX,wax1,av,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·rcases step53 r (89) with q1|q1
     ·linarith only[h.q.hv.1,h.so,q1,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q3,h.q.hL,wax1,wax2,bzero,wax0]
     ·rcases h.uCases with q2|⟨q2,q8,f3,f8,f9⟩
      ·rcases h.vCases with q0|⟨q0,q7,g1,g2,g3,g4⟩
       ·rcases step53 k (83) with q4|q4
        ·linarith only[ie,h.pay.pos,h.q.hv.1,q4,g0x0,h.b0,cm,q1,h.so,q2,q3,h.q.hL,wax1,wax2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,q1,q2,g0x0,h.bi,q0,cm,h.pay.pos,q4,q3,h.q.hL,wax1,wax2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,q7,h.pay.pos,h.q.hc,q0,h.b0,hg,q2,q3,h.q.hL,wax1,wax2,bzero,wax0]
      ·rcases step53 r (91) with q0|q0
       ·linarith only[high.eq,h.so,f3,h.q.hv.1,h.q.hc,q0,ie,hg,h.b0,um,q3,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
       ·linarith only[q0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.bi,q3,h.q.hL,wax1,wax2,h.pay.pos,bzero,wax0]
    ·linarith only[h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q3,un,h.q.hv.1,h.q.hL,wax1,wax2,av,wax0]
   ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j8,j4⟩|⟨q3,q9,j8,j4⟩|⟨q3,q9,j8,j4,g0⟩|⟨q3,q9,j8,j4,g0⟩
    ·linarith only[q9,h.q.hi,h.q.he.1,h.q.ha,lm,g0x0,h.bi,ie,cm,high.eq,bone,av,wax1,h.q.hX,wax2,q3,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q2|q2
      ·linarith only[j4,h.q.hv.1,h.q.hv.2,q9,q2,high.eq,g0x0,h.q.he.2,q1,wax0]
      ·linarith only[av,j8,q1,h.q.ha,high.eq,h.q.hc,h.bi,hg,q2,h.q.hv.2,q3,h.q.hv.1,wax1,h.q.hX,wax2,bzero,wax0]
     ·rcases h.vCases with q2|⟨q2,q8,f3,f8,f9,g5⟩
      ·rcases step53 p (399) with q0|q0
       ·linarith only[j4,high.eq,q2,q0,ie,g0x0,h.bi,q9,cm,q3,ut,wax1,h.q.hX,wax2,q1,bzero,wax0]
       ·linarith only[h.q.he.1,high.eq,h.q.hi,q1,g0x0,h.bi,cm,q0,ie,q3,ut,wax1,h.q.hX,wax2,q9,bzero,wax0]
      ·linarith only[j4,high.eq,high.w2,q2,h.q.hi,g0x0,h.bi,ie,cm,uv,q3,wax1,h.q.hX,wax2,q8,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q6,j1,q5,f2,g6⟩
     ·linarith only[j4,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,q9,q1,q3,ut,wax1,h.q.hX,wax2,high.eq,bzero,wax0]
     ·linarith only[h.q.hi,j8,high.w2,h.q.he.2,q1,q6]
    ·linarith only[j4,h.q.hv.1,cm,high.eq,lm,q9,g0x0,h.bi,h.q.he.1,q3,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
    ·linarith only[j4,h.q.he.1,h.q.hv.1,q9,high.eq,g0x0,h.bi,cm,lm,q3,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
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

