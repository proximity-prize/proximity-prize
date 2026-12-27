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
theorem F301e1r6144g6:RulesB72 .f 128 ⟨654157775120768813797632,589341894171361579625088,-695068359065351941552640,135981316344622137780704,428356087391324104779296,-564337403735946242560000,-42778846305779723545760,0,90125835602092057524493,0,13272279758396780032000,-65028893817960356967232,-290215623092837178599546,0,23258884482672323145536,12253137171824640906934,5347355788222465443220⟩:=by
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
  ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
   ·linarith only[t0,ue,h.q.hi,erz,h.q.hc,h.bi,ezr,h.pay.pos,h.pay.pole.1,q4,l0,x0,y0,bzero]
   ·linarith only[t0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,l0,x0,y0,q4]
  ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·linarith only[hz.hw,h.q.he.1,az,q4,h.b0,h.q.hv.1,h.q.hv.2,h.so,t0]
   ·linarith only[j1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,y0,q4,t0]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j5,q5⟩|⟨q1,q6,j5,q5⟩|⟨q1,q6,j5,q5⟩|⟨q1,q6,j5,q5⟩|⟨q1,q6,j5,q5⟩
    ·linarith only[q6,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,h.q.hL,h.q.hX,y0,ezr,q1,t0]
    ·linarith only[q4,h.limit,ez,ezr,q1,h.q.hc,h.bi,q6,un,re,h.q.hL,h.q.hX,y0,h.q.hi,bzero,t0]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q2,q6]
     ·linarith only[q5,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,q1,h.q.hv.2,h.q.hL,h.q.hX,y0,q2,bzero,t0]
     ·linarith only[q2,erz,h.limit,h.q.hc,h.bi,hz.hw,h.q.hv.2,h.q.he.1,q1,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·linarith only[q2,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.limit,q8,q1,h.q.hr,h.q.hL,h.q.hX,y0,h.q.he.1,bzero,t0]
     ·linarith only[q2,h.q.hv.2,h.q.hv.1,ezr,q1,h.q.hc,h.bi,erz,h.q.he.1,j5,ut,h.q.hL,h.q.hX,y0,bzero,t0]
     ·linarith only[q2,q1,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
     ·linarith only[q2,q1,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q2,q1]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
       ·linarith only[q1,q3]
       ·linarith only[q6,q3]
       ·linarith only[q5,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q0,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q3,bzero,t0]
       ·linarith only[q3,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,q1,ut,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[q3,h.q.hv.1,j2,h.q.he.1,h.q.hc,h.bi,ezr,h.limit,q1,h.q.hr,h.q.hL,h.q.hX,y0,erz,bzero,t0]
       ·linarith only[q3,h.q.hv.1,q5,ezr,h.q.hc,h.bi,h.q.he.1,erz,q1,un,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[q3,q1,re,h.limit,h.q.hc,h.bi,erz,ezr,h.q.he.1,h.q.hv.2,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[q3,q1,h.q.he.1,h.limit,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,h.q.hX,y0,ezr,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q5,q7,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q3,bzero,t0]
       ·linarith only[q3,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,h.bi,q1,erz,h.q.he.1,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.limit,j2,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,ezr,q1,h.q.hL,h.q.hX,y0,ez,bzero,t0]
       ·linarith only[q3,h.q.hv.1,q5,h.q.hc,h.bi,q1,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[q3,h.q.hv.2,h.q.hr,erz,h.q.hc,h.bi,ezr,h.limit,re,q1,ut,h.q.hL,h.q.hX,y0,bzero,t0]
       ·linarith only[q3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·linarith only[q5,q0,h.q.hv.1,h.q.hc,h.bi,q1,h.q.hv.2,erz,ezr,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q5,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q3,bzero,t0]
       ·linarith only[h.q.hv.2,h.q.he.1,q1,h.limit,erz,h.q.hc,h.bi,q3,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,y0,ut,bzero,t0]
       ·linarith only[erz,h.q.he.1,ut,ez,h.q.hc,h.bi,h.limit,j2,ezr,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[ezr,h.q.hv.1,q5,h.q.hc,h.bi,erz,q3,h.q.he.1,q1,h.q.hr,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[q3,erz,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,re,q1,ut,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
       ·linarith only[q3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
       ·linarith only[q3,q1]
       ·linarith only[q6,q3]
       ·linarith only[q0,h.q.hr,q5,h.q.he.1,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.q.hL,h.q.hX,y0,q3,bzero,t0]
       ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,erz,h.q.hc,h.bi,q3,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,h.q.hv.1,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.bi,un,h.q.he.1,ezr,j2,q1,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[erz,q3,q5,ezr,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q1,ut,h.q.hL,h.q.hX,y0,h.q.hv.2,bzero,t0]
       ·linarith only[h.q.hv.1,erz,ezr,h.q.he.1,h.q.hc,h.bi,un,h.q.hv.2,q3,q1,h.q.hL,h.q.hX,y0,h.limit,bzero,t0]
       ·linarith only[q3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.q.hL,h.q.hX,y0,h.q.hr,bzero,t0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
      ·linarith only[q0,q1]
      ·linarith only[q6,q0]
      ·linarith only[q5,erz,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,q2,q0,q1,ut,h.q.hL,h.q.hX,y0,bzero,t0]
      ·linarith only[q5,q7,q2,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,q1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q5,q0,q2,h.q.hr,h.q.hc,h.bi,q1,h.q.hv.1,ezr,h.q.he.1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q0,q2,ezr,h.q.hv.1,h.q.hc,h.bi,q5,h.q.he.1,q1,re,h.q.hL,h.q.hX,y0,erz,bzero,t0]
      ·linarith only[q0,q2,h.q.hi,h.q.he.1,j5,h.q.hc,h.bi,ut,ezr,q1,h.q.hL,h.q.hX,y0,erz,bzero,t0]
    ·linarith only[q5,q1,ez,h.q.hr,j5,h.q.hc,h.bi,erz,h.q.hv.1,re,ut,h.q.hL,h.q.hX,y0,bzero,t0]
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
   rcases h.fix with q4|⟨q4,j1,j8⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·linarith only[kwz,q1,h.q.hv.1,ez,tf]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,ut,h.q.hL,h.q.hX,y0,q4,bzero,q2]
     ·rcases h.neg hz with q0|⟨q0,q7⟩
      ·rcases h.vCases with q3|⟨q3,j2,f3,f5,f4,f8⟩
       ·rcases h.zeros60 with ⟨q9,j0⟩|⟨q9,j0⟩|⟨q9,j0,j3,j9⟩|⟨q9,j0,j3,j9⟩|⟨q9,j0,j3,j9⟩|⟨q9,j0,j3,j9⟩|⟨q9,j0,j3,j9⟩
        ·linarith only[q9,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
         ·rcases step53 r (32) with j6|j6
          ·linarith only[q4,j6,q1,q3,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,h.q.hK,ut,h.q.hL,h.q.hX,y0,bzero]
          ·linarith only[q3,h.q.he.2,j6,ay,h.q.hc,h.bi,j0,h.q.hi,h.pay.pos,q4,ut,h.q.hL,h.q.hX,y0,j4,bzero,q2]
         ·rcases step53 k (0) with j6|j6
          ·linarith only[h.so,j6,h.q.hv.1,h.q.hc,h.b0,q1,h.q.he.1,h.pay.pos,q4,ut,h.q.hL,h.q.hX,y0,bzero,q2]
          ·linarith only[q3,ez,q1,h.q.hi,h.q.hc,h.bi,j6,h.pay.pos,q4,ut,h.q.hL,h.q.hX,y0,bzero,q2]
        ·linarith only[ez,h.q.hi,h.so,j0,h.q.hc,h.b0,j3,h.pay.floor,h.q.he.2,q4,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[j9,ez,h.so,j0,h.q.hc,h.b0,j3,h.q.he.2,q4,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
        ·linarith only[ez,h.q.hi,h.so,j0,h.q.hc,h.b0,j3,h.pay.floor,h.q.he.2,q4,ut,h.q.hL,h.q.hX,y0,bzero,tf]
        ·linarith only[h.q.hi,q3,h.so,j0,h.q.hc,h.b0,j9,j3,q4,ut,h.q.hL,h.q.hX,y0,h.q.he.2,bzero,tf]
        ·linarith only[h.q.he.2,ez,h.so,j0,h.q.hc,h.b0,j9,j3,q4,ut,h.q.hL,h.q.hX,y0,h.q.hi,bzero,tf]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[q0,q3,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,ez,h.q.hL,h.q.hX,y0,q4,bzero,tf]
      ·rcases h.vCases with q3|⟨q3,j2,f3,f5,f4,f8⟩
       ·linarith only[q0,q1,h.q.hc,h.bi,h.q.hi,ut,h.pay.pos,q4,q3,h.q.hL,h.q.hX,y0,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
        linarith only[ut,q3,h.q.hi,h.q.hc,h.bi,kz,q7,h.pay.pos,q4,ez,h.q.hL,h.q.hX,y0,bzero,tf]
   ·rcases h.uCases with q1|⟨q1,q6,j5,q5,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith only[kwz,h.q.hv.1,q2,ez,tf]
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[q4,q1,q0]
      ·linarith only[q0,un,h.q.hK,q2,j1,h.q.hc,h.bi,kwz,h.q.hi,h.pay.pos,bone,h.q.hL,h.q.hX,y0,h.q.he.2]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q4,q2]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·linarith only[kwz,h.q.hv.1,ez,q0,tf]
      ·linarith only[h.q.he.2,q8,q0,h.q.hi,h.q.hc,h.bi,f1,bone,av,j1,h.q.hL,h.q.hX,y0,um,bzero,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f2,f0⟩|⟨f2,f0⟩
  ·rcases hf with q4|q4
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.so,q4,h.q.hi,av,h.q.hc,h.b0,h.q.he.2,h.q.hv.2,h.pay.pos,un,bone,h.q.hL,h.q.hX,f0,bzero,hg]
    ·linarith only[h.so,q1,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,f2,h.pay.pos,uv,bone,h.q.hL,h.q.hX,f0,bzero,hg]
   ·rcases more (by omega) with q1|q1
    ·linarith only[q1,h.q.he.2,h.so,h.q.hv.1,av,h.q.hc,h.b0,h.q.hi,f2,h.pay.pos,bone,un,h.q.hL,h.q.hX,f0,bzero,hg]
    ·linarith only[h.so,q1,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,f2,h.pay.pos,uv,bone,h.q.hL,h.q.hX,f0,bzero,hg]
  ·linarith only[h.so,f2,h.q.hv.2,h.q.hi,her,gr,h.bi,h.q.he.2,h.pay.pos,uv,bone,h.q.hL,h.q.hX,f0,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q4|q4
    ·linarith only[hk,o3,t2,y9,q4,o1,h.b0,y8,av,y5,bone,un,wax0,hX,wax1,lmu,bzero,hg]
    ·linarith only[t2,hk,o0,o3,q4,o1,o9,y8,y5,uv,bone,wax0,hX,wax1,lmu,bzero,hg]
   ·rcases nu with q4|q4
    ·linarith only[hk,o3,t2,y9,q4,o1,h.b0,y8,av,y5,bone,un,hg,wax0,wax3,xmu,bzero,wax1]
    ·linarith only[t2,hk,o0,o3,q4,o1,o9,y8,y5,uv,bone,hg,wax0,wax3,xmu,bzero,wax1]
   ·rcases nu with q4|q4
    ·linarith only[hk,o3,t2,y9,wax0,o1,h.b0,y8,av,y5,bone,un,hg,q4,xmu,lmu,bzero,wax3]
    ·linarith only[t2,hk,o0,o3,wax0,o1,o9,y8,y5,uv,bone,hg,q4,xmu,lmu,bzero,wax3]
   ·rcases nu with q4|q4
    ·linarith only[hk,o3,t2,rv,q4,o1,h.b0,y8,av,y5,bone,un,re,cm,xmu,lmu,bzero,wax2]
    ·rcases h.vCases with q1|⟨q1,q6,j5,q5,f1,f9⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,q8⟩
      ·linarith only[t2,hk,o3,q1,q4,g0x0,o9,y8,y5,bone,wax1,cm,wax0,q2,um,bzero,wax2]
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·rcases h.uCases with q3|⟨q3,j2,f3,f5,f4⟩
        ·rcases step53 k (0) with q9|q9
         ·linarith only[hk,re,q1,q9,h.b0,g0x0,h.q.hs,t2,q3,y5,q0,wax1,cm,wax0,bzero,wax2]
         ·linarith only[hk,q3,q1,ue,g0x0,o9,o3,y5,y8,q0,wax1,cm,wax0,q9,bzero,wax2]
        ·rcases h.fix with q9|⟨q9,j0,j3⟩
         ·linarith only[j2,q9]
         ·rcases h.cash67 with j4|⟨j4,f6⟩
          ·linarith only[j2,j4]
          ·linarith only[j2,y8,f4,j3,g0x0,o9,uv,f6,ur,hk,wax1,cm,wax0,f3,q0,bzero,wax2]
       ·linarith only[re,o3,q1,hk,g0x0,o9,t2,y8,y5,bone,un,wax1,cm,wax0,q0,wax2]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q2|⟨q2,q8⟩
      ·linarith only[t2,hk,o0,q4,g0x0,o9,o3,y8,y5,uv,f1,wax1,cm,wax0,q2,bzero,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·linarith only[vr,y8,q0]
       ·linarith only[q0,ie,o3,y8,g0x0,o9,t2,y5,uv,f1,wax1,cm,wax0,hk,bzero,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q4|q4
   ·linarith only[hk,o3,t2,y9,q4,av,h.b0,y8,cm,y5,bone,un,y,xmu,re,lmu,bzero,g0x0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[t2,hk,o0,o3,q4,y8,o9,cm,y5,uv,bone,y,q1,xmu,lmu,bzero,g0x0]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q2,g0x0]
     ·linarith only[hk,q1,o3,rv,ue,o9,t2,y8,y5,bone,q6,q8,xmu,y,uv,bzero,g0x0]
     ·rcases h.vCases with q0|⟨q0,q7,g4,g5,g0,g6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·rcases h.uCases with q9|⟨q9,j0,j3,j9,g1⟩
        ·rcases step53 k (0) with j4|j4
         ·linarith only[hk,q1,re,q0,j4,h.b0,xmu,h.q.hs,t2,q9,y5,q3,q6,q8,y,bzero,q2]
         ·linarith only[hk,q1,q9,q0,ue,xmu,o9,o3,y5,y8,q3,q6,j4,q8,y,bzero,q2]
        ·rcases h.fix with j4|⟨j4,f6,g2⟩
         ·linarith only[j0,j4]
         ·rcases h.cash67 with j6|⟨j6,g3⟩
          ·linarith only[j0,j6]
          ·linarith only[j0,q1,y8,g1,g2,xmu,o9,uv,g3,ur,hk,q6,j3,q8,y,q3,bzero,q2]
       ·linarith only[q1,re,o3,q0,hk,xmu,o9,t2,y8,y5,bone,un,q6,q3,q8,y,q2]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·linarith only[vr,y8,q3]
       ·linarith only[q1,q3,ie,o3,y8,xmu,o9,t2,y5,uv,g0,q6,hk,q8,y,bzero,q2]
     ·linarith only[hk,q1,o3,rv,q8,ue,o9,t2,y8,y5,bone,q6,xmu,y,uv,bzero,cm]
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
   ·linarith only[hw,h.q.hv.1,bone,av,la,h.q.he.2,h.q.hc,h.b0,h.so,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·linarith only[h.q.he.2,high.eq,h.so,la,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,bone,h.q.hv.1,h.q.hL,h.q.hX,wax1,bzero,wax0]
   ·linarith only[h.b0,high.eq,h.so,la,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,bone,h.q.hv.1,wax1,wax2,wax3,bzero,wax0]
   ·rcases h.uCases with q4|⟨q4,j1,j8,j7,f7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (44) with q2|q2
      ·linarith only[la,h.q.hv.1,h.q.he.2,h.q.hv.2,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q2,av,q1,h.q.hL,wax1,wax2,bzero,wax0]
      ·linarith only[hg,high.eq,q2,h.q.he.2,av,la,h.q.hc,h.q.hi,h.b0,h.pay.pos,q1,q4,h.q.hL,wax1,wax2,bzero,wax0]
     ·linarith only[h.q.hv.1,h.q.hi,bone,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q1,un,h.q.he.2,h.q.hL,wax1,wax2,av,wax0]
    ·linarith only[uv,h.so,h.pay.pos,h.q.hi,j8,high.eq,h.q.hc,hg,h.q.he.2,bone,h.q.hv.1,h.q.hL,wax1,wax2,h.b0,bzero,wax0]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j8,j7⟩|⟨q4,j1,j8,j7⟩|⟨q4,j1,j8,j7,f7⟩|⟨q4,j1,j8,j7,f7⟩
    ·linarith only[j1,av,h.q.hv.2,high.w2,lm,g0x0,h.bi,h.q.he.2,cm,high.eq,bone,un,wax1,h.q.hX,wax2,q4,wax0]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[j7,j8,h.q.he.2,h.q.hv.1,high.eq,g0x0,h.bi,cm,ie,q4,ut,wax1,h.q.hX,wax2,q1,bzero,wax0]
     ·rcases h.vCases with q2|⟨q2,q8,g7,g8,g9,y1⟩
      ·rcases step53 k (106) with q0|q0
       ·linarith only[q0,lm,high.w2,h.q.hv.2,h.q.he.2,g0x0,h.bi,cm,q1,high.eq,av,q4,wax1,h.q.hX,wax2,bzero,wax0]
       ·linarith only[j7,q2,j8,q0,h.q.ha,high.eq,g0x0,h.bi,cm,h.q.he.2,q4,ut,wax1,h.q.hX,wax2,bzero,wax0]
      ·linarith only[j7,q2,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.bi,h.q.he.2,uv,q4,wax1,h.q.hX,wax2,q8,bzero,wax0]
    ·rcases h.vCases with q1|⟨q1,q6,j5,q5,f1,f9⟩
     ·linarith only[j7,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,j1,q1,q4,ut,wax1,h.q.hX,wax2,high.eq,bzero,wax0]
     ·linarith only[h.q.hi,j8,high.w2,h.q.he.2,q1,q6]
    ·linarith only[j7,h.q.hv.1,cm,high.eq,lm,j1,g0x0,h.bi,h.q.he.2,q4,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
    ·linarith only[j7,h.q.he.2,h.q.hv.1,j1,high.eq,g0x0,h.bi,cm,lm,q4,ut,wax1,h.q.hX,wax2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hv.1,lm,h.q.he.2,high.eq,g0x0,h.bi,av,cm,high.w2,bone,h.q.hv.2,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,h.q.he.2,lm,h.q.hv.1,bone,g0x0,h.bi,av,cm,high.w2,high.eq,h.q.hv.2,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,g0x1,high.w2,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,la,high.w2,lm,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.q.hL,h.q.hX,y,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.q.hL,h.q.hX,y,bzero,g0x0]

