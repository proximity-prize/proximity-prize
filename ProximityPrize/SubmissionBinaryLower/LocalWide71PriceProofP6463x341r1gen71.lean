import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost702x89q3:Rules53 .p 64 ⟨637784122,333557248,-567979107,87059059,365540575,-125641365,-92254858,0,22370262,5000,13664386,19355254,-179480427,72252109,13049757,0,21214566⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j4,j9⟩|⟨q2,q1,j4,j9,f9⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kz,hz.hw,q1,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,kz,hz.hw,q1,j9,f9]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,az,q2,q1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,q2,q1,q0,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j8,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,hz.hw,q2,q1,q0,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ez,ezr,erz,hz.hw,q2,q1,q0,j8,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,hz.hw,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,q2,q1,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q1,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2]
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.vCases with q5|⟨q5,f0,g8,y1,y2,y3⟩
       ·rcases h.zero67 with q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q7]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g1⟩|j3|j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j2,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g1⟩|j3|j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q2,q1,q0,j2,q5,g0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,g1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q2,q1,q0,q5,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q7]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g1⟩|j3|j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,hz.hw,q2,q1,q0,j2,q5,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,g1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q2,q1,q0,q5,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g1⟩|j3|j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q2,q1,q0,q5,g1]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,q2,q1,q0,j2,q5,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q2,q1,q0,q5,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,q2,q1,q0,q5,j3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q1,j2,q3,q5,f0,y3,ve,vr]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j2,j7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,hz.hw,q2,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q5]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·rcases splitGap53 h.modT (by decide) (34) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,az,hz.hw,q2,q1,q8,j1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,az,hz.hw,q2,q1,q6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,rb,ezr,az,hz.hw,q2,q1,j4]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,q2,q1,q0,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q2,q1,q0,q4,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,q2,q1,q0,q4,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,q2,q1,q0,q4,j2]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,az,hz.hw,q2,q1,q8,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q1,j4]
  ·rcases h.vCases with q0|⟨q0,q8,j0,j5,f4,g6⟩
   ·rcases h.fix with q4|⟨q4,j1,f3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,kwz,q1,q0,q4,q6]
    ·rcases h.cash67 with q6|⟨q6,q9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q6]
     ·rcases h.uCases with q3|⟨q3,j7,f6,f8,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,kwz,q1,q0,q4,q3,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,kwz,q2,q1,q0,q9,q3,f6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q4|⟨q4,j1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q1,q0,j5,g6,ve,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q1,q0,g6,ve,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,q1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q1,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,q1,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,q2,q1,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q8,j0,j5,f4,g6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ur,hs,g0x0,wax0,wax2,q0]
    ·have vr:=hv q0
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,q0,g6,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hs,hL,lmu,g0x0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hk,rv,lmu,g0x0,y,q0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,q8,j0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,ut,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
      ·rcases splitGap53 h.q.hp (by decide) (20) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q6]
       ·rcases h.vCases with q3|⟨q3,j7,f6,f8,g7,y0⟩
        ·rcases h.uCases with q5|⟨q5,f0,g8,y1,y2⟩
         ·rcases splitGap53 h.modT (by decide) (55) with q7|q7
          ·rcases step53 w (85) with j3|j3
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,j1,q3,q5,q7,j3]
           ·rcases step53 b (0) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,j1,q3,q5,j3,f2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,j1,q6,q3,q5,q7,f2]
          ·rcases step53 a (0) with j3|j3
           ·rcases step53 r (42) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,hg,ie,lm,q6,f2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,j1,q3,q5,q7,j3,f2]
           ·rcases splitGap53 h.modT (by decide) (56) with f2|f2
            ·rcases step53 b (0) with f1|f1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,j1,q3,q5,q7,j3,f1]
             ·rcases step53 p (155) with f5|f5
              ·rcases step53 a (1) with d10x0|d10x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,un,ie,high.eq,g0x0,wax0,j1,q6,f2,f1,f5,d10x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d10x0,d11x0]
                ·rcases step53 k (68) with d12x0|d12x0
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.bi,h.cz,ie,high.eq,g0x0,wax1,eq7,j1,q3,q5,f2,f1,f5,d12x0]
              ·rcases step53 k (68) with d10x0|d10x0
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,j1,q3,q5,j3,f2,f1,d10x0]
            ·rcases step53 k (68) with f1|f1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,f1]
             ·rcases step53 b (0) with f5|f5
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax1,eq7,q3,q5,j3,f2,f1,f5]
              ·rcases step53 T (231) with d10x0|d10x0
               ·rcases splitGap53 h.modT (by decide) (57) with d11x0|d11x0
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,j1,q3,q5,j3,f1,f5,d11x0]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,d10x0,d11x0]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,ie,g0x0,wax1,eq7,q6,q3,q5,j3,f1,f5,d10x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,g8,q7]
          ·rcases splitGap53 h.modT (by decide) (53) with j3|j3
           ·rcases step53 p (177) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,j1,q3,j3,f2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,wax0,wax1,j1,q3,g8,f2]
           ·rcases step53 a (3) with f2|f2
            ·rcases step53 k (69) with f1|f1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,q7,f2,f1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,j1,q3,g8,q7,f1]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,f2,f1]
             ·rcases step53 r (44) with f5|f5
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,lm,q7,f2,f5]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,j1,q3,f5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,g7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q4]
      ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q8,j5,q4,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,j5,q6,q9,g5]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,q0,q8,j5,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j0,q4,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,q0,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,q0,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q8,j0,j5,f4,g6⟩
   ·rcases hb2 g0x0 with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q4,j1]
    ·rcases h.mains60 high with ⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2,g3⟩|⟨q6,q9,j8,j2,g3⟩
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0,q4,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q0,q4,q6,q9,j8,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,g0x1,y,q0,q4,q6,q9,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q4,q6,q9,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q4,q6,q9,j2]
   ·rcases hb2 g0x0 with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q8,g6,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q8,g6,q4,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,q0,q8,g6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q8,j0⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,q0,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PX78plainx0q0 {P:ℤ} (hp0:128≤P) (levP:Levels53 P):Rules53 .p P ⟨65139364,63775727,-61212909,15688285,34327715,-19177704,-13280218,0,3337262,5000,909591,1353256,-16309962,3767266,624665,1253624,1676072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j4,j9⟩|⟨q2,q1,j4,j9,f9⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·linarith only[hmin,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,q2,q1,j4,j9]
  ·linarith only[hmin,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q2,q1,j4,j9,f9]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩
    ·linarith only[hmin,q0,q4]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,un,uv,rb,ez,ezr,q2,q1,q0,j1]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,q2,q1,q0,j6]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
     ·linarith only[hmin,q0,q6]
     ·linarith only[hmin,j1,q6]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q2,q1,q0,q6]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q1,q9]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q1,j6,q6]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q1,q6]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,q2,q1,q6]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ezr,erz,az,hz.hw,q2,q1,q0,f3,j6]
    ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[hmin,q0,q3]
      ·linarith only[hmin,j1,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q2,q1,q0,q6,j7]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ue,hz.hw,q2,q1,q0,j6,q6,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,hz.hw,q2,q1,q0,q6,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,hz.hw,q2,q1,q0,q6,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q1,j6,q6,q9,g5,ve,vr,vw]
    ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[hmin,q0,q3]
      ·linarith only[hmin,j1,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,q2,q1,q0,q6,j7]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,re,ut,hz.hw,q2,q1,q0,j6,q6,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,hz.hw,q2,q1,q0,q6,q3]
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,hz.hw,q2,q1,q0,q6,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q1,j6,q6,q9,g5,ve,vr,vw]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith only[hmin,q0,q4]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,av,ur,erz,q2,q1,j1]
  ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.bi,h.pay.floor,un,rb,ezr,erz,hz.hw,q2,q1,j4]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[hmin,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith only[hmin,q0,q4]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,av,ur,erz,hz.hw,q2,q1,j1]
   ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,av,ezr,erz,q2,q1,q0]
  ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q1,j4]
  ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q1,j4]
  ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,q1,q0]
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q1,q0]
  ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,q1,j4]
  ·rcases hf with q0|q0
   ·linarith only[hmin,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q2,q1,j4,q0]
   ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
    ·linarith only[hmin,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ef,her,q2,q1,j4,q0,q4]
    ·linarith only[hmin,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hg,q2,q1,j4,q0,q4,j1,f7]
  ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w4:=h.q.hi;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hmin,w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[hmin,w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[hmin,w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[hmin,w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[hmin,w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[hmin,w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[hmin,w1,w4,m2,m3,m0,t6,t3,ut,ur,ue,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hmin,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,cm,hs,hL,hX,xmu,g0x0,y,q0]
   ·linarith only[hmin,t8,w4,m2,m3,m0,t6,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[hmin,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[hmin,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[hmin,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·rcases step53 r (102) with q4|q4
     ·linarith only[hmin,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q4]
     ·rcases (show H=128 ∨ 256≤H from by unfold Levels53 at levP;unfold Level53 at lev;split at lev<;>omega) with hh|hh
      ·linarith only[hh,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q4]
      linarith only[hh,hmin,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q4,h.q.hi,av,h.so,h.q.hv.2,h.q.hX,h.bi,h.pay.floor,high.w2,hw,un,lm,lb]
    ·linarith only[hmin,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,q8,j0]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q8,j0]
   ·linarith only[hmin,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith only[hmin,q0,q4]
      ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
        ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,lm,high.w2,g0x0,wax0,wax1,j1,q3]
        ·rcases (show H=128 ∨ 256≤H from by unfold Levels53 at levP;unfold Level53 at lev;split at lev<;>omega) with hh|hh
         ·linarith only[hh,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,j1,q6,q3]
         linarith only[hh,hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,lm,high.w2,g0x0,wax0,wax1,j1,q3,h.q.he.1,h.q.hi,high.eq,q6,h.so,h.q.hv.2,h.pay.pos,h.pay.pole.1,hw,un,lb,hg,eq7]
       ·linarith only[hmin,q0,g3]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,j0,j5]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
      ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q0,j5,q4]
      ·linarith only[hmin,h.q.he.2,h.q.hi,high.w2,j0,q4,j1]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
     ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
    ·linarith only[hmin,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q8⟩|q0
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[hmin,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q8]
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q8,j0⟩|q0
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[hmin,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,q0,q8,j0]
   ·linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[hmin,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem pay71PX205fewx0q3:Rules53 .p 64 ⟨691912950,335061991,36850294,87458330,366304319,-453746648,-92595484,0,22473128,327886613,13685542,24639075,-179832063,419181,13051906,38833,21252323⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j4,j9⟩|⟨q2,q1,j4,j9,f9⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q2,q1,j4,j9]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,re,ue,ezr,erz,q2,q1,j4,j9,f9]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q2,q1,q0,q4]
    ·linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith only[q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q2,q1,q0,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q9,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,hz.hw,q2,q1,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q1,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q9,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,q2,q1,q0,j2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2]
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith only[q0,q7]
        ·linarith only[q9,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith only[q0,q7]
        ·linarith only[q9,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,f0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q7,g0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith only[q0,q7]
        ·linarith only[q9,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q7,g0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith only[q0,q7]
        ·linarith only[q9,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,g0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q7]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q3,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,ue,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,q2,q1,q0,q3,q5]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q9,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,erz,hz.hw,q2,q1,q0,j2,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,j7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q9,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q2,q1,q0,j2,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q2,q1,q0,q5]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith only[q0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q2,q1,j1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.pay.floor,rb,ezr,erz,q2,q1,j4]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q4]
    ·linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith only[q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,q2,q1,q0,q4,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q4,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q2,q1,q0,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q4,j2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q4,j2]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith only[q0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q2,q1,j1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,uk,ez,kwz,q2,q1,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,um,ut,uk,ez,kwz,q2,q1,j4]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
    ·linarith only[h.q.hv.1,ez,kwz,q2,q4]
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q6|q6
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,q1,q0,q6]
     ·rcases h.zeros60 with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩
      ·linarith only[q0,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 w (0) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,q1,q0,q4,q6,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,ay,ez,q2,q1,q0,q4,j7,q5,q7]
       ·rcases step53 w (0) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,q1,q0,q4,q6,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,q2,q1,q0,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.floor,ut,ez,q2,q1,q0,j7,f6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q2,q1,q0,j7,f6,f8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.floor,ut,ez,q2,q1,q0,j7,f6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q2,q1,q0,j7,f6,f8]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,q2,q1,q0,j7,f6,f8]
   ·rcases h.uCases with q4|⟨q4,j1,f3,j6,g2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
     ·linarith only[h.q.hv.1,ez,kwz,q2,q6]
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·linarith only[q0,q4,q3]
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,kwz,q1,q4,q3,q5]
       ·rcases step53 w (0) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,q1,q4,q6,q3,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,q2,q1,q4,q3,q7]
    ·rcases h.cash67 with q6|⟨q6,q9⟩
     ·linarith only[q0,q6]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,q2,q3]
      ·rcases step53 T (10) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,uk,ez,q2,q1,q4,f3,q9,q5]
       ·rcases splitGap53 h.modT (by decide) (2) with q7|q7
        ·linarith only[um,q5,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,uk,q2,q1,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,gr,her,q1,j4]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,cm,hg,ef,gr,her,q2,q1,j4]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,h.q.ha,m1,m3,m0,t6,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[w1,t8,t9,h.q.hv.2,m1,m3,m0,t6,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,h.q.ha,m1,m3,m0,t6,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w1,t8,t9,h.q.hv.2,m1,m3,m0,t6,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,h.q.ha,m1,m3,m0,t6,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w1,t8,t9,h.q.hv.2,m1,m3,m0,t6,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[w1,h.q.hi,t9,h.q.hr,h.q.hs,m1,m0,t6,h.pay.pole.1,re,ur,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t8,t9,h.q.ha,m1,m3,m0,t6,ut,av,cm,hk,hs,hL,hX,lmu,g0x0,y,q0]
   ·linarith only[h.q.hi,t9,m1,m3,m0,t6,re,ut,uk,ur,cm,hk,lmu,xmu,g0x0,y,q0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q8,j0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith only[q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,j1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q8,j5,q4]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,q0,q8,j5,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j0,q4,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,ge8,q0,q8,j0,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,q0,q8,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q8⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q8]
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6,g2⟩|⟨q4,j1,f3,j6,g2⟩
    ·rcases h.cash67 with q6|⟨q6,q9⟩
     ·linarith only[q4,q6]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0,q9]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,q0,q4,j1,f3,j6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,g0x1,y,q0,q4,j1,j6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q4,j1,j6]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q4,j1,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q8,j0⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,g0x0,g0x1,y,q0,q8,j0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,la,high.eq,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost702x95q5:Rules53 .p 64 ⟨851484255,423538807,-73340623,143868408,402054236,-545906645,-133956028,0,34835557,382083002,13405010,24134119,-191439248,50160562,9367859,6821578,22251513⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j4,j9⟩|⟨q2,q1,j4,j9,f9⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q1,j4,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q1,j4,j9,f9]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,az,hz.hw,q2,q1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q4,q9]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,hz.hw,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j8,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j8,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,hz.hw,q2,q1,q0,j2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q2,q1,q0,j8,j2]
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,f0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j2,q5]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q2,q1,q0,j2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,g0⟩|q7|q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q2,q1,q0,j2,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,g0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q7]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q2,q1,q3,q5]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j2,j7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,q2,q1,j2,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,hz.hw,q2,q1,q0,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,q2,q1,q0,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,q2,q1,q0,q5]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q2,q1,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,rb,ez,ezr,az,hz.hw,q2,q1,j4]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·rcases h.zeros60 with ⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,q2,q1,q0,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q2,q1,q0,q4,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q2,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q2,q1,q0,j8,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ue,ez,ezr,q2,q1,q0,q4,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,ezr,erz,q2,q1,j2]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q2,q1,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kwz,q2,q1,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,ez,kwz,q2,q1,j4]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q2,q0]
   ·rcases h.uCases with q4|⟨q4,j1,f3,j6,g2⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ez,kwz,q1,q4,q6]
     ·rcases h.zeros60 with ⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩|⟨q3,j7,f6,f8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q3,q5]
       ·rcases step53 w (0) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ez,q1,q0,q4,q6,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,q2,q1,q4,q5,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 w (0) with q7|q7
        ·rcases h.vCases with j3|⟨j3,g1,y5,y6,y8,y9⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,q1,q0,q4,q6,q7,j3]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q1,q0,q4,j3,ve]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,q1,q0,q4,j7,q5,q7]
       ·rcases step53 w (0) with q7|q7
        ·rcases h.vCases with j3|⟨j3,g1,y5,y6,y8,y9⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,q1,q0,q4,q6,q7,j3]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,q5,g1]
        ·rcases step53 k (0) with j3|j3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q1,q4,q7,j3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q1,q4,q7,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q1,q4,j7,f6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ez,q2,q1,q4,j7,f6,f8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,q2,q1,q4,j7,f6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ez,q2,q1,q4,j7,f6,f8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ez,q2,q1,q4,j7,f6,f8]
    ·rcases h.fix with q6|⟨q6,q9,j8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j1,q6]
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j1,q3]
      ·rcases step53 T (10) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,q2,q1,q4,f3,q9,j7,q5]
       ·rcases splitGap53 h.modT (by decide) (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,q5,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,q2,q1,q0,q4,q9,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,ie,q1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q1,j4,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,j4,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,q2,q1,j4,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,her,q2,q1,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ur,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,lmu,xmu,g0x0,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.cz,h.pay.pos,re,ut,uk,ur,ue,cm,hk,hs,lmu,xmu,g0x0,y,q0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q8,j0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,j1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,q0,q8,j0,j5,q4]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,q0,q8,j5,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j0,q4,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax1,ge8,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,ge8,q0,q8,j0,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,q0,q8,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q0,q8,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,lm,high.eq,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q8,j0⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.uCases with q4|⟨q4,j1,f3,j6,g2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.bi,h.cz,h.pay.pos,h.pay.pole.1,lm,la,high.eq,g0x0,g0x1,y,q0,q8,j0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,q0,q8,j0,j1,f3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,la,high.eq,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wide71PriceProofP6463x341r1gen71 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j4,j9⟩|⟨q2,q1,j4,j9,f9⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,av,ay,ezr,q2,q1,j4,j9,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,un,yn,ezr,q2,q1,j4,j9,q4,q6]
     ·rcases h.vCases with q3|⟨q3,j7,f6,f8,g7,y0⟩
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,un,yn,ez,ezr,erz,q2,q1,j4,j9,q4,q6,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[q0,g7]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,yn,ez,q2,q1,j4,j9,q0,q4]
    ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
     ·rcases step53 e (0) with q3|q3
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,ut,yn,q2,q1,j4,j9,q0,q4,q6,q3]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,re,ut,yn,ez,erz,q2,q1,j4,j9,q0,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,j9,q8,q6,q9,g5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,q2,q1,j4,j9,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,erz,q2,q1,j4,j9,q0,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,q2,q1,j4,j9,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,erz,q2,q1,j4,j9,q0,q8,j0,j5]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,ezr,q2,q1,j4,j9,q0,q8,j0,j5]
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,hmin,ezr,q2,q1,j4,j9,f9,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,hmin,ezr,q2,q1,j4,j9,f9,q4,q6]
     ·rcases h.vCases with q3|⟨q3,j7,f6,f8,g7,y0⟩
      ·linarith only[h.q.hc,h.bi,h.pay.pos,un,yn,hmin,ez,ezr,erz,q2,q1,j4,j9,f9,q4,q6,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[q0,g7]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,ut,yn,hmin,ez,q2,q1,j4,j9,f9,q0,q4]
    ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
     ·rcases step53 e (0) with q3|q3
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.pay.pos,ut,yn,hmin,q2,q1,j4,j9,f9,q0,q4,q6,q3]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,re,ut,yn,hmin,ez,erz,q2,q1,j4,j9,f9,q0,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,q2,q1,j4,j9,f9,q8,q6,q9,g5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ez,ezr,q2,q1,j4,j9,f9,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,av,yn,hmin,erz,q2,q1,j4,j9,f9,q0,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ez,ezr,q2,q1,j4,j9,f9,q8,j0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,yn,hmin,ez,erz,q2,q1,j4,j9,f9,q0,q8,j0,j5]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,yn,hmin,ez,ezr,q2,q1,j4,j9,f9,q0,q8,j0,j5]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q4|⟨q4,j1⟩
    ·linarith only[q0,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,yn,hmin,ezr,erz,az,hz.hw,q2,q1,q0,j1]
   ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩|⟨q4,j1,f3,j6⟩
    ·rcases h.cash67 with q6|⟨q6,q9⟩
     ·linarith only[q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,yn,hmin,ezr,erz,az,hz.hw,q2,q1,q4,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ay,hmin,ez,ezr,q2,q1,q0,j1]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
     ·linarith only[q4,q6]
     ·linarith only[j1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ezr,erz,hz.hw,q2,q1,j6,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,q2,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,hmin,erz,q2,q1,q4,f3,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ay,hmin,ezr,erz,q2,q1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ay,hmin,erz,q2,q1,q4,q6]
    ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
     ·linarith only[q4,q6]
     ·linarith only[j1,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ezr,erz,hz.hw,q2,q1,j6,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,q2,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,q2,q1,j6,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,hmin,erz,q2,q1,q4,f3,j6]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
     ·linarith only[q4,q6]
     ·linarith only[j1,q6]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ez,ezr,erz,q2,q1,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ay,hmin,ezr,erz,hz.hw,q2,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ay,hmin,ez,ezr,erz,q2,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ez,ezr,erz,hz.hw,q2,q1,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,erz,q2,q1,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ay,hmin,ez,ezr,erz,q2,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q6]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,hz.hw,q2,q1,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ay,hmin,ezr,erz,hz.hw,q2,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q6]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,q9⟩|q6|q6|q6
     ·linarith only[q4,q6]
     ·linarith only[j1,q6]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,re,ut,yn,hmin,ez,ezr,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,hmin,ez,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,hz.hw,q2,q1,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q6]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·linarith only[q4,q3]
      ·linarith only[j1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,re,ut,yn,hmin,ezr,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,q2,q1,q4,j6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,q2,q1,q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,q2,q1,j6,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.floor,un,yn,rb,hmin,ezr,erz,az,hz.hw,q2,q1,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,yn,rb,hmin,ezr,erz,hz.hw,q2,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uk,yn,hmin,ez,kz,kwz,q2,q1,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uk,yn,hmin,ez,kz,kwz,q2,q1,j4]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,ay,hmin,kz,q2,q1,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j4⟩|⟨q2,q1,j4⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,yn,hmin,hg,q1,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,q1,j4,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,q1,j4,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,q2,q1,j4,q0]
   ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
    ·linarith only[h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,av,yn,cm,hmin,ef,gr,her,hw,q2,q1,j4,q0,q4]
    ·rcases step53 r (129) with q6|q6
     ·linarith only[hmin,hg,q2,q0,j1,j6,q6]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q4,f7,q6,q3,q5]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,q2,q1,j4,q0,q4,j1,f7,q5,f0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,q2,q1,j4,q0,q4,j1,f7,q5,f0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,q2,q1,j4,q0,q4,j1,f7,q5,f0]
      ·rcases step53 r (145) with q5|q5
       ·linarith only[hg,q2,q0,j1,j6,q3,q5]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
        ·rcases h.bucket hg with j3|⟨j3,g1⟩|⟨j3,g1⟩|⟨j3,g1⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q4,f7,q5,q7,j3]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q3,j3,g1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q3,j3,g1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q3,j3,g1]
        ·rcases step53 r (161) with j3|j3
         ·linarith only[hg,q2,q0,j1,j6,q7,j3]
         ·rcases splitMultiple53 h.hd (by decide) (10) with f2|f2
          ·rcases h.bucket hg with f1|⟨f1,g9⟩|⟨f1,g9⟩|⟨f1,g9⟩
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q4,f7,j3,f2,f1]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q7,f1,g9]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q7,f1,g9]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,q2,q1,j4,q0,q4,j1,f7,q7,f1,g9]
          ·rcases step53 r (177) with f1|f1
           ·linarith only[hg,q2,q0,j1,j6,f2,f1]
           ·rcases splitMultiple53 h.hd (by decide) (11) with f5|f5
            ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,f1,f5]
            ·rcases step53 r (193) with d10x0|d10x0
             ·linarith only[hg,q2,q0,j1,j6,f5,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,d10x0,d11x0]
              ·rcases step53 r (209) with d12x0|d12x0
               ·linarith only[hg,q2,q0,j1,j6,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,d12x0,d13x0]
                ·rcases step53 r (225) with d14x0|d14x0
                 ·linarith only[hg,q2,q0,j1,j6,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,d14x0,d15x0]
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·linarith only[hg,q2,q0,j1,j6,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,d16x0,d17x0]
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·linarith only[hg,q2,q0,j1,j6,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q2,q1,j4,q0,q4,j1,f7,d18x0,d19x0]
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,q2,q1,j4,q0,q4,j1,f7,d19x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,hmin,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hmin,hg,hk,hX,lmu,wax0,wax1,q0]
    ·linarith only[w1,t8,t9,w0,m1,m3,m0,t6,um,ut,av,ay,hmin,hg,hk,hL,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hmin,hg,hk,xmu,wax0,wax1,wax3,q0]
    ·linarith only[w1,t8,t9,w0,m1,m3,m0,t6,um,ut,av,ay,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hmin,hg,hk,lmu,wax0,wax2,wax3,q0]
    ·linarith only[w1,t8,t9,w0,m1,m3,m0,t6,um,ut,av,ay,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q8,j0,j5,f4,g6⟩
    ·rcases h.uCases with q4|⟨q4,j1,f3,j6,g2⟩
     ·rcases step53 w (1) with q6|q6
      ·rcases step53 e (0) with q3|q3
       ·linarith only[w1,h.q.hr,m1,m0,t6,t3,un,uk,yn,hmin,ie,hs,g0x0,wax0,wax1,wax2,q0,q3]
       ·linarith only[w1,m1,m3,m0,t6,t3,re,yn,hmin,hk,g0x0,wax0,wax1,wax2,q0,q4,q6,q3]
      ·linarith only[w1,t8,t9,w0,m1,m3,m0,t6,t3,yn,hmin,hk,g0x0,wax0,wax1,wax2,q4,q6]
     ·rcases h.cash67 with q6|⟨q6,q9⟩
      ·linarith only[j1,q6]
      ·linarith only[w1,t8,w0,m1,m0,uk,ue,ay,hmin,hk,g0x0,wax0,wax1,wax2,q0,q4,j1,f3,q9]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
     ·linarith only[t8,vr,q4]
     ·linarith only[w1,w0,m1,m3,m0,t6,t3,yn,hmin,ie,hk,g0x0,wax0,wax1,wax2,q0,g6,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,cm,hmin,hk,hX,lmu,xmu,g0x0,y,q0]
   ·linarith only[t8,w0,m1,m3,m0,t6,re,ut,av,ue,ay,cm,hmin,hk,rv,lmu,xmu,g0x0,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·rcases step53 b (0) with q4|q4
     ·rcases h.vCases with q6|⟨q6,q9,j8,j2,g3,g5⟩
      ·rcases splitMultiple53 hgre (by decide) (-62) with q3|q3
       ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
        ·linarith only[h.q.hc,h.q.hX,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,la,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6,q3,q5]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,q0,q4,q6,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,high.eq,wax0,q3]
      ·linarith only[hg,hw,high.eq,wax0,q9,j2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,hg,ie,la,hw,high.eq,wax0,q4]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·rcases splitMultiple53 hgre (by decide) (-25) with q4|q4
     ·rcases splitMultiple53 hgap (by decide) (13) with q6|q6
      ·rcases h.vCases with q3|⟨q3,j7,f6,f8,g7,y0⟩
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hg,ie,high.eq,wax0,wax1,wax2,wax3,q0,q4,q6,q3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,hg,high.eq,wax0,wax1,wax2,wax3,q0,q3,j7]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
       ·linarith only[high.eq,g0x0,q4,q6,q3]
       ·rcases splitMultiple53 hgre (by decide) (-28) with q5|q5
        ·rcases splitMultiple53 hkpe (by decide) (22) with q7|q7
         ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0,q3,q5,q7]
         ·rcases splitMultiple53 h.hd (by decide) (9) with j3|j3
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,q7,j3]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0,j3]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q3,q5]
     ·rcases splitMultiple53 hrp (by decide) (-14) with q6|q6
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q4,q6]
      ·linarith only[hmin,hg,high.eq,q4,q6]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hmin,hg,high.eq,wax0,wax1,wax2,wax3,q8,j0]
   ·rcases h.uCases with q0|⟨q0,q8,j0,j5,f4⟩
    ·rcases splitMultiple53 hrp (by decide) (-20) with q4|q4
     ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,la,high.eq,g0x0,wax0,wax1,wax2,q0,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,yn,hmin,hg,high.eq,wax0,wax1,wax2,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hmin,hg,high.eq,wax0,wax1,wax2,q8,j0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5⟩|⟨q0,q8,j0,j5,f4⟩|⟨q0,q8,j0,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j1⟩
      ·linarith only[q0,q4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,ay,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,q0,j1]
     ·rcases step53 p (1013) with q4|q4
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,hmin,high.eq,g0x0,wax0,wax1,q0,q8,j0,j5,q4]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,y7,q0,j0,q4,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,q0,q8,j0,j5,q6]
     ·rcases h.vCases with q4|⟨q4,j1,f3,j6,g2,f7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,hmin,lm,high.eq,g0x0,wax0,wax1,q0,q8,j5,q4]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j0,q4,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j0,j5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,q0,q8,j0,j5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q8⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,la,high.eq,g0x0,g0x1,y,q0,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q8,j0⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,cm,hmin,la,high.eq,g0x0,y,q0]
   ·rcases h.uCases with q4|⟨q4,j1,f3,j6,g2⟩
    ·rcases h.mains60 high with ⟨q6,q9⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2⟩|⟨q6,q9,j8,j2,g3⟩|⟨q6,q9,j8,j2,g3⟩
     ·rcases splitMultiple53 hkpe (by decide) (64) with q3|q3
      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,hmin,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,q3]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
       ·rcases h.vCases with q7|⟨q7,g0,o0,o1,y4,o2⟩
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,q3,q5,q7]
        ·linarith only[q6,y4]
       ·rcases splitMultiple53 hkpe (by decide) (72) with q7|q7
        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,q5,q7]
        ·rcases splitMultiple53 h.hd (by decide) (9) with j3|j3
         ·rcases h.vCases with f2|⟨f2,o5,o6,o7,o3,o8⟩
          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,q7,j3,f2]
          ·linarith only[q6,o3]
         ·rcases splitMultiple53 hkpe (by decide) (80) with f2|f2
          ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,j3,f2]
          ·rcases splitMultiple53 h.hd (by decide) (10) with f1|f1
           ·rcases h.vCases with f5|⟨f5,o9,t0,t1,o4,t2⟩
            ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,f2,f1,f5]
            ·linarith only[q6,o4]
           ·rcases splitMultiple53 hkpe (by decide) (88) with f5|f5
            ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,f1,f5]
            ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
             ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
              ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,f5,d10x0,d11x0]
              ·linarith only[q6,d11x4]
             ·rcases splitMultiple53 hkpe (by decide) (96) with d11x0|d11x0
              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (12) with d12x0|d12x0
               ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
                ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d11x0,d12x0,d13x0]
                ·linarith only[q6,d13x4]
               ·rcases splitMultiple53 hkpe (by decide) (104) with d13x0|d13x0
                ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d12x0,d13x0]
                ·rcases splitMultiple53 h.hd (by decide) (13) with d14x0|d14x0
                 ·rcases h.vCases with d15x0|⟨d15x0,d15x1,d15x2,d15x3,d15x4,d15x5⟩
                  ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d13x0,d14x0,d15x0]
                  ·linarith only[q6,d15x4]
                 ·rcases splitMultiple53 hkpe (by decide) (112) with d15x0|d15x0
                  ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d14x0,d15x0]
                  ·rcases splitMultiple53 h.hd (by decide) (14) with d16x0|d16x0
                   ·rcases h.vCases with d17x0|⟨d17x0,d17x1,d17x2,d17x3,d17x4,d17x5⟩
                    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d15x0,d16x0,d17x0]
                    ·linarith only[q6,d17x4]
                   ·rcases splitMultiple53 hkpe (by decide) (120) with d17x0|d17x0
                    ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (15) with d18x0|d18x0
                     ·rcases h.vCases with d19x0|⟨d19x0,d19x1,d19x2,d19x3,d19x4,d19x5⟩
                      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d17x0,d18x0,d19x0]
                      ·linarith only[q6,d19x4]
                     ·rcases splitMultiple53 hkpe (by decide) (128) with d19x0|d19x0
                      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (16) with d20x0|d20x0
                       ·rcases h.vCases with d21x0|⟨d21x0,d21x1,d21x2,d21x3,d21x4,d21x5⟩
                        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d19x0,d20x0,d21x0]
                        ·linarith only[q6,d21x4]
                       ·rcases splitMultiple53 hkpe (by decide) (136) with d21x0|d21x0
                        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (17) with d22x0|d22x0
                         ·rcases h.vCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4,d23x5⟩
                          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d21x0,d22x0,d23x0]
                          ·linarith only[q6,d23x4]
                         ·rcases splitMultiple53 hkpe (by decide) (144) with d23x0|d23x0
                          ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (18) with d24x0|d24x0
                           ·rcases h.vCases with d25x0|⟨d25x0,d25x1,d25x2,d25x3,d25x4,d25x5⟩
                            ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,q0,q8,j0,q4,q6,d23x0,d24x0,d25x0]
                            ·linarith only[q6,d25x4]
                           ·rcases splitMultiple53 hkpe (by decide) (152) with d25x0|d25x0
                            ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (19) with d26x0|d26x0
                             ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,q0,q8,j0,q4,q9,d25x0,d26x0]
                             ·rcases splitMultiple53 hkpe (by decide) (160) with d27x0|d27x0
                              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d26x0,d27x0]
                              ·rcases splitMultiple53 h.hd (by decide) (20) with d28x0|d28x0
                               ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,q0,q8,j0,q4,q9,d27x0,d28x0]
                               ·rcases splitMultiple53 hkpe (by decide) (168) with d29x0|d29x0
                                ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (21) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,q0,q8,j0,q4,q9,d29x0,d30x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (176) with d31x0|d31x0
                                  ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d30x0,d31x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (22) with d32x0|d32x0
                                   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,q0,q8,j0,q4,q9,d31x0,d32x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (184) with d33x0|d33x0
                                    ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d32x0,d33x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (23) with d34x0|d34x0
                                     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,q0,q8,j0,q4,q9,d33x0,d34x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (192) with d35x0|d35x0
                                      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,q8,j0,q4,q6,d34x0,d35x0]
                                      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,la,high.eq,g0x0,y,q0,q8,j0,q4,q6,d35x0]
     ·rcases splitMultiple53 hgap (by decide) (64) with q3|q3
      ·rcases h.vCases with q5|⟨q5,f0,g8,y1,y2,y3⟩
       ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,hmin,high.eq,g0x0,y,q0,q8,j0,q4,q9,q3,q5]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,g0x0,y,q0,q8,j0,q4,q5,f0]
      ·rcases splitMultiple53 htri (by decide) (-1) with q5|q5
       ·rcases splitMultiple53 h.hd (by decide) (8) with q7|q7
        ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,q9,q3,q7]
        ·rcases step53 b (0) with j3|j3
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,g0x0,y,q0,q8,j0,q4,q5,q7,j3]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,la,high.eq,g0x0,q0,q5,j3]
       ·rcases h.vCases with q7|⟨q7,g0,o0,o1,y4,o2⟩
        ·rcases splitMultiple53 h.hd (by decide) (8) with j3|j3
         ·linarith only[h.q.he.2,high.eq,g0x0,q3,q5,j3]
         ·rcases splitMultiple53 hgap (by decide) (72) with f2|f2
          ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,j3,f2]
          ·rcases splitMultiple53 h.hd (by decide) (9) with f1|f1
           ·linarith only[h.q.he.2,high.eq,g0x0,q5,f2,f1]
           ·rcases splitMultiple53 hgap (by decide) (80) with f5|f5
            ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,f1,f5]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d10x0|d10x0
             ·linarith only[h.q.he.2,high.eq,g0x0,q5,f5,d10x0]
             ·rcases splitMultiple53 hgap (by decide) (88) with d11x0|d11x0
              ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (11) with d12x0|d12x0
               ·linarith only[h.q.he.2,high.eq,g0x0,q5,d11x0,d12x0]
               ·rcases splitMultiple53 hgap (by decide) (96) with d13x0|d13x0
                ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d12x0,d13x0]
                ·rcases splitMultiple53 h.hd (by decide) (12) with d14x0|d14x0
                 ·linarith only[h.q.he.2,high.eq,g0x0,q5,d13x0,d14x0]
                 ·rcases splitMultiple53 hgap (by decide) (104) with d15x0|d15x0
                  ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d14x0,d15x0]
                  ·rcases splitMultiple53 h.hd (by decide) (13) with d16x0|d16x0
                   ·linarith only[h.q.he.2,high.eq,g0x0,q5,d15x0,d16x0]
                   ·rcases splitMultiple53 hgap (by decide) (112) with d17x0|d17x0
                    ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (14) with d18x0|d18x0
                     ·linarith only[h.q.he.2,high.eq,g0x0,q5,d17x0,d18x0]
                     ·rcases splitMultiple53 hgap (by decide) (120) with d19x0|d19x0
                      ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (15) with d20x0|d20x0
                       ·linarith only[h.q.he.2,high.eq,g0x0,q5,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (128) with d21x0|d21x0
                        ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (16) with d22x0|d22x0
                         ·linarith only[h.q.he.2,high.eq,g0x0,q5,d21x0,d22x0]
                         ·rcases splitMultiple53 hrp (by decide) (-137) with d23x0|d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (17) with d24x0|d24x0
                           ·linarith only[h.q.he.2,g0x0,q5,d23x0,d24x0]
                           ·linarith only[h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,j8,q5,q7,d24x0]
                          ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,q0,q8,j0,q4,q9,q7,d22x0,d23x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,g0x0,y,q0,q8,j0,q4,q3,q7,g0]
     ·rcases h.vCases with q3|⟨q3,j7,f6,f8,g7,y0⟩
      ·rcases step53 b (0) with q5|q5
       ·linarith only[h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,hmin,lm,la,high.eq,g0x0,y,q0,q8,j0,q4,q9,q3,q5]
       ·linarith only[h.q.he.2,h.bi,q9,q3,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j8,q3,j7]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,ie,lm,high.eq,g0x0,y,q0,q8,j0,q4,q9]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,ie,lm,high.eq,g0x0,y,q0,q8,j0,q4,q9]
    ·rcases h.cash67 with q6|⟨q6,q9⟩
     ·linarith only[j1,q6]
     ·rcases splitMultiple53 htri (by decide) (1) with q3|q3
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,f3,q3]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,uv,ay,cm,hmin,high.eq,g0x0,y,q0,q8,j0,j1,q9,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,cm,hmin,lm,high.eq,high.w2,g0x0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
