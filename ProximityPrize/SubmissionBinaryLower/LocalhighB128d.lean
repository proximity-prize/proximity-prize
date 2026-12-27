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
private theorem geFarhighB128d {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem highB128d:JRulesB72 .d .psi 128 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j3,g0,g4,g8⟩|⟨j3,g0⟩|⟨j3,g0⟩|⟨j3,g0⟩|⟨j3,g0⟩
  ·rcases mix with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8,g2⟩|⟨j2,j8⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩
   ·rcases jetCost with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·linarith only[j3,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,q4,h.cz,g0,g4,f8,f7,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,h.cz,g0,g4,f8,f7,q4]
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,g0,g4,f8,f9,bzero,f7]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,g0,g4,g2,f7,bzero,f8]
    ·linarith only[j3,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,g0,g4,g2,f9,bzero,f8]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
   ·linarith only[j3,j2]
  ·rcases mix with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8,g2⟩|⟨j2,j8⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩
   ·linarith only[j2,j3]
   ·linarith only[j2,j3]
   ·rcases jetCost with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·rcases h.noGPay with q4|⟨q4,j7⟩|q4
     ·linarith only[hz.hw,h.q.he.1,az,q4,h.b0,h.q.hv.1,h.q.hv.2,h.so,j3]
     ·linarith only[j7,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,j8,q7,h.pay.floor,j3]
     ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩
      ·linarith only[j0,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,j8,ezr,q7,q4,j3]
      ·linarith only[q4,h.limit,ez,ezr,q1,h.q.hc,h.bi,j0,un,re,h.cz,h.q.hL,h.q.hX,j8,h.q.hi,q7,bzero,j3]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·linarith only[j6,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,j5,q1,un,h.cz,h.q.hL,h.q.hX,j8,q2,q7,bzero,j3]
       ·linarith only[q2,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.limit,q7,bzero,j3]
       ·linarith only[q2,un,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,q1,h.q.hr,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
       ·linarith only[q2,h.q.hv.2,h.q.hv.1,ezr,q1,h.q.hc,h.bi,erz,h.q.he.1,j5,ut,h.cz,h.q.hL,h.q.hX,j8,q7,bzero,j3]
       ·linarith only[q2,h.q.hr,q1,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.cz,h.q.hL,h.q.hX,j8,h.limit,q7,bzero,j3]
       ·linarith only[q2,q1,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.q.hL,h.q.hX,j8,ezr,q7,bzero,j3]
      ·rcases h.zero66 with q2|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[j0,q2]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·rcases h.zero67 with f1|f1|f1|⟨f1,f2⟩|f1|f1|f1
         ·linarith only[f1,q1]
         ·linarith only[f1,j0]
         ·linarith only[j6,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,f1,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
         ·linarith only[j6,f2,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
         ·linarith only[j6,f1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
         ·linarith only[f1,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
         ·linarith only[f1,h.q.hr,j6,h.q.he.1,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[q0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.limit,q7,bzero,j3]
        ·linarith only[h.limit,q6,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,j8,ez,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,j6,h.q.hc,h.bi,q1,h.q.hv.2,erz,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
       ·linarith only[j6,q2,ez,erz,h.q.hc,h.bi,h.q.hi,q1,un,re,h.cz,h.q.hL,h.q.hX,j8,ezr,q7,bzero,j3]
      ·linarith only[j6,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j5,ez,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q1,q0]
        ·linarith only[q0,j0]
        ·linarith only[j6,h.q.hr,q1,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,ut,erz,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[ezr,q6,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.limit,erz,q1,h.q.he.1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,ez,h.q.he.1,re,h.q.hc,h.bi,h.q.hv.1,ezr,q1,h.cz,h.q.hL,h.q.hX,j8,erz,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,q1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,q1,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q3,erz,q2,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,q0,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q7,bzero,j3]
        ·linarith only[q6,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q1,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,q0,ezr,h.q.hr,h.cz,h.q.hL,h.q.hX,j8,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,hz.hw,q7,bzero,j3]
       ·linarith only[j6,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,q0,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,j8,ut,q7,bzero,j3]
        ·linarith only[ezr,h.q.hr,erz,q6,h.q.he.1,h.q.hc,h.bi,h.limit,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.hr,erz,q0,h.q.hv.2,h.q.hc,h.bi,hz.hw,j6,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,q0,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,j8,erz,q7,bzero,j3]
        ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,h.q.hv.1,q6,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.limit,q7,bzero,j3]
        ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,q0,j6,h.q.hr,q1,h.cz,h.q.hL,h.q.hX,j8,erz,q7,bzero,j3]
        ·linarith only[erz,ezr,h.q.hv.2,q0,h.q.hc,h.bi,h.q.hv.1,h.limit,un,q1,h.cz,h.q.hL,h.q.hX,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[q0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q3⟩|q2|q2|q2
       ·linarith only[q2,q1]
       ·linarith only[q2,j0]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[q0,j0]
        ·linarith only[j6,h.q.hr,q1,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,ut,erz,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,q0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[h.q.hv.2,q6,h.q.hr,h.q.hc,h.bi,h.q.hv.1,erz,ezr,q1,h.limit,h.cz,h.q.hL,h.q.hX,j8,h.q.he.1,q7,bzero,j3]
        ·linarith only[j6,q0,erz,q1,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.cz,h.q.hL,h.q.hX,j8,ezr,q7,bzero,j3]
        ·linarith only[q0,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,q1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
        ·linarith only[q0,q1,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,j8,erz,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[j6,q3,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,q0,q1,erz,h.cz,h.q.hL,h.q.hX,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q6,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[j6,q0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,hz.hw,q7,bzero,j3]
        ·linarith only[q1,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.limit,q0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,j8,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,j8,hz.hw,q7,bzero,j3]
       ·linarith only[j6,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q0,q1]
        ·linarith only[j0,q0]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,q0,h.q.hv.1,q1,h.cz,h.q.hL,h.q.hX,j8,ut,q7,bzero,j3]
        ·linarith only[erz,q6,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.hv.1,q0,h.q.hv.2,erz,h.q.hc,h.bi,hz.hw,j6,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
       ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q6⟩|q0|q0|q0
        ·linarith only[q1,q0]
        ·linarith only[q0,j0]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,j6,q1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,j8,q0,q7,bzero,j3]
        ·linarith only[h.q.hr,q1,h.q.he.1,h.limit,h.q.hc,h.bi,erz,q0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.2,q7,bzero,j3]
        ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,h.bi,ut,erz,q6,q1,h.cz,h.q.hL,h.q.hX,j8,h.limit,q7,bzero,j3]
        ·linarith only[h.q.hv.2,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,q0,j6,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hr,q7,bzero,j3]
        ·linarith only[h.q.hv.1,h.q.hv.2,q0,h.q.he.1,h.q.hc,h.bi,erz,h.limit,q1,un,h.cz,h.q.hL,h.q.hX,j8,ezr,q7,bzero,j3]
        ·linarith only[q0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,h.bi,erz,h.limit,q1,ut,h.cz,h.q.hL,h.q.hX,j8,h.q.hv.1,q7,bzero,j3]
    ·linarith only[q7,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,j8,j9,bzero,j3]
    ·linarith only[j3,q5]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j8,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,f5,q7,bzero,j3]
    ·linarith only[j8,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,f5,j9,bzero,j3]
    ·linarith only[j3,q5]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
   ·linarith only[j3,j2]
   ·linarith only[j2,j3]
   ·linarith only[j2,j3]
   ·linarith only[j3,j2]
  ·rcases h.noGPay with j2|⟨j2,j8⟩|j2
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j2,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q5|⟨q5,q7⟩
    ·linarith only[j2,q5]
    ·rcases mix with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j8,hz.hw,h.q.hr,az,j2,h.q.hc,bone,erz,q7,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,j7,j0,h.bi,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·rcases h.zeros60 with ⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩
     ·rcases h.cash67 with q1|⟨q1,j0⟩
      ·linarith only[q4,q1]
      ·rcases jetCost with ⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[j7,hz.hw,bone,az,av,h.q.hc,h.bi,j0,erz,q4,h.q.hr,h.cz,h.q.hL,h.q.hX,q7,h.q.hv.1,q3,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j2,h.limit,ez,ezr,q4,h.q.hc,h.bi,j7,un,re,h.cz,h.q.hL,h.q.hX,q7,h.q.hi,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q4,ut,h.cz,h.q.hL,h.q.hX,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q4,un,re,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,f0,ez,q4,ut,h.cz,h.q.hL,h.q.hX,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,j2,ez,h.q.hi,h.q.hc,h.bi,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,j2,ez,h.q.hi,h.q.hc,h.bi,ezr,q4,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
  ·rcases h.noGPay with j2|⟨j2,j8⟩|j2
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j2,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q5|⟨q5,q7⟩
    ·linarith only[j2,q5]
    ·rcases mix with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j8,hz.hw,h.q.hr,az,j2,h.q.hc,h.bi,bone,q7,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,j7,j0,erz,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·rcases h.zeros60 with ⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6⟩
     ·rcases h.cash67 with q1|⟨q1,j0⟩
      ·linarith only[q4,q1]
      ·rcases jetCost with ⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[j7,hz.hw,q4,az,h.q.hv.1,h.q.hc,h.bi,j0,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,q7,bone,q3,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
       ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[j2,h.limit,ez,ezr,q4,h.q.hc,h.bi,j7,un,re,h.cz,h.q.hL,h.q.hX,q7,h.q.hi,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q4,ut,h.cz,h.q.hL,h.q.hX,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q4,un,re,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,f0,ez,q4,ut,h.cz,h.q.hL,h.q.hX,q7,h.q.hr,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,j2,ez,h.q.hi,h.q.hc,h.bi,ezr,q4,un,re,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
     ·rcases jetCost with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6,g1⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[f6,j2,ez,h.q.hi,h.q.hc,h.bi,ezr,q4,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,q7,h.limit,j0,bzero,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
      ·linarith only[q1,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
  ·rcases cashZ with j2|j2|⟨j2,j8⟩|⟨j2,j8⟩|j2
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
    ·rcases jetCost with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[j3,q4]
     ·linarith only[j2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,q7,j9,kz,f0,bzero,j3]
     ·linarith only[j2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,q7,j9,kz,f0,bzero,j3]
     ·linarith only[q5,q4]
    ·rcases jetCost with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[q4,j3]
     ·linarith only[j3,q4]
     ·linarith only[j2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,j7,j9,kz,f0,bzero,j3]
     ·linarith only[j2,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j9,kz,f0,bzero,j3]
     ·linarith only[q5,q4]
    ·rcases jetCost with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[q4,q5]
     ·linarith only[ez,j2,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,kwz,h.q.hL,h.q.hX,q7,kz,j7,bzero,q5]
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·rcases jetCost with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0,f6,g3⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[q4,j2]
     ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,q7,kz,j7,bzero,j2]
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·linarith only[q5,j2]
    ·rcases h.vCases with q4|⟨q4,j7,f0,f6,g3,g7⟩
     ·rcases h.fix with q1|⟨q1,j0,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
       ·linarith only[kwz,q2,h.q.hv.1,ez,j2]
       ·linarith only[q1,q2,q4,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,q7,h.q.he.2,j2,bzero,j8]
      ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
        ·linarith only[kwz,h.q.hv.1,q0,ez,j2]
        ·rcases splitGap53 h.modT (by decide) (0) with f1|f1
         ·linarith only[q1,q2,f1]
         ·linarith only[f1,un,q0,q4,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,q7,h.q.he.2,j2,j8]
       ·linarith only[q8,h.q.he.1,kwz,j5,h.q.hc,h.bi,bone,uk,h.pay.pos,ez,h.cz,h.q.hL,h.q.hX,q7,q2,j2,q4,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[g3,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.cz,h.q.hL,h.q.hX,q7,q4,j2,bzero,j8]
   ·rcases mix with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,q7,j9,kz,j3,bzero,j8]
    ·linarith only[q7,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j9,kz,j3,bzero,j8]
    ·linarith only[j2,q5]
   ·linarith only[j2,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j3,g0⟩|⟨j3,g0⟩|⟨j3,g0,g4⟩|⟨j3,g0,g4⟩|⟨j3,g0⟩
  ·rcases hf with j2|j2
   ·rcases geFarhighB128d more with q5|q5|q5
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[h.so,q5,ie,h.q.hi,h.q.hc,h.bi,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,j7,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,j3,ie,h.q.hi,h.q.hc,h.bi,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f0,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[j3,q4]
     ·linarith only[j3,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q5,h.so,j2,h.q.hi,av,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,j7,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,j3,ie,j2,h.q.hi,h.q.hc,h.bi,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f0,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[j3,q4]
     ·linarith only[j3,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[h.so,q5,ie,h.q.hi,h.q.hc,h.bi,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,j7,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,j3,ie,h.q.hi,h.q.hc,h.bi,q5,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,f0,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[j3,q4]
     ·linarith only[j3,q4]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j3,j2,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,q7,jetCost,bzero,hg]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j2,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,j9,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j3,q5]
    ·linarith only[h.so,j3,h.q.hi,h.q.hc,h.bi,ie,j2,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,j9,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j3,q5]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j2,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,j9,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
  ·rcases hf with j2|j2
   ·rcases id hp with q5|⟨q5,q7⟩|q5
    ·linarith only[q5,j3]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[j7,j3]
     ·linarith only[h.pay.pos,h.so,j2,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,h.cz,q7,h.q.hX,f0,h.q.he.1,jetCost,bzero,q5]
     ·linarith only[q5,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,q5]
     ·linarith only[j7,q5]
     ·linarith only[q4,q5]
     ·linarith only[h.pay.pos,h.so,j2,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,h.cz,h.q.hL,h.q.hX,j7,h.q.he.1,jetCost,bzero,ef]
   ·rcases id hp with q5|⟨q5,q7⟩|q5
    ·linarith only[q5,j3]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,j3]
     ·linarith only[j7,j3]
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·linarith only[h.pay.pos,h.so,j2,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,q1,un,h.cz,q7,h.q.hX,f0,jetCost,bzero,q5]
      ·linarith only[q1,h.so,j2,bone,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,q7,h.q.hX,f0,jetCost,av,q5]
     ·linarith only[q5,q4]
    ·rcases costs53 mix hp with ⟨q4,j7⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩
     ·linarith only[q4,q5]
     ·linarith only[j7,q5]
     ·linarith only[q4,q5]
     ·linarith only[h.pay.floor,j2,av,ie,h.q.hi,hw,h.bi,her,cm,h.q.he.2,un,bone,h.cz,h.q.hL,h.q.hX,j7,jetCost,bzero,q5]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q7,j3]
    ·linarith only[q5,j3]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,j2,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,q7,jetCost,bzero,j3]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q7,j3]
    ·linarith only[q5,j3]
    ·linarith only[h.pay.floor,j2,av,ie,her,h.q.he.2,h.bi,hw,cm,h.q.hi,bone,un,h.cz,h.q.hL,h.q.hX,q7,jetCost,bzero,j3]
  ·rcases hf with j2|j2
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q7,j3]
    ·linarith only[q5,j3]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,j2,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,q7,jetCost,bzero,j3]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q7,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,h.pay.floor,ie,un,hw,her,h.q.he.2,h.bi,av,cm,j2,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,q7,jetCost,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.pay.pos;have y8:=h.q.he.1;have o0:=h.q.hv.1;have o2:=h.q.hc;have o4:=h.q.hi;have o5:=h.q.hr;have o6:=h.q.ha;have o9:=h.cz;have t0:=h.bi;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o5;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q5|q5
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax0,hX,j0,lmu3,q4,hg,bzero,q3]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j1,q8,j0,wax0,q4,hg,bzero,q3]
        ·linarith only[hk,y8,t2,o6,q8,o2,t1,o4,o0,y6,av,bone,o9,j1,j0,wax0,q4,hg,bzero,q3]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j0,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,j5,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j1,j5,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,q8,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,q3,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,j0]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,q3,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,q8,q1,wax0,q4,hg,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,lmu,bone,o9,wax0,hX,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j1,q8,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q4,q8,o2,t0,uv,ie,wax0,bone,o9,j1,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j0,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,q3,j5,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j1,j5,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,q8,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j6,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q4,j5,o2,t0,uv,ie,wax0,bone,o9,q3,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,j5,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,j5,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j6,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j0,q3,q1,y6,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j0,j1,q1,y6,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j0,j1,q1,y6,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,q4,o2,t0,uv,ie,wax0,bone,o9,j0,q8,q1,y6,t2,hg,y8,bzero,j5]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,lmu2,bone,o9,q1,hX,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,j1,q8,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q5,q8,o2,t0,uv,ie,q1,bone,o9,j1,j0,y6,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,q3,q8,j0,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,j5,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j1,j5,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j1,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q8,j6,wax0,y6,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,q3,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j1,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j1,j6,wax0,y6,av,hg,q4,bzero,j0]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q8,j6,wax0,y6,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,q3,q1,wax0,y6,av,hg,q4,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,j1,q1,wax0,y6,av,hg,q4,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,j1,q1,wax0,y6,av,hg,q4,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,q8,q1,wax0,y6,av,hg,q4,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,lmu2,bone,o9,wax0,hX,j0,y6,q4,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j1,q8,j0,y6,q4,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,q8,o2,t0,uv,ie,wax0,bone,o9,j1,j0,y6,q4,t2,hg,y8,bzero,q3]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j0,y6,q4,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,j5,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j1,j5,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,q8,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j6,y6,q4,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j5,o2,t0,uv,ie,wax0,bone,o9,q3,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,j5,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,j5,o2,t0,uv,ie,wax0,bone,o9,j1,j6,y6,q4,t2,hg,y8,bzero,j0]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,q8,j6,y6,q4,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j0,q3,q1,y6,q4,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j0,j1,q1,y6,q4,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j0,j1,q1,y6,q4,t2,hg,y8,bzero,j5]
        ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j0,q8,q1,y6,q4,t2,hg,y8,bzero,j5]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,lmu3,bone,o9,q0,hX,q3,y8,t2,hg,y6,bzero,q6]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j4,q9,q3,wax0,q1,av,hg,y6,bzero,q6]
         ·linarith only[t2,hk,o6,q9,o2,t1,y8,o0,o4,bone,o9,j4,q3,wax0,q1,av,hg,y6,bzero,q6]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,q9,q3,wax0,q1,av,hg,y6,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q6,q8,j1,y8,t2,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j4,q8,j1,wax0,q1,av,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,q9,o2,t1,y8,o0,o4,bone,o9,j4,j1,wax0,q1,av,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,q1,av,hg,y6,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,q8,o2,t0,uv,ie,q0,bone,o9,q6,j1,y8,t2,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j4,j1,wax0,q1,av,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j4,j1,wax0,q1,av,hg,y6,bzero,q3]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,q1,av,hg,y6,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q3,q6,q2,y8,t2,hg,y6,bzero,q8]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,j4,q2,wax0,q1,av,hg,y6,bzero,q8]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,j4,q2,wax0,q1,av,hg,y6,bzero,q8]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q9,q2,wax0,q1,av,hg,y6,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,lmu3,bone,o9,wax0,hX,q3,y6,y8,t2,hg,q1,bzero,q6]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j4,q9,q3,y6,y8,t2,hg,q1,bzero,q6]
         ·linarith only[hk,o4,q9,o2,t0,uv,ie,wax0,bone,o9,j4,q3,y6,y8,t2,hg,q1,bzero,q6]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q6,q9,q3,y6,y8,t2,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q6,q8,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,j4,q8,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,q9,o2,t0,uv,ie,wax0,bone,o9,j4,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q6,q9,j1,y6,y8,t2,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,q8,o2,t0,uv,ie,wax0,bone,o9,q6,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,q8,o2,t0,uv,ie,wax0,bone,o9,j4,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,q8,o2,t0,uv,ie,wax0,bone,o9,j4,j1,y6,y8,t2,hg,q1,bzero,q3]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q6,q9,j1,y6,y8,t2,hg,q1,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,q6,q2,y6,y8,t2,hg,q1,bzero,q8]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,j4,q2,y6,y8,t2,hg,q1,bzero,q8]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,j4,q2,y6,y8,t2,hg,q1,bzero,q8]
         ·linarith only[hk,o4,o2,t0,uv,ie,wax0,bone,o9,q3,q9,q2,y6,y8,t2,hg,q1,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,lmu3,bone,o9,q2,hX,q3,y8,y6,t2,hg,q4,bzero,q6]
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,j4,q9,q3,y8,y6,t2,hg,q4,bzero,q6]
         ·linarith only[hk,o4,q9,o2,t0,uv,ie,q2,bone,o9,j4,q3,y8,y6,t2,hg,q4,bzero,q6]
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q3,y8,y6,t2,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q6,q8,j1,y8,y6,t2,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,j4,q8,j1,wax0,y6,av,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q9,o2,t1,y8,o0,o4,bone,o9,j4,q1,j1,wax0,y6,av,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,q8,o2,t0,uv,ie,q0,bone,o9,q6,j1,y8,y6,t2,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j4,q1,j1,wax0,y6,av,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j4,q1,j1,wax0,y6,av,hg,bzero,q3]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q3,q6,q2,y8,y6,t2,hg,bzero,q8]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,j4,q2,wax0,y6,av,hg,bzero,q8]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,j4,q2,wax0,y6,av,hg,bzero,q8]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q2,wax0,y6,av,hg,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax0,hX,q3,lmu3,q1,y8,hg,bzero,q6]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,j4,q9,q3,wax0,q1,y8,hg,bzero,q6]
         ·linarith only[t2,hk,o4,q9,o2,t0,ie,y6,uv,bone,o9,j4,q3,wax0,q1,y8,hg,bzero,q6]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,q3,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q8,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,j4,q8,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,q9,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,q6,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,q3]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,q6,q2,wax0,q1,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,j4,q2,wax0,q1,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,j4,q2,wax0,q1,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,q9,q2,wax0,q1,y8,hg,bzero,q8]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,q3,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q9,q2,wax0,q1,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q1,o2,t0,uv,ie,wax0,bone,o9,q6,q9,q3,y6,y8,t2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q1,o2,t0,uv,ie,wax0,bone,o9,q6,q9,j1,y6,y8,t2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q1,o2,t0,uv,ie,wax0,bone,o9,q6,q9,j1,y6,y8,t2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[o4,q1,o2,t0,uv,ie,wax0,bone,o9,q3,q9,q2,y6,y8,t2,hg,hk,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q3,y8,y6,t2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q2,wax0,y6,av,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q0,q7,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,q3,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q3,q9,q2,wax0,q1,y8,hg,bzero,q8]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q5|q5
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax2,q3,j0,q1,hg,q5,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax2,j1,j0,q1,hg,q5,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,q8,o2,t1,o4,o0,y6,av,bone,o9,j1,j0,q1,hg,q5,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j0,q1,hg,q5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax2,q3,j6,q2,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax0,j1,j6,xmu3,q4,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,q8,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,j2,q3,j6,q2,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,j5,o2,t1,o4,o0,y6,av,bone,o9,j1,j6,wax0,q4,hg,bzero,wax1]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,j6,wax0,q4,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,j0,q3,q1,q2,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,q1,wax0,q4,hg,bzero,j5]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,q8,q1,wax0,q4,hg,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax2,q3,j0,y6,q1,av,hg,q5,bzero,wax1]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax2,j1,j0,y6,q1,av,hg,q5,bzero,wax1]
        ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,j1,j0,y6,q1,av,hg,q5,bzero,wax1]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q8,j0,y6,q1,av,hg,q5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax2,q3,j6,y6,q2,av,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,wax0,j1,j6,y6,xmu,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,q8,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,wax0,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,q3,q8,j6,y6,wax0,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j2,q3,j6,y6,q2,av,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,j5,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,wax0,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,j5,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,wax0,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,q3,q8,j6,y6,wax0,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,j0,q3,q1,y6,q2,av,hg,bzero,j5]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,j0,j1,q1,y6,wax0,hg,bzero,j5]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,j0,j1,q1,y6,wax0,hg,bzero,j5]
        ·linarith only[t2,hk,y8,q4,o2,t0,uv,ie,o4,bone,o9,j0,q8,q1,y6,wax0,hg,bzero,j5]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax2,q3,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax2,j1,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,q8,o2,t0,uv,ie,q1,bone,o9,j1,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,q3,q8,j0,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax2,q3,j6,q2,y6,av,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,q1,j1,j6,xmu2,y6,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q5,q8,o2,t0,uv,ie,o4,bone,o9,j1,j6,q1,y6,hg,bzero,wax1]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,q3,q8,j6,q1,y6,hg,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j2,q3,j6,q2,y6,av,hg,bzero,wax1]
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j1,j6,wax0,y6,av,hg,q4,bzero,wax1]
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j1,j6,wax0,y6,av,hg,q4,bzero,wax1]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q8,j6,wax0,y6,av,hg,q4,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,j0,q3,q1,q2,y6,av,hg,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,j1,q1,wax0,y6,av,hg,q4,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,j1,q1,wax0,y6,av,hg,q4,bzero,j5]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,q8,q1,wax0,y6,av,hg,q4,bzero,j5]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax2,q3,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax2,j1,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,q8,o2,t0,uv,ie,q1,bone,o9,j1,j0,y6,t2,hg,y8,bzero,wax1]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,q3,q8,j0,y6,t2,hg,y8,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax2,q3,j6,y6,av,hg,q2,bzero,wax1]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax0,j1,j6,y6,q4,hg,xmu2,bzero,wax1]
        ·linarith only[t2,hk,y8,q8,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,q4,hg,wax0,bzero,wax1]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q3,q8,j6,y6,q4,hg,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j5,o2,t1,y8,o0,o4,bone,o9,j2,q3,j6,y6,av,hg,q2,bzero,wax1]
        ·linarith only[t2,hk,y8,j5,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,q4,hg,wax0,bzero,wax1]
        ·linarith only[t2,hk,y8,j5,o2,t0,uv,ie,o4,bone,o9,j1,j6,y6,q4,hg,wax0,bzero,wax1]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q3,q8,j6,y6,q4,hg,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,j0,q3,q1,y6,av,hg,q2,bzero,j5]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,j0,j1,q1,y6,q4,hg,wax0,bzero,j5]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,j0,j1,q1,y6,q4,hg,wax0,bzero,j5]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,j0,q8,q1,y6,q4,hg,wax0,bzero,j5]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nearDiv53 nuq2 with q1|⟨q1,j0⟩
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,wax2,f2,q6,y8,t2,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,wax2,f4,q6,q0,av,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,f3,o2,t1,y8,o0,o4,bone,o9,q4,f4,q6,q0,av,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,q6,q0,av,hg,y6,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,wax2,f2,j4,y8,t2,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,f1,f4,j4,xmu3,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,f3,o2,t1,y8,o0,o4,bone,o9,f4,j4,wax0,q2,av,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,f2,f3,j4,wax0,q2,av,hg,y6,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,q9,o2,t0,uv,ie,f1,bone,o9,f2,j4,y8,t2,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,y8,j2,q9,o2,t0,uv,ie,o4,bone,o9,f4,j4,f1,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,q9,o2,t1,y8,o0,o4,bone,o9,f4,j4,wax0,q2,av,hg,y6,bzero,wax1]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,f2,f3,j4,wax0,q2,av,hg,y6,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,q6,f2,q0,y8,t2,hg,y6,bzero,q9]
          ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q6,f4,q0,f1,hg,y6,bzero,q9]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,f4,q0,wax0,q2,av,hg,y6,bzero,q9]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,f3,q0,wax0,q2,av,hg,y6,bzero,q9]
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,wax2,f2,q6,y6,y8,t2,hg,bzero,wax1]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,wax2,f4,q6,y6,q0,av,hg,bzero,wax1]
          ·linarith only[t2,hk,o6,f3,o2,t1,y8,o0,o4,bone,o9,q4,f4,q6,y6,q0,av,hg,bzero,wax1]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,q6,y6,q0,av,hg,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,wax2,f2,j4,y6,y8,t2,hg,bzero,wax1]
          ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax0,f4,j4,y6,xmu3,hg,q2,bzero,wax1]
          ·linarith only[t2,hk,y8,f3,o2,t0,uv,ie,o4,bone,o9,f4,j4,y6,wax0,hg,q2,bzero,wax1]
          ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,f2,f3,j4,y6,wax0,hg,q2,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,q9,o2,t0,uv,ie,f1,bone,o9,f2,j4,y6,y8,t2,hg,bzero,wax1]
          ·linarith only[t2,hk,y8,q9,o2,t0,uv,ie,o4,bone,o9,f4,j4,y6,wax0,hg,q2,bzero,wax1]
          ·linarith only[t2,hk,y8,q9,o2,t0,uv,ie,o4,bone,o9,f4,j4,y6,wax0,hg,q2,bzero,wax1]
          ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,f2,f3,j4,y6,wax0,hg,q2,bzero,f1]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,q6,f2,q0,y6,y8,t2,hg,bzero,q9]
          ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q6,f4,q0,y6,wax0,hg,q2,bzero,q9]
          ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q6,f4,q0,y6,wax0,hg,q2,bzero,q9]
          ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q6,f3,q0,y6,wax0,hg,q2,bzero,q9]
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[y8,hk,uv,o2,t0,y6,ie,o4,bone,o9,q6,f2,q0,j2,t2,hg,f1,bzero,q9]
          ·linarith only[y8,o4,hk,uv,o2,t0,ie,f1,bone,o9,q6,f4,q0,j2,t2,hg,y6,bzero,q9]
          ·linarith only[t2,hk,o6,y8,o2,t1,wax0,o0,o4,bone,o9,q6,f4,q0,q2,av,hg,y6,bzero,q9]
          ·linarith only[t2,hk,o6,y8,o2,t1,wax0,o0,o4,bone,o9,q6,f3,q0,q2,av,hg,y6,bzero,q9]
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f2,q0,f1,j2,t2,hg,bzero,q9]
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f4,q0,wax0,t2,hg,q2,bzero,q9]
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f4,q0,wax0,t2,hg,q2,bzero,q9]
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f3,q0,wax0,t2,hg,q2,bzero,q9]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,wax2,q6,q3,y8,y6,t2,hg,q4,bzero,wax1]
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,wax2,j4,q3,y8,y6,t2,hg,q4,bzero,wax1]
         ·linarith only[hk,o4,q9,o2,t0,uv,ie,q2,bone,o9,j4,q3,y8,y6,t2,hg,q4,bzero,wax1]
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q3,y8,y6,t2,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,wax2,q6,j1,y8,y6,t2,hg,bzero,wax1]
         ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q2,j4,j1,xmu3,y6,hg,q4,bzero,wax1]
         ·linarith only[t2,hk,y8,q9,o2,t0,uv,ie,o4,bone,o9,j4,j1,q2,y6,hg,q4,bzero,wax1]
         ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q6,q9,j1,q2,y6,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,q8,o2,t0,uv,ie,q0,bone,o9,q6,j1,y8,y6,t2,hg,bzero,wax1]
         ·linarith only[t2,hk,y8,j2,q8,o2,t0,uv,ie,o4,bone,o9,j4,j1,q0,y6,hg,bzero,wax1]
         ·linarith only[t2,hk,o6,q8,o2,t1,y8,o0,o4,bone,o9,q1,j4,j1,wax0,y6,av,hg,bzero,wax1]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q3,q6,q2,y8,y6,t2,hg,bzero,q8]
         ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q3,j4,q2,q0,y6,hg,bzero,q8]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,j4,q2,wax0,y6,av,hg,bzero,q8]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q2,wax0,y6,av,hg,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax2,q6,q3,q2,y8,hg,q4,bzero,wax1]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax2,j4,q3,q2,y8,hg,q4,bzero,wax1]
         ·linarith only[t2,hk,o4,q9,o2,t0,ie,y6,uv,bone,o9,j4,q3,q2,y8,hg,q4,bzero,wax1]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,q3,q2,y8,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax2,q6,j1,q0,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax0,j4,j1,xmu3,q1,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,q9,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,j2,q6,j1,q0,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,q8,o2,t0,ie,y6,uv,bone,o9,j4,j1,wax0,q1,y8,hg,bzero,wax1]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,q3,q6,q2,q0,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,j4,q2,wax0,q1,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,j4,q2,wax0,q1,y8,hg,bzero,q8]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,q9,q2,wax0,q1,y8,hg,bzero,q8]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,q4,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,q3,q2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,j1,wax0,q1,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q9,q2,wax0,q1,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,q9,q3,y6,q2,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,y8,q1,o2,t0,uv,ie,o4,bone,o9,q6,q9,j1,y6,wax0,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,y8,q1,o2,t0,uv,ie,o4,bone,o9,q6,q9,j1,y6,wax0,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t2,y8,q1,o2,t0,uv,ie,o4,bone,o9,q3,q9,q2,y6,wax0,hg,hk,bzero,q8]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q3,y8,y6,t2,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,y8,q4,o2,t0,uv,ie,o4,bone,o9,q6,q9,j1,q2,y6,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,j1,wax0,y6,av,hg,hk,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q2,wax0,y6,av,hg,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,q3,q2,y8,hg,q4,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,hg,q0]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,j1,wax0,q1,y8,hg,bzero,q0]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q3,q9,q2,wax0,q1,y8,hg,bzero,q8]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q5|q5
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,q3,wax1,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,j1,wax1,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,j1,wax1,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,q2,j0,q1,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,q3,j2,wax1,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,j1,wax1,j6,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,j1,wax1,j6,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,q2,j6,q1,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,q3,j2,wax1,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,wax2,o2,t1,o4,o0,y6,av,bone,o9,j1,j2,wax1,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,wax0,o2,t1,o4,o0,y6,av,bone,o9,j1,j2,xmu3,j6,lmu3,q4,hg,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q8,q2,j6,wax0,q4,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,j0,q3,j5,q1,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,j5,q1,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,j1,j5,q1,wax0,q4,hg,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,j0,q8,j5,q1,wax0,q4,hg,bzero]
      ·rcases nearDiv53 nuq3 with q1|⟨q1,j0⟩
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q6,wax1,q3,y6,q2,av,hg,q5,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,wax1,q3,y6,q2,av,hg,q5,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,wax1,q3,y6,q2,av,hg,q5,bzero]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,q3,y6,q2,av,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q6,j2,wax1,j1,y6,q0,av,hg,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,wax1,j1,y6,q2,av,hg,q5,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,wax1,j1,y6,q2,av,hg,q5,bzero]
         ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,q2,av,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q6,j2,wax1,j1,y6,q0,av,hg,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,j2,wax1,j1,y6,q0,av,hg,bzero]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,j4,j2,xmu3,j1,y6,lmu3,av,hg,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,q1,av,cm,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,q6,q8,q2,y6,q0,av,hg,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,j4,q8,q2,y6,q0,av,hg,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,j4,q8,q2,y6,q1,av,cm,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,q9,q8,q2,y6,q1,av,cm,bzero]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,hk,o6,o0,o2,t1,y8,q2,o4,bone,o9,q6,q9,q0,q3,y6,av,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,hk,o6,y8,o2,t1,q2,o0,o4,bone,o9,q6,q9,q0,j1,y6,av,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,hk,o6,av,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,q2,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,wax0,y8,hk,o2,t0,uv,ie,o4,bone,o9,q3,q9,q8,q2,y6,q4,hg,bzero]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q1,bone,o9,q3,wax1,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q1,bone,o9,j1,wax1,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q1,bone,o9,j1,wax1,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,q3,q8,q2,j0,y6,t2,hg,y8,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q3,j2,wax1,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,y8,q5,wax2,o2,t0,uv,ie,o4,bone,o9,j1,wax1,j6,q1,y6,hg,bzero]
        ·linarith only[t2,hk,y8,q5,wax2,o2,t0,uv,ie,o4,bone,o9,j1,wax1,j6,q1,y6,hg,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,q3,q8,q2,j6,q1,y6,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q3,j2,wax1,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j1,j2,wax1,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,wax0,o2,t1,y8,o0,o4,bone,o9,j1,j2,xmu3,j6,lmu3,y6,av,hg,q4,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q3,q8,q2,j6,wax0,y6,av,hg,q4,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,j0,q3,j5,q1,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,j0,j1,j5,q1,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,j1,j5,q1,wax0,y6,av,hg,q4,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,j0,q8,j5,q1,wax0,y6,av,hg,q4,bzero]
      ·rcases nearDiv53 nuq3 with q1|⟨q1,j0⟩
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q2,bone,o9,q6,wax1,q3,y6,t2,hg,y8,bzero]
         ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q2,bone,o9,j4,wax1,q3,y6,t2,hg,y8,bzero]
         ·linarith only[hk,o4,q5,wax2,o2,t0,uv,ie,q2,bone,o9,j4,wax1,q3,y6,t2,hg,y8,bzero]
         ·linarith only[hk,o4,q5,o2,t0,uv,ie,q2,bone,o9,q6,q9,q0,q3,y6,t2,hg,y8,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q6,j2,wax1,j1,y6,av,hg,q0,bzero]
         ·linarith only[t2,hk,y8,q5,wax2,o2,t0,uv,ie,o4,bone,o9,j4,wax1,j1,y6,hg,q2,bzero]
         ·linarith only[t2,hk,y8,q5,wax2,o2,t0,uv,ie,o4,bone,o9,j4,wax1,j1,y6,hg,q2,bzero]
         ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,j1,y6,hg,q2,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,q6,j2,wax1,j1,y6,av,hg,q0,bzero]
         ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,j4,j2,wax1,j1,y6,av,hg,q0,bzero]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,j4,j2,xmu3,j1,y6,av,hg,lmu3,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,av,cm,q1,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,q6,q8,q2,y6,av,hg,q0,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,j4,q8,q2,y6,av,hg,q0,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,j4,q8,q2,y6,av,cm,q1,bzero]
         ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,q3,q9,q8,q2,y6,av,cm,q1,bzero]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,q3,q2,t2,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,j1,q2,t2,hg,q5,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,wax0,y8,hk,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,j1,y6,q4,hg,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,q0,hg]
         ·linarith only[t2,wax0,y8,hk,o2,t0,uv,ie,o4,bone,o9,q3,q9,q8,q2,y6,q4,hg,bzero]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q4|q4
      ·rcases nearDiv53 nuq2 with q1|⟨q1,j0⟩
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,q6,y8,t2,hg,y6,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,q6,q0,av,hg,y6,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,q6,q0,av,hg,y6,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,q6,q0,av,hg,y6,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,j4,y8,t2,hg,y6,bzero]
          ·linarith only[t2,hk,y8,j2,wax2,o2,t0,uv,ie,o4,bone,o9,f4,wax1,j4,f1,hg,y6,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,j4,q0,av,hg,y6,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,j4,q0,av,hg,y6,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,j4,y8,t2,hg,y6,bzero]
          ·linarith only[t2,hk,y8,j2,wax2,o2,t0,uv,ie,o4,bone,o9,f4,wax1,j4,f1,hg,y6,bzero]
          ·linarith only[t2,hk,o6,wax0,o2,t1,y8,o0,o4,bone,o9,f4,q4,xmu2,j4,lmu2,q2,av,hg,y6,bzero]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,j4,wax0,q2,av,hg,y6,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,q6,f2,q9,q0,y8,t2,hg,y6,bzero]
          ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q6,f4,q9,q0,f1,hg,y6,bzero]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,f4,q9,q0,wax0,q2,av,hg,y6,bzero]
          ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,q6,f3,q9,q0,wax0,q2,av,hg,y6,bzero]
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,q6,y6,y8,t2,hg,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,q6,y6,q0,av,hg,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,q6,y6,q0,av,hg,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,q6,y6,q0,av,hg,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,j4,y6,y8,t2,hg,bzero]
          ·linarith only[t2,hk,y8,j2,wax2,o2,t0,uv,ie,o4,bone,o9,f4,wax1,j4,y6,f1,hg,bzero]
          ·linarith only[t2,hk,o6,wax2,o2,t1,y8,o0,o4,bone,o9,f4,q4,wax1,j4,y6,q0,av,hg,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,j4,y6,q0,av,hg,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,f1,bone,o9,f2,wax1,j4,y6,y8,t2,hg,bzero]
          ·linarith only[t2,hk,y8,j2,wax2,o2,t0,uv,ie,o4,bone,o9,f4,wax1,j4,y6,f1,hg,bzero]
          ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,f4,q4,xmu2,j4,y6,lmu2,av,hg,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,f2,f3,f1,j4,y6,q1,av,cm,bzero]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[hk,o4,j2,o2,t0,uv,ie,f1,bone,o9,q6,f2,q9,q0,y6,y8,t2,hg,bzero]
          ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q6,f4,q9,q0,y6,f1,hg,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,f4,q9,q0,y6,q1,av,cm,bzero]
          ·linarith only[t2,hk,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,f3,q9,q0,y6,q1,av,cm,bzero]
       ·rcases nu with q2|q2
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[y8,hk,t2,o2,t0,uv,ie,o4,bone,o9,q6,f2,q9,q0,j2,y6,hg,f1,bzero]
          ·linarith only[o4,hk,t2,o2,t0,uv,ie,f1,bone,o9,q6,f4,q9,q0,j2,y8,hg,y6,bzero]
          ·linarith only[t2,hk,o6,av,o2,t1,y8,o0,o4,bone,o9,q6,f4,q9,q0,q2,wax0,hg,y6,bzero]
          ·linarith only[t2,hk,o6,av,o2,t1,y8,o0,o4,bone,o9,q6,f3,q9,q0,q2,wax0,hg,y6,bzero]
        ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[j0,hg,q0]
         ·linarith only[j0,q0,hg]
         ·linarith only[j0,hg,q0]
         ·rcases eqn3 with ⟨f1,f2⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3,f4⟩|⟨f1,f2,f3⟩
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f2,q9,q0,f1,j2,t2,hg,bzero]
          ·linarith only[y8,hk,y6,o2,t0,uv,ie,o4,bone,o9,q6,f4,q9,q0,f1,j2,t2,hg,bzero]
          ·linarith only[t2,wax0,y8,hk,o2,t0,uv,ie,o4,bone,o9,q6,f4,q9,q0,y6,hg,q2,bzero]
          ·linarith only[t2,wax0,y8,hk,o2,t0,uv,ie,o4,bone,o9,q6,f3,q9,q0,y6,hg,q2,bzero]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,wax2,o2,t0,uv,ie,q2,bone,o9,q6,wax1,q3,y8,y6,t2,hg,q4,bzero]
         ·linarith only[hk,o4,wax2,o2,t0,uv,ie,q2,bone,o9,j4,wax1,q3,y8,y6,t2,hg,q4,bzero]
         ·linarith only[hk,o4,wax2,o2,t0,uv,ie,q2,bone,o9,j4,wax1,q3,y8,y6,t2,hg,q4,bzero]
         ·linarith only[hk,o4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q0,q3,y8,y6,t2,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,q0,bone,o9,q6,wax1,j1,y8,y6,t2,hg,bzero]
         ·linarith only[t2,hk,y8,wax2,o2,t0,uv,ie,o4,bone,o9,j4,wax1,j1,q2,y6,hg,q4,bzero]
         ·linarith only[t2,hk,y8,wax2,o2,t0,uv,ie,o4,bone,o9,j4,wax1,j1,q2,y6,hg,q4,bzero]
         ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,j1,q2,y6,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,wax2,o2,t0,uv,ie,q0,bone,o9,q6,wax1,j1,y8,y6,t2,hg,bzero]
         ·linarith only[t2,hk,y8,j2,wax2,o2,t0,uv,ie,o4,bone,o9,j4,wax1,j1,q0,y6,hg,bzero]
         ·linarith only[t2,hk,o6,wax0,o2,t1,y8,o0,o4,bone,o9,j4,q1,xmu,j1,lmu,y6,av,hg,bzero]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,wax0,y6,av,hg,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[hk,o4,j2,o2,t0,uv,ie,q0,bone,o9,q3,q6,q8,q2,y8,y6,t2,hg,bzero]
         ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,q3,j4,q8,q2,q0,y6,hg,bzero]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,j4,q8,q2,wax0,y6,av,hg,bzero]
         ·linarith only[t2,hk,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q8,q2,wax0,y6,av,hg,bzero]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,q6,wax1,q3,q2,y8,hg,q4,bzero]
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,j4,wax1,q3,q2,y8,hg,q4,bzero]
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,j4,wax1,q3,q2,y8,hg,q4,bzero]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,q3,q2,y8,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,q6,j2,wax1,j1,q0,y8,hg,bzero]
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,j4,wax1,j1,q2,y8,hg,q4,bzero]
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,j4,wax1,j1,q2,y8,hg,q4,bzero]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,j1,q2,y8,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,q6,j2,wax1,j1,q0,y8,hg,bzero]
         ·linarith only[t2,hk,o4,wax2,o2,t0,ie,y6,uv,bone,o9,j4,j2,wax1,j1,q0,y8,hg,bzero]
         ·linarith only[t2,hk,o4,wax0,o2,t0,ie,y6,uv,bone,o9,j4,j2,xmu3,j1,lmu3,q1,y8,hg,bzero]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,j1,wax0,q1,y8,hg,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,q3,q6,q8,q2,q0,y8,hg,bzero]
         ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,q3,j4,q8,q2,q0,y8,hg,bzero]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,j4,q8,q2,wax0,q1,y8,hg,bzero]
         ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,q3,q9,q8,q2,wax0,q1,y8,hg,bzero]
     ·rcases nu2 with q4|q4
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,q4,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,q0,q3,q2,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,q4,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,q0,j1,q2,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q6,q9,q0,j1,wax0,q1,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,q3,q9,q8,q2,wax0,q1,hg,hk,bzero]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,q3,y6,q2,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,q2,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q4,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,y6,q2,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t2,y8,q1,o2,t0,uv,ie,o4,bone,o9,q3,q9,q8,q2,y6,wax0,hg,hk,bzero]
      ·rcases nu with q1|q1
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[o4,q4,o2,t0,uv,ie,q2,bone,o9,q6,q9,q0,q3,y8,y6,t2,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,y8,q4,o2,t0,uv,ie,o4,bone,o9,q6,q9,q0,j1,q2,y6,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q6,q9,q0,j1,wax0,y6,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q0,q7,hg]
         ·linarith only[t2,o6,q1,o2,t1,y8,o0,o4,bone,o9,q3,q9,q8,q2,wax0,y6,av,hg,hk,bzero]
       ·rcases eqn2 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,q3,q2,y8,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,j1,q2,y8,hg,q4,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q6,q9,q0,j1,wax0,q1,y8,hg,bzero]
        ·rcases eqn3 with ⟨q0,q6⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9⟩
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[q7,q0,hg]
         ·linarith only[t2,o4,hk,o2,t0,ie,y6,uv,bone,o9,q3,q9,q8,q2,wax0,q1,y8,hg,bzero]
   ·rcases nu3 with j2|j2
    ·rcases nu2 with q5|q5
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,q3,wax0,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j0,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,q8,wax0,j0,q1,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,q3,wax0,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j6,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j6,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,q8,wax0,j6,q1,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,q3,wax0,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j6,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,wax0,j6,q1,hg,q5,bzero]
        ·linarith only[hk,y8,t2,o6,o2,t1,o4,o0,y6,av,bone,o9,wax1,q8,wax0,j6,q1,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,q3,j5,wax0,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,j5,wax0,q2,hg,bzero]
        ·linarith only[hk,y8,t2,o6,j2,o2,t1,o4,o0,y6,av,bone,o9,wax1,j1,j5,wax0,q2,hg,bzero]
        ·linarith only[hk,y8,t2,ie,j2,g0x0,t1,o4,uk,y6,av,bone,o9,o5,q8,j5,xmu3,lmu3,cm,bzero]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j0,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j0,y6,q1,av,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,y6,q1,av,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q1,av,hg,q5,bzero]
        ·linarith only[t2,hk,o6,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,y6,q1,av,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,j5,wax0,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,y6,q2,av,hg,bzero]
        ·linarith only[t2,hk,ie,j2,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu3,y6,lmu3,av,cm,bzero]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,q3,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,q8,wax0,j0,y6,t2,hg,y8,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q1,y6,hg,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q1,y6,hg,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,q1,y6,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,q1,y6,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,j5,wax0,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,q2,y6,av,hg,bzero]
        ·linarith only[t2,hk,ie,j2,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu3,lmu3,y6,av,cm,bzero]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,q3,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y6,t2,hg,y8,bzero]
        ·linarith only[hk,o4,q5,o2,t0,uv,ie,q1,bone,o9,wax1,q8,wax0,j0,y6,t2,hg,y8,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,y6,hg,q1,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,y6,hg,q1,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,y6,hg,q1,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,wax0,j6,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,y8,q5,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,y6,hg,q1,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,q3,j5,wax0,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,o6,j2,o2,t1,y8,o0,o4,bone,o9,wax1,j1,j5,wax0,y6,av,hg,q2,bzero]
        ·linarith only[t2,hk,ie,j2,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu3,y6,av,cm,lmu3,bzero]
    ·rcases nu2 with q5|q5
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j0,y8,t2,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,q1,av,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,q1,av,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j0,q1,av,hg,y6,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y8,t2,hg,y6,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q2,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,q1,av,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,q1,av,hg,y6,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y8,t2,hg,y6,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q2,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,q1,av,hg,y6,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,q1,av,hg,y6,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,j5,wax0,y8,t2,hg,y6,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,q2,hg,y6,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,q2,hg,y6,bzero]
        ·linarith only[t2,hk,ie,q5,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu2,lmu2,av,cm,y6,bzero]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j0,y6,y8,t2,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,y6,q1,av,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j0,y6,q1,av,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j0,y6,q1,av,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y6,y8,t2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,y6,q2,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q1,av,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,y6,q1,av,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y6,y8,t2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,y6,q2,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,j1,wax0,j6,y6,q1,av,hg,bzero]
        ·linarith only[t2,hk,o6,q5,o2,t1,y8,o0,o4,bone,o9,wax1,q8,wax0,j6,y6,q1,av,hg,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,j5,wax0,y6,y8,t2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,y6,q2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,y6,q2,hg,bzero]
        ·linarith only[t2,hk,ie,q5,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu2,y6,lmu2,av,cm,bzero]
     ·rcases nu with q4|q4
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,o2,t0,uv,ie,q1,bone,o9,wax1,q3,wax0,j0,y8,y6,t2,hg,q5,bzero]
        ·linarith only[hk,o4,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y8,y6,t2,hg,q5,bzero]
        ·linarith only[hk,o4,o2,t0,uv,ie,q1,bone,o9,wax1,j1,wax0,j0,y8,y6,t2,hg,q5,bzero]
        ·linarith only[hk,o4,o2,t0,uv,ie,q1,bone,o9,wax1,q8,wax0,j0,y8,y6,t2,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y8,y6,t2,hg,bzero]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q1,y6,hg,q5,bzero]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q1,y6,hg,q5,bzero]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,q1,y6,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,wax0,j6,y8,y6,t2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q2,y6,hg,bzero]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,wax1,j1,wax0,j6,q1,y6,hg,q5,bzero]
        ·linarith only[t2,hk,y8,o2,t0,uv,ie,o4,bone,o9,wax1,q8,wax0,j6,q1,y6,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[hk,o4,j2,o2,t0,uv,ie,q2,bone,o9,wax1,q3,j5,wax0,y8,y6,t2,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,q2,y6,hg,bzero]
        ·linarith only[t2,hk,y8,j2,o2,t0,uv,ie,o4,bone,o9,wax1,j1,j5,wax0,q2,y6,hg,bzero]
        ·linarith only[t2,hk,ie,q4,g0x0,t1,y8,uk,o4,bone,o9,o5,q8,j5,xmu,lmu,y6,av,cm,bzero]
      ·rcases eqn2 with ⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,q3,wax0,j0,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j0,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j0,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,q8,wax0,j0,q1,y8,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,q3,wax0,j6,q2,y8,hg,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j6,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j6,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,q8,wax0,j6,q1,y8,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,q3,wax0,j6,q2,y8,hg,bzero]
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j6,q2,y8,hg,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,j1,wax0,j6,q1,y8,hg,q5,bzero]
        ·linarith only[t2,hk,o4,o2,t0,ie,y6,uv,bone,o9,wax1,q8,wax0,j6,q1,y8,hg,q5,bzero]
       ·rcases eqn3 with ⟨q2,q3⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8,j1⟩|⟨q2,q3,q8⟩
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,q3,j5,wax0,q2,y8,hg,bzero]
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,j1,j5,wax0,q2,y8,hg,bzero]
        ·linarith only[t2,hk,o4,j2,o2,t0,ie,y6,uv,bone,o9,wax1,j1,j5,wax0,q2,y8,hg,bzero]
        ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
         ·linarith only[t2,hk,o4,g0x0,t0,y8,ie,y6,ur,q0,o9,wax1,q8,j5,wax0,rv,cm,bzero]
         ·linarith only[hk,h.q.hs,y8,q0,o4,g0x0,t0,o0,y6,bone,un,o9,wax1,q8,j5,wax0,rv,cm]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j2|j2
   ·rcases nu2 with q5|q5
    ·linarith only[hk,y8,t2,o6,j2,o0,t1,o4,cm,y6,av,bone,o9,y2,hX,hL,lmu3,y3,q5,bzero,g0x0]
    ·linarith only[cm,hk,q5,ie,j2,t2,t1,y8,uk,o4,bone,o9,y2,y6,o5,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
    ·rcases nu2 with q4|q4
     ·linarith only[cm,hk,j2,o6,q4,t2,t1,y8,o0,o4,bone,o9,xmu3,y6,lmu2,y2,av,y3,lmu3,bzero,g0x0]
     ·linarith only[t2,hk,o4,j2,ie,t0,cm,y6,uv,bone,o9,y2,q5,xmu3,lmu3,y8,y3,q4,bzero,g0x0]
    ·rcases nu2 with q4|q4
     ·linarith only[q5,y8,lmu2,o6,q4,o0,t1,o4,cm,y6,av,bone,o9,t2,xmu2,y2,y3,hk,bzero,g0x0]
     ·linarith only[t2,q5,o4,xmu3,ie,t0,y8,cm,y6,bone,o9,q7,hk,rv,y2,ur,y3,q4,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases extra with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,f5,j9,bzero,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extraJ with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
       ·rcases step53 k (69) with q2|q2
        ·linarith only[q2,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
        ·rcases step53 i (0) with q0|q0
         ·linarith only[q0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,q1,wax0]
         ·linarith only[ie,high.eq,q1,h.bi,q0,h.q.hc,q2,h.q.he.2,hg,h.pay.pos,av,q4,h.cz,h.q.hL,h.q.hX,q7,wax0,bzero,j8]
       ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
        ·rcases h.highCash64 high with ⟨q0,q6⟩|q0|⟨q0,q6,q9,j4⟩|⟨q0,q6,q9,j4⟩
         ·linarith only[q0,q2,q4]
         ·linarith only[q1,high.eq,h.q.hi,q0,g0x0,h.bi,wax0,h.pay.pos,ie,q4,h.q.he.1,h.cz,h.q.hL,h.q.hX,q7,q2,cm,bzero,j8]
         ·linarith only[wax0,q6,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,q4,h.cz,h.q.hL,h.q.hX,q7,h.q.he.1,q2,bzero,j8]
         ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,q9,hg,h.q.hv.1,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (58) with q0|q0
         ·linarith only[hg,high.eq,q0,q8,uv,h.q.hc,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,q4,h.cz,h.q.hL,h.q.hX,q7,h.pay.pos,bzero,j8]
         ·linarith only[q0,cm,h.so,h.q.he.1,g0x0,h.bi,wax0,uv,h.q.hi,h.q.hv.1,q4,h.cz,h.q.hL,h.q.hX,q7,h.pay.pos,bzero,j8]
      ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
       ·linarith only[q4,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,la,q1,h.cz,h.q.hL,h.q.hX,q7,wax0,un,j8]
       ·linarith only[q4,q1,h.q.hi,bone,g0x0,h.bi,wax0,h.pay.pos,ie,h.q.he.1,h.cz,h.q.hL,h.q.hX,q7,h.so,cm,un,j8]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extraJ with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,f8,av,bone,un,h.cz,wax1,wax2,f7,hg,bzero,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases extra with ⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5⟩|⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5⟩|⟨j2,j8,f5,_⟩|⟨j2,j8⟩
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·linarith only[j2,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 r (89) with q1|q1
       ·linarith only[h.q.hv.1,h.so,q1,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q4,h.cz,h.q.hL,wax1,f5,j9,bzero,wax0]
       ·rcases h.uCases with q2|⟨q2,q3,q8,j1,g5⟩
        ·rcases h.vCases with q0|⟨q0,q6,q9,j4,g9,y0⟩
         ·rcases step53 k (83) with f1|f1
          ·linarith only[ie,h.pay.pos,h.q.hv.1,f1,g0x0,h.b0,cm,q1,h.so,q2,q4,h.cz,h.q.hL,wax1,f5,j9,bzero,wax0]
          ·linarith only[h.q.he.1,h.q.hi,q1,q2,g0x0,h.bi,q0,cm,h.pay.pos,f1,q4,h.cz,h.q.hL,wax1,f5,j9,bzero,wax0]
         ·linarith only[ie,high.eq,h.q.hi,h.so,q6,h.pay.pos,h.q.hc,q0,h.b0,hg,q2,q4,h.cz,h.q.hL,wax1,f5,j9,bzero,wax0]
        ·rcases step53 r (91) with q0|q0
         ·linarith only[high.eq,h.so,q8,h.q.hv.1,h.q.hc,q0,ie,hg,h.b0,um,q4,h.cz,h.q.hL,wax1,f5,h.pay.pos,j9,bzero,wax0]
         ·linarith only[q0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.bi,q4,h.cz,h.q.hL,wax1,f5,h.pay.pos,j9,bzero,wax0]
      ·rcases step53 r (89) with q1|q1
       ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q4,un,ie,h.cz,h.q.hL,wax1,f5,j9,q1,wax0]
       ·linarith only[ie,high.eq,q1,h.so,bone,av,g0x0,h.b0,cm,q4,un,h.pay.pos,h.cz,h.q.hL,wax1,f5,j9,h.q.hi,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j2]
    ·linarith only[wax0,j2]
   ·rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8,g2⟩|⟨j2,j8,f5,f8,g2⟩
    ·rcases h.cash67 with q5|⟨q5,q7⟩
     ·linarith only[j2,q5]
     ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[j8,cm,high.eq,ie,bone,g0x0,h.bi,lm,q7,high.w2,h.q.he.1,av,h.cz,wax1,h.q.hX,f0,j5,h.q.hv.1,wax0]
       ·linarith only[wax0,q1]
      ·linarith only[wax0,q4]
    ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
       ·rcases step53 p (373) with q2|q2
        ·linarith only[f8,h.q.hv.1,h.q.hv.2,j8,q2,high.eq,g0x0,h.q.he.2,q1,wax0]
        ·linarith only[av,f5,q1,h.q.ha,high.eq,h.q.hc,h.bi,hg,q2,h.q.hv.2,j2,h.q.hv.1,h.cz,wax1,h.q.hX,j9,f0,bzero,wax0]
       ·linarith only[f8,high.eq,h.q.hi,f5,ie,g0x0,h.bi,j8,cm,j2,ut,h.cz,wax1,h.q.hX,j9,q1,f0,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q5]
    ·rcases h.vCases with q5|⟨q5,q7,j9,f7,f9,g6⟩
     ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[q1,wax0]
       ·linarith only[f8,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,j8,q5,j2,ut,h.cz,wax1,h.q.hX,f0,high.eq,j5,bzero,wax0]
       ·linarith only[wax0,q1]
      ·linarith only[wax0,q4]
     ·linarith only[h.q.hi,f5,high.w2,h.q.he.2,q5,q7]
    ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[f8,h.q.hv.1,cm,high.eq,lm,j8,g0x0,h.bi,h.q.he.1,j2,ut,h.cz,wax1,h.q.hX,j9,ie,f0,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q5]
    ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[q4,wax0]
      ·linarith only[f8,h.q.he.1,h.q.hv.1,j8,high.eq,g0x0,h.bi,cm,lm,j2,ut,h.cz,wax1,h.q.hX,j9,ie,f0,bzero,wax0]
      ·linarith only[wax0,q4]
     ·linarith only[wax0,q5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8,g2⟩|⟨j2,j8,f5,f8,g2⟩
     ·rcases h.cash67 with q5|⟨q5,q7⟩
      ·linarith only[j2,q5]
      ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[j8,cm,high.eq,ie,bone,g0x0,h.bi,lm,q7,high.w2,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,j7,j0,h.q.hv.1,wax0]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f8,high.eq,h.q.hv.1,j8,lm,h.q.he.1,g0x0,h.bi,cm,j2,ut,h.cz,h.q.hL,h.q.hX,q7,high.w2,j7,bzero,wax0]
     ·rcases h.vCases with q5|⟨q5,q7,j9,f7,f9,g6⟩
      ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[q1,wax0]
        ·linarith only[f8,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,j8,q5,j2,ut,h.cz,h.q.hL,h.q.hX,j7,high.eq,j0,bzero,wax0]
      ·linarith only[h.q.hi,f5,high.w2,h.q.he.2,q5,q7]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f8,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,j8,cm,j2,ut,h.cz,h.q.hL,h.q.hX,q7,ie,j7,bzero,wax0]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[q4,wax0]
       ·linarith only[f8,h.q.hv.1,cm,j8,h.q.he.1,g0x0,h.bi,high.eq,lm,j2,ut,h.cz,h.q.hL,h.q.hX,q7,ie,j7,bzero,wax0]
    ·rcases h.mains60 high with ⟨j2,j8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8⟩|⟨j2,j8,f5,f8,g2⟩|⟨j2,j8,f5,f8,g2⟩
     ·rcases h.cash67 with q5|⟨q5,q7⟩
      ·linarith only[j2,q5]
      ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[j8,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,bone,q7,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,j7,j0,h.q.hv.1,ge8]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f8,high.eq,high.w2,j8,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,j2,ut,h.cz,h.q.hL,h.q.hX,q7,j7,bzero,ge8]
     ·rcases h.vCases with q5|⟨q5,q7,j9,f7,f9,g6⟩
      ·rcases extra with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·rcases extraJ with ⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5,j6⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5,_⟩|⟨q1,j0⟩
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[q1,ge8]
        ·linarith only[f8,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,j8,q5,j2,ut,h.cz,h.q.hL,h.q.hX,j7,high.eq,j0,bzero,ge8]
      ·linarith only[high.w2,f5,h.q.hi,h.q.he.2,q5,q7]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f8,lm,h.q.he.1,high.eq,j8,g0x0,h.bi,h.q.hv.1,cm,j2,ut,h.cz,h.q.hL,h.q.hX,q7,ie,j7,bzero,ge8]
     ·rcases extra with ⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0⟩|⟨q4,j7⟩|⟨q4,j7,f0,f6⟩|⟨q4,j7,f0⟩|⟨q4,j7,f0,_⟩|⟨q4,j7⟩
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[q4,ge8]
       ·linarith only[f8,h.q.hv.1,cm,j8,h.q.he.1,g0x0,h.bi,high.eq,lm,j2,ut,h.cz,h.q.hL,h.q.hX,q7,ie,j7,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j2|⟨j2,j8⟩|j2
   ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.hi,j2,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,h.cz,j8,h.q.hX,y2,y3,bzero,j2]
   ·rcases h.mains60 high with ⟨q5,q7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7⟩|⟨q5,q7,j9,f7,f9⟩|⟨q5,q7,j9,f7,f9⟩
    ·linarith only[q7,g0x1,h.q.hv.1,h.pay.floor,h.q.he.1,lm,high.w2,h.bi,ie,g0x0,bone,av,h.cz,h.q.hL,h.q.hX,y2,y3,high.eq,j2]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
     ·rcases step53 r (170) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,q1,lm,q7,g0x0,high.eq,h.q.ha]
      ·linarith only[f7,high.eq,q1,g0x1,ie,g0x0,j9,h.bi,high.w2,q5,ut,h.cz,h.q.hL,h.q.hX,y2,q4,y3,bzero,j2]
     ·linarith only[f7,q7,h.q.hi,g0x1,q4,j9,h.bi,g0x0,high.eq,q5,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,j2]
    ·rcases h.vCases with q4|⟨q4,j7,f0,f6,g3,g7⟩
     ·linarith only[f7,g0x1,g0x0,h.q.ha,lm,h.bi,h.q.he.2,q7,q4,q5,ut,h.cz,h.q.hL,h.q.hX,y2,high.eq,y3,bzero,j2]
     ·linarith only[q4,j9,h.q.hi,h.q.he.2,high.w2,j7]
    ·linarith only[f7,lm,h.q.hv.1,high.eq,q7,g0x0,h.bi,g0x1,ie,h.q.he.1,q5,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,j2]
    ·linarith only[f7,g0x1,h.q.he.1,q7,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,q5,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j2|⟨j2,j8,f5⟩|j2
   ·linarith only[h.q.hv.1,g0x1,la,j2,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,q5,h.so,h.cz,j8,f5,y2,y3,bzero,j2]
    ·linarith only[q5,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.bi,bone,h.so,un,h.pay.pos,h.cz,j8,f5,y2,y3,h.q.hv.1,g0x0]
   ·linarith only[j2,g0x0,h.q.he.2,lm,ie,high.eq,h.pay.floor,h.bi,h.q.hv.1,cm,high.w2,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.bi,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
