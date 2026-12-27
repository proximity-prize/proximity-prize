import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLedger65_s6_joint_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_joint_01:MixRules62 .skip 16 ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q8,j6,f3⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ezr,erz,q7,q8,j6,f3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,re,un,ut,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,re,un,ut,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,re,un,ut,erz,q7,q8]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q7,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kwz,q8,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8,j6⟩|⟨q7,q8,j6⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,cm,hg,ie,gr,her,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,cm,ie,ef,gr,her,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,uv,cm,gr,her,hw,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,uv,cm,gr,her,hw,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hk,lmu,xmu,q1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.b0,h.so,h.cz,re,un,ut,cm,hk,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
  ·have extra:=mainY q1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 k (8) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,q1,wax0,wax1,q0,q3]
     ·rcases h.vCases with q2|⟨q2,f0,f7,f4,f8,f5⟩
      ·rcases step53 r (14) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,wax0,q3,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,q1,wax0,wax1,q3,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax1,q2,f0,f5]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 r (12) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (6) with q2|q2
      ·rcases step53 w (19) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,hg,high.eq,wax0,wax1,wax2,wax3,q2,q4]
       ·rcases step53 i (0) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,q2,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,q1,wax0,wax1,wax2,wax3,q3,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ie,q1,wax0,wax1,wax2,wax3,q2]
   ·rcases step53 r (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
     ·rcases step53 w (21) with q2|q2
      ·rcases step53 i (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q3,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,un,ut,q1,wax0,wax1,wax2,q0,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q3,q2]
     ·rcases step53 k (10) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,q1,wax0,wax1,wax2,q3,q2]
      ·rcases h.vCases with q4|⟨q4,f9,g3,g4,g5,g0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,q1,wax0,wax1,wax2,q3,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,q1,wax0,wax1,wax2,q3,q4,f9,g0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,av,lm,high.eq,high.w2,q1,wax0,y7,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 k (17) with q4|q4
        ·rcases step53 r (10) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,high.eq,q1,wax0,y7,q0,j1,q2,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,high.eq,q1,eq7,y7,q0,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,q1,wax0,y7,q0,q6,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,wax0,q0,q6,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,high.eq,q1,eq7,y7,q0,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax0,y7,q0,q5,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0]
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q6,q2,q5]
         ·rcases step53 r (12) with j0|j0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax0,y7,q0,q5,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax0,y7,q0,q5,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0]
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q6,q2,q5]
         ·rcases step53 r (12) with j0|j0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax0,y7,q0,q5,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,q1,wax0,y7,q0,j5,j7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,lm,la,high.w2,q1,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j5,j8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,ie,la,high.eq,q1,j2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,lm,la,q1,j2,y,q0,j5,j8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,q1,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,cm,lm,la,high.w2,j2,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_joint_01
section ProofsLedger65_s6_big_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_big_01:MixRules62 .skip 16 ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q8,j6,f3⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ezr,erz,q7,q8,j6,f3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q7,q8]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q7,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kwz,q8,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8,j6⟩|⟨q7,q8,j6⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,gr,her,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,gr,her,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,gr,her,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
    ·rcases nu with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q0,q3]
    ·have vr:=hv q0
     rcases nu with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hg,hk,wax0,wax1,wax2,wax3,q0,j5,j7,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hg,hk,wax0,wax1,wax2,wax3,q0,j7,q3]
   ·rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,yn,hk,q1,wax0,wax1,wax2,q0,q3]
     ·rcases step53 i (0) with q2|q2
      ·rcases step53 k (0) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,q3,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,yn,hk,q1,wax0,wax1,wax2,q0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,re,un,ut,yn,hs,q1,wax0,wax1,wax2,q0,q2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,hk,q1,wax0,wax1,wax2,q0,j7,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu,xmu,q1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,yn,cm,hk,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
  ·have extra:=mainY q1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 w (19) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,q1,wax0,wax1,wax2,wax3,q0,q3]
   ·rcases step53 r (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 w (21) with q3|q3
     ·rcases step53 i (0) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q2,q4]
       ·rcases h.vCases with q5|⟨q5,g1,g6,g7,g8,g2⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q3,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,wax1,wax2,q4,q5,g1,g2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q0,q3,q2]
     ·rcases step53 k (9) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,q3,q2]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,wax0,q3,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,wax0,wax1,wax2,q3,q4]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,yn,lm,high.eq,q1,wax0,y7,q0,q3]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,q1,wax0,y7,q0,j1,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,eq7,y7,q0,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,wax0,q0,q6,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,eq7,y7,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,q1,wax0,y7,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,q1,wax0,y7,q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,q1,wax0,y7,q0,j5,j7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,ay,lm,high.eq,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
   ·rcases hb2 q1 with q3|⟨q3,q6⟩|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,la,high.eq,q1,j2,y,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,la,high.eq,q1,j2,y,q3,q6]
    ·rcases step53 r (21) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,un,ut,yn,lm,high.w2,q1,j2,y,q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,ay,high.eq,high.w5,q1,j2,y,q0,q3,q4]
   ·rcases hb2 q1 with q3|⟨q3,q6⟩|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,high.eq,q1,j2,y,q0,j5,j7,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,high.eq,q1,j2,y,q0,j5,j7,q3,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,q1,j2,y,q0,j5,j7,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
   ·rcases hb3 q1 with q3|⟨q3,q6,j1⟩|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,la,high.eq,q1,j2,y,q3]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,j2,y,q0,q3,q6,j1,q2,q4]
      ·rcases step53 k (32) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,q1,j2,y,q3,q6,j1,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,un,ut,ya,high.eq,q1,j2,y,q0,q3,q6,j1,q4,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,un,ut,yn,lm,high.eq,q1,j2,y,q0,q3]
   ·rcases hb3 q1 with q3|⟨q3,q6,j1⟩|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,high.eq,q1,j2,y,q0,j5,j7,q3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,q1,j2,y,q0,j5,j7,q3,q6,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,q1,j2,y,q0,j5,j7,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,lm,la,high.eq,high.w2,j2,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_big_01
section ProofsEarlySkip70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPrice70at138:MixRules62 .skip 16 ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q8,j6,f3⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ezr,erz,q7,q8,j6,f3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kwz,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8,j6⟩|⟨q7,q8,j6⟩|⟨q7,q8⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,cm,hg,q7,q8,q0]
  ·rcases h.far1 hg more q7 with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,hg,ie,gr,her,q7,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,q7,q8,q0]
  ·rcases id hp with q0|⟨q0,j5⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,ie,ef,gr,her,q7,j6,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,j6,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hs,hX,lmu,xmu,q1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hr,h.b0,h.bi,h.so,h.cz,un,ut,cm,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
  ·have extra:=mainY q1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q3|⟨q3,q6,j1,j3,j9,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,q1,wax0,wax1,q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q6,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hw,high.eq,q1,q3,q6,q2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,ie,q1,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.highCash64 high with ⟨q3,q6⟩|q3|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,ie,high.eq,q1,wax0,wax1,wax2,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.bi,h.cz,un,ut,ie,high.eq,q1,wax0,wax1,wax2,q0,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q6,q2]
      ·rcases step53 r (12) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,q6,q4]
       ·rcases h.vCases with q5|⟨q5,g1,g6,g7,g8,g2⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,q1,wax0,wax1,wax2,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,g1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q0,j1]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,q1,wax0,y7,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q1,wax0,y7,q0,q6,j1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q1,wax0,y7,q0,q6,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,wax0,q0,q6,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,hg,high.eq,eq7,y7,q0,j1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q6,q2,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.w5,q1,eq7,y7,q0,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,high.w5,q1,wax0,y7,q0,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.w5,q1,wax0,y7,q0,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q6,q2,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.w5,q1,eq7,y7,q0,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,high.w5,q1,wax0,y7,q0,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,q1,wax0,y7,q0,j5,j7]
    ·rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,q1,wax1,ge8,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,high.w2,q1,wax1,ge8,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q1,wax1,ge8,q0,q6,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q1,wax1,ge8,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax1,ge8,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q1,wax1,ge8,q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,q1,wax1,ge8,q0,j5,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,high.eq,high.w2,q1,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j5,j8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,high.eq,q1,j2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,lm,high.w2,q1,j2,y,q0,j5,j8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,q1,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,lm,la,high.eq,high.w2,j2,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlySkip70
section ProofsLedger65_s6_range_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_range_01:MixRules62 .skip 16 ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q8,j6,f3⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,yn,ezr,q7,q8,j6,f3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,yn,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,yn,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,yn,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hK,h.cz,un,ut,yn,kz,kwz,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8,j6⟩|⟨q7,q8,j6⟩|⟨q7,q8⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hg,ie,q7,q8,q0]
  ·rcases h.far1 hg more q7 with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,hg,ie,gr,her,q7,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,q7,q8,q0]
  ·rcases hp with q0|⟨q0,j5⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ie,ef,gr,her,q7,j6,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,j6,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,yn,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hs,hL,lmu,xmu,q1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hK,h.b0,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
  ·have extra:=mainY q1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases step53 r (15) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,ie,hw,q1,wax0,wax1,wax2,q0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 k (8) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,q1,wax0,wax1,q0,q3]
     ·rcases h.vCases with q2|⟨q2,f0,f7,f4,f8,f5⟩
      ·rcases step53 r (14) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,wax0,q3,q4]
       ·rcases splitGap53 h.q.hp (by decide) (7) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,un,ut,yn,q1,wax0,wax1,q3,q2,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,wax0,wax1,q2,q5]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,f0,f4,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hw,high.eq,q1,q2,f0,q4]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 r (12) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q0,q3]
     ·rcases h.vCases with q2|⟨q2,f0,f7,f4,f8,f5⟩
      ·rcases splitGap53 h.q.hp (by decide) (6) with q4|q4
       ·rcases step53 w (19) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,un,ut,yn,q1,wax0,wax1,wax2,wax3,q3,q2,q4,q5]
        ·rcases step53 i (0) with j0|j0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,q4,q5,j0]
         ·rcases step53 k (8) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q3,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.cz,un,ut,yn,q1,wax0,wax1,wax2,wax3,q3,q2,q4,j0,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,wax0,wax1,wax2,wax3,q2,q4]
      ·rcases splitGap53 h.q.hp (by decide) (6) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,f0,f4,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,wax1,wax2,wax3,q2,f0,f5,q4]
   ·rcases step53 r (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
     ·rcases h.vCases with q2|⟨q2,f0,f7,f4,f8,f5⟩
      ·rcases step53 w (21) with q4|q4
       ·rcases step53 i (0) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q3,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q0,q3,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q3,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q3,f0,f4]
     ·rcases step53 k (10) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,q1,wax0,wax1,wax2,q3,q2]
      ·rcases h.vCases with q4|⟨q4,f9,g3,g4,g5,g0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q3,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,wax1,wax2,q3,q4,f9,g0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,av,yn,ie,lm,high.eq,high.w2,q1,wax0,y7,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,yn,cm,high.eq,q1,wax0,y7,q0,j1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,q1,wax0,y7,q0,q6,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,wax0,q0,q6,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,eq7,y7,q0,j1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 r (11) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q5]
         ·rcases step53 k (17) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,wax0,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,q9,j4]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,q0,q6,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 r (11) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q5]
         ·rcases step53 k (17) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,wax0,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,q9,j4]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,q0,q6,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,q1,wax0,y7,q0,j5,j7]
    ·rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,av,yn,ie,lm,high.eq,high.w2,q1,wax1,ge8,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,high.w2,q1,wax1,ge8,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,q1,wax1,ge8,q0,q6,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,q1,wax1,ge8,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q1,wax1,ge8,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q1,wax1,ge8,q0,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,q1,wax1,ge8,q0,j5,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,ie,lm,high.w2,q1,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j5,j8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,ie,high.eq,q1,j2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,ie,lm,high.w2,q1,j2,y,j5,j8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.cz,un,ut,ay,ie,lm,high.eq,high.w2,high.w5,q1,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,ie,lm,high.w2,j2,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_range_01
section ProofsLedger65_s6_high_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_high_01:MixRules62 .skip 16 ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q8,j6,f3⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ezr,q7,q8,j6,f3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,q7,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.b0,h.cz,un,ut,uv,yn,kz,kwz,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q8⟩|⟨q7,q8⟩|⟨q7,q8,j6⟩|⟨q7,q8,j6⟩|⟨q7,q8⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,q7,q8,q0]
  ·rcases h.far1 hg more q7 with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,q7,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,q7,q8,q0]
  ·rcases hp with q0|⟨q0,j5⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q0]
   ·rcases hf with q3|q3
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,q7,j6,j5,q3]
    ·rcases h.vCases with q2|⟨q2,f0,f7,f4,f8,f5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,cm,hg,ef,gr,q7,j6,j5,q2]
     ·rcases step53 r (17) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,q0,q3,f0,f4,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,cm,ie,q7,j6,j5,q3,q2,f0,f5,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,j6,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,q7,j6]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,q7,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,hL,hX,xmu,q1,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
  ·have extra:=mainY q1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases step53 r (15) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,ie,hw,q1,wax0,wax1,wax2,q0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q3|⟨q3,q6,j1,j3,j9,f6⟩
     ·rcases step53 k (8) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,q1,wax0,wax1,q0,q2]
      ·rcases step53 r (14) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,wax0,q2,q4]
       ·rcases splitGap53 h.q.hp (by decide) (7) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,yn,q1,wax0,wax1,q3,q2,q4,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,wax0,wax1,q3,q5]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q6,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,hw,high.eq,q1,q3,q6,q2]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q3|⟨q3,q6,j1,j3,j9,f6⟩
     ·rcases step53 r (12) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (6) with q4|q4
       ·rcases step53 w (19) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.cz,un,ut,yn,q1,wax0,wax1,wax2,wax3,q3,q2,q4,q5]
        ·rcases step53 i (0) with j0|j0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,q4,q5,j0]
         ·rcases step53 k (8) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q2,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.cz,un,ut,yn,q1,wax0,wax1,wax2,wax3,q3,q2,q4,j0,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,q1,wax0,wax1,wax2,wax3,q3,q4]
     ·rcases splitGap53 h.q.hp (by decide) (6) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q6,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,wax1,wax2,wax3,q3,q6,f6,q2]
   ·rcases step53 r (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q3|⟨q3,q6,j1,j3,j9,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·rcases step53 w (21) with q4|q4
       ·rcases step53 i (0) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q2,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.b0,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q0,q3,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q2,q4]
      ·rcases step53 k (10) with q4|q4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,q1,wax0,wax1,wax2,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,q1,wax0,wax1,wax2,q3,q2,q4]
     ·rcases step53 r (12) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,q6,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,wax1,wax2,q3,q6,f6,q2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,av,yn,ie,lm,high.eq,high.w2,q1,wax0,y7,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,cm,high.eq,q1,wax0,y7,q0,j1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,q1,wax0,y7,q0,q6,q2]
      ·rcases step53 k (17) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,wax0,q0,q6,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,eq7,y7,q0,j1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 r (11) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q5]
         ·rcases step53 k (17) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,wax0,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,q9,j4]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,q0,q6,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q6,q2]
       ·rcases step53 p (231) with q4|q4
        ·rcases step53 w (22) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,j3,q2,q4,q5]
         ·rcases step53 r (12) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q5,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,q2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q9,j4]
          ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,j0,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,q9]
        ·rcases step53 r (11) with q5|q5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q5]
         ·rcases step53 k (17) with j0|j0
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,wax0,j0,q9]
           ·rcases splitGap53 h.q.hp (by decide) (5) with j4|j4
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q5,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,q1,wax0,y7,q0,j1,q9,j4]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,q0,q6,j0]
     ·rcases h.mains60 high with ⟨q3,q6⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3⟩|⟨q3,q6,j1,j3,j9⟩|⟨q3,q6,j1,j3,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f1,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,j5,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,q1,wax0,y7,q0,j5,j7,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,j5,j1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j5,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,j5,q6]
    ·rcases h.vCases with q0|⟨q0,j5,j8,f2,f1,j7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,lm,high.eq,high.w2,q1,wax1,ge8,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,q1,wax1,ge8,q0,j5,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ie,lm,la,high.eq,high.w2,q1,j2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j5,j8⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,la,high.eq,q1,j2,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ie,lm,la,high.w2,q1,j2,y,q0,j5,j8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,q1,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,lm,high.eq,high.w2,j2,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_high_01
