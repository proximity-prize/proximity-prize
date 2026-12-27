import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsEarlyJoint70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPrice70at111b0:MixRules62 .aux 16 ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q6,j0,j9,o2⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
  ·rcases compatibleZero67x0 (mix) q6 (by decide) with ⟨q1,q7,j1,y1⟩|⟨q1,q7,j1,y1,o1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ut,ezr,erz,q6,j0,j9,o2,y1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,ezr,erz,q6,j0,j9,o2,y1,o1]
  ·rcases compatibleZero67x1 (mix) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,un,ut,yn,ezr,erz,q6,j0,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.oddLimit,un,ut,yn,ezr,erz,q6,j0,q7,j1]
  ·obtain ⟨q1,q7⟩:=compatibleZero67x2 (mix) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,q6,j0,q7]
  ·obtain ⟨q1,q7⟩:=compatibleZero67x3 (mix) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,q6,j0,q7]
  ·rcases compatibleZero67x4 (mix) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q6,q0]
    ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,uk,ez,kz,q6,j0,q7,j1,q0,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·rcases h.vCases with q8|⟨q8,j8,t4,t5,t6,t1⟩
       ·rcases step53 w (0) with j3|j3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j0,q1,q7,j1,q0,q8,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pole.1,ut,ay,ez,j0,q7,j1,q0,q4,q3,q8,j3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,kz,q6,j0,q7,j1,q0,q8,t1,ve]
      ·rcases step53 w (0) with q8|q8
       ·rcases h.vCases with j3|⟨j3,y8,o6,o7,o8,o4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j0,q1,q7,j1,q0,q8,j3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,q3,y8]
       ·rcases step53 k (0) with j3|j3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q8,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q8,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q4,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,q6,j0,q7,j1,q4,q9]
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q6,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ez,j0,q1,q7,j1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kwz,j0,q1,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,j9⟩|⟨q6,j0,j9⟩|⟨q6,j0⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j0,q7,q0]
    ·rcases step53 k (6) with q2|q2
     ·rcases step53 i (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,j0,q7,q0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,q6,j0,q7,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q6,j0,q7,q0,q2]
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j0,q1,j1,q0]
    ·rcases step53 k (6) with q2|q2
     ·rcases step53 i (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q1,q0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,q6,j0,j1,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q6,j0,j1,q0,q2]
  ·rcases h.far1 hg more q6 with q1|q1
   ·obtain ⟨q0,j6,j7⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
    rcases hf with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,q6,j0,q1,j7,q2]
    ·rcases step53 w (14) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,q6,j0,q1,j7,q2,q3]
     ·rcases h.bucket hg with q8|⟨q8,j8⟩|⟨q8,j8⟩|⟨q8,j8⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,q6,j0,q1,j7,q3,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,q1,j7,q2,q8,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,q1,j7,q2,q8,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,q1,j7,q2,q8,j8]
   ·rcases h.bucket hg with q0|⟨q0,j6⟩|⟨q0,j6⟩|⟨q0,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,q6,j0,q1,j6,q9]
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,q6,j0,q0,j6,q9]
    ·rcases hf with q2|q2
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,q6,j0,q0,j6,q2,y3]
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,q0,j6,q2,y3]
  ·rcases compatibleFar67x2 (costs53 mix hp) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,q6,j9,q7,j1,q0]
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,un,ut,cm,ef,her,q6,j9,q7,j1,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,j9,q1,q7,j1,q0,q2,q4,o0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,j9,q1,q7]
  ·obtain ⟨q1,q7⟩:=compatibleFar67x3 (costs53 mix hp) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,q6,j9,q7]
  ·obtain ⟨q1,q7⟩:=compatibleFar67x4 (costs53 mix hp) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,q6,j0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn2 q5
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,hX,wax1,q1,q2,q4]
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax0,wax1,q0,q4]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,q1,q2,q4]
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,q1,q2,q4]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0,j2]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,q1,q2,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,q1,q2,j2]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·rcases step53 w (5) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,hg,hk,wax1,wax2,wax3,q1,q2,j2,q3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,q3,q8]
      ·rcases step53 w (4) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ie,hk,q5,wax1,wax2,wax3,j2,q3,q8]
       ·rcases h.vCases with j3|⟨j3,y8,o6,o7,o8,o4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,q5,wax1,wax2,wax3,j2,q3,j3]
        ·have vr:=hv j3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,q5,wax1,wax2,wax3,j2,q8,j3,o4]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,wax2,q1,q9]
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,wax2,q1,q9]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu,xmu,wax2,q0,q9]
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      rcases h.vCases with q3|⟨q3,y5,y3,o3,o9,y9⟩
      ·rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,q5,wax0,wax1,wax2,q1,q9,q3,q8]
       ·rcases nearDiv53 nuq with j3|⟨j3,y8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,q5,wax0,wax1,wax2,q0,q9,q3,j3]
        ·rcases step53 w (0) with j4|j4
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,hk,q5,wax0,wax1,wax2,q9,q3,j4]
         ·rcases step53 i (0) with j5|j5
          ·rcases step53 k (0) with y0|y0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,j4,j5,y0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,hk,q5,wax0,wax1,wax2,q9,q3,j4,y0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,q5,wax0,wax1,wax2,q9,q3,j5]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,q5,wax0,wax1,wax2,q1,q9,q3,y9,q8]
       ·rcases nearDiv53 nuq with j3|⟨j3,y8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,q5,wax0,wax1,wax2,q0,q9,q3,y9,j3]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,j4]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,q5,wax0,wax1,wax2,q9,q3,y9,j4]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hs,hX,lmu2,xmu2,q5,y2,y,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hk,lmu2,xmu2,q5,y2,y,q1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu,xmu,q5,y2,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·rcases h.vCases with q3|⟨q3,y5,y3,o3,o9,y9⟩
      ·rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,q5,y2,y,q1,q0,q4,q3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,xmu2,q5,y2,y,q0,q4,q3,q8,j8]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,q5,y2,y,q1,q0,q4,q3,y9,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,q5,y2,y,q0,q4,q3,y9,vr,q8,j8]
     ·rcases h.vCases with q3|⟨q3,y5,y3,o3,o9,y9⟩
      ·rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,q1,q0,q2,q4,q3,q8]
       ·rcases nearDiv53 nuq with j3|⟨j3,y8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,xmu2,y2,y,q0,q2,q4,q3,q8,j8,j3]
        ·rcases step53 w (0) with j4|j4
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,hk,xmu,y2,y,q2,q4,q3,q8,j8,y8,j4]
         ·rcases step53 i (0) with j5|j5
          ·rcases step53 k (0) with y0|y0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,j4,j5,y0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,un,ut,hk,xmu,y2,y,q2,q4,q3,q8,j8,y8,j4,y0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,xmu,y2,y,q2,q4,q3,q8,j8,y8,j5]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,q1,q0,q2,q4,q3,y9,q8]
       ·rcases nearDiv53 nuq with j3|⟨j3,y8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,q0,q2,q4,q3,y9,q8,j8,j3]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,j4]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu,y2,y,q2,q4,q3,y9,q8,j8,y8,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,xmu2,y2,y,q1,q0,q4]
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
  rcases h.bucket hg with q5|⟨q5,y4⟩|⟨q5,y4⟩|⟨q5,y4⟩
  ·have extra:=mainY q5
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hw,q5,wax0,wax1,wax2,j1,q0]
   ·obtain ⟨q1,q7⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q7,q0]
   ·obtain ⟨q1,q7,j1,y1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,y1]
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases step53 w (21) with q2|q2
     ·rcases step53 i (0) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (5) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q3,q8]
       ·rcases h.vCases with j3|⟨j3,y8,o6,o7,o8,o4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,q5,wax0,wax1,wax2,j1,q2,q8,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,q5,wax0,wax1,wax2,j1,q8,j3,y8,o4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,q5,wax0,wax1,wax2,j1,q0,q2,q3]
     ·rcases h.highCash64 high with ⟨q3,y5⟩|q3|⟨q3,y5,y3,o3⟩|⟨q3,y5,y3,o3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,av,ie,high.eq,q5,wax0,wax1,wax2,j1,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,q5,wax0,q2,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,y5,y3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,q5,wax0,wax1,wax2,j1,q2,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,j1,q2,y3]
   ·obtain ⟨q1,q7,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q0|⟨q0,j6,j7,t2,t3,t0⟩
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q2]
     ·rcases step53 k (13) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q9,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax1,wax2,j1,q0,q3]
     ·rcases step53 k (13) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q5,wax0,q0,q4,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax1,wax2,j1,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,q5,wax0,wax1,wax2,j1,q0,j6,t0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q1,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,q5,wax0,y7,q7]
    ·obtain ⟨q1,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,q5,wax1,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,q5,y4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,q5,y4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,q5,y4,y,y2]
theorem earlyPrice70at111b2:MixRules62 .aux 16 ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q6,j0,j9,o2⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
  ·rcases compatibleZero67x0 (mix) q6 (by decide) with ⟨q1,q7,j1,y1⟩|⟨q1,q7,j1,y1,o1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kwz,j0,o2,y1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ezr,kwz,j0,o2,y1,o1]
  ·rcases compatibleZero67x1 (mix) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q6,j0,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,un,ut,ezr,erz,hz.hw,q6,j0,q7,j1]
  ·obtain ⟨q1,q7⟩:=compatibleZero67x2 (mix) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,q6,j0,q7]
  ·obtain ⟨q1,q7⟩:=compatibleZero67x3 (mix) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,erz,q6,j0,q7]
  ·rcases compatibleZero67x4 (mix) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q6,q0]
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,j0,j1,q0,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,q6,j0,j1,q0,q2,o0,ve]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,un,ut,kz,kwz,q6,j0,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,kz,kwz,j0,q1,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,j9⟩|⟨q6,j0,j9⟩|⟨q6,j0⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j0,q7,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,q6,j0,q7,q0]
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j0,q1,j1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,q6,j0,j1,q0]
  ·rcases h.far1 hg more q6 with q1|q1
   ·obtain ⟨q0,j6,j7⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
    rcases hf with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,q6,j0,j7,q2]
    ·rcases step53 w (14) with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,q6,j0,j7,q2,q3]
     ·rcases h.bucket hg with q8|⟨q8,j8⟩|⟨q8,j8⟩|⟨q8,j8⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,q6,j0,j7,q3,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,j7,q2,q8,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,j7,q2,q8,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,j7,q2,q8,j8]
   ·rcases h.bucket hg with q0|⟨q0,j6⟩|⟨q0,j6⟩|⟨q0,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,q6,j0,q1,j6,q9]
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,q6,j0,q0,j6,q9]
    ·rcases hf with q2|q2
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,q6,j0,q0,j6,q2,y3]
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,q6,j0,q0,j6,q2,y3]
  ·rcases compatibleFar67x2 (costs53 mix hp) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,q6,j9,q7,j1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,ef,her,q6,j9,q7,j1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j9,q1,q7]
  ·obtain ⟨q1,q7⟩:=compatibleFar67x3 (costs53 mix hp) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q6,j9,q7]
  ·obtain ⟨q1,q7⟩:=compatibleFar67x4 (costs53 mix hp) q6 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q6,j0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn2 q5
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,wax1,q1,q2,q4]
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,q0,q4]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax1,q1,q2,q4]
     ·obtain ⟨q2,q4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax1,q1,q2,q4]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,q0,j2]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax3,q1,q2,j2]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,q1,q2,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,q1,q2,j2]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,q0,j2]
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
      ·rcases step53 w (5) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,wax1,wax3,q1,q2,j2,q3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,q3,q8]
      ·rcases step53 w (4) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,q5,wax1,wax3,j2,q3,q8]
       ·rcases h.vCases with j3|⟨j3,y8,o6,o7,o8,o4⟩
        ·rcases step53 k (2) with j4|j4
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,q5,wax1,wax3,j2,q3,j4]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,q5,wax1,wax3,j2,q3,j3,j4]
        ·have vr:=hv j3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,q5,wax1,wax3,j2,q8,j3,o4]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,q5,wax2,q1,q9]
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,q5,wax2,q1,q9]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu,q5,wax2,q0,q9]
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,q5,wax0,wax2,q9]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hk,hL,lmu2,q5,y2,y,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu2,q5,y2,y,q1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,cm,hk,lmu,q5,y2,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu2,q5,y2,y,q1,q0,q4]
     ·rcases h.vCases with q3|⟨q3,y5,y3,o3,o9,y9⟩
      ·rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,y2,y,q1,q0,q2,q4,q3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y2,y,q0,q2,q4,q3,q8,j8]
      ·have vr:=hv q3
       rcases nearDiv53 nuq2 with q8|⟨q8,j8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,y2,y,q1,q0,q2,q4,q3,y9,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y2,y,q0,q2,q4,q3,y9,vr,q8,j8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,y2,y,q1,q0,q4]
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
  rcases h.bucket hg with q5|⟨q5,y4⟩|⟨q5,y4⟩|⟨q5,y4⟩
  ·have extra:=mainY q5
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2,j1]
   ·obtain ⟨q1,q7⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q7]
   ·obtain ⟨q1,q7,j1,y1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax3,y1]
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q0,q2]
     ·rcases step53 r (10) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q3]
      ·rcases step53 k (9) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q3,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,q5,wax2,q1,j1,q2,q3,q8]
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·rcases h.highCash64 high with ⟨q3,y5⟩|q3|⟨q3,y5,y3,o3⟩|⟨q3,y5,y3,o3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,av,high.eq,q5,wax0,wax2,j1,q0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,q5,wax0,wax2,j1,q0,q2,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,y5,q8]
       ·rcases step53 r (12) with j3|j3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,y5,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,q5,wax0,wax2,j1,q2,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax2,j1,q0,q2,y3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q5,wax0,wax2,j1,q0,q2,q4,o0]
   ·obtain ⟨q1,q7,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q0|⟨q0,j6,j7,t2,t3,t0⟩
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q2]
     ·rcases step53 k (13) with q3|q3
      ·rcases step53 r (10) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q4,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax1,wax2,j1,q0,q4,q9,q3,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax1,wax2,j1,q0,q9,q3]
     ·rcases step53 k (13) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q5,wax0,q0,q4,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q5,wax0,wax1,wax2,j1,q0,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,j1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q5,wax0,wax1,wax2,j1,q0,j6,t0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q1,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,q5,wax0,y7,q7]
    ·obtain ⟨q1,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,q5,wax1,ge8,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,q5,y4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,q5,y4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,q5,y4,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlyJoint70
section ProofsLedger65_s4_high_01
namespace ProximityPrize.SubmissionBinaryLower
namespace _F288_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fS:=m 4 (a (s v3 v4) v7)
def fT:=a (a (a (a (a (a (a (a (m 100004 (s v0 v1)) (m 164626 v1)) (m (-258036) v2)) (m 58625 v3)) (m 70402 (s v4 v5))) (m (-129016) v6)) (m (-41375) (s v7 v5))) (m 4 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 11102 v11)
def fU:=m 2 (k 16)
def fV:=m 3 (k 16)
def fW:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def fX:=s v3 v4
def fY:=m 4 (a (s v2 v3) v5)
def fZ:=m 4 (k 16)
def g0:=m (-2) (k 16)
def g1:=a (s (m 4 v2) (m 3 v0)) v1
def g2:=s (a (m 3 v6) v2) (m 2 v0)
def g3:=s v4 v6
def g4:=s v0 v1
def g5:=m 2 v17
def g6:=a z0 z1
def g7:=m 5 (k 16)
def g8:=m 4 (a fX v5)
def g9:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def bu:=T (a (a (a (a (a (a fT (m 143526 v10)) (m 4 v12)) (m 3129 v13)) (m 499 v14)) (m 610 v15)) (m 2694 v16)) z0
def h:=L z0 v11
def M:=L z0 v6
def o:=L z0 v0
def d0:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L z0 v1
def c:=L z0 v12
def g:=L z0 v5
def d:=L (m 2 v5) v10
def f:=L z0 (s v8 v9)
def cc:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cf:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dA:=E (a fX v7) z0
def J:=L z0 v13
def bn:=L z0 v14
def dF:=L z0 v15
def eG:=L z0 v16
def dd:=L (k 16) v12
def bc:=L (m 0 (k 16)) v16
def l:=L (n (k 16)) v13
def i:=L g0 v14
def b6:=L z0 v2
def bO:=E fS (k 16)
def bh:=L (m (-4) (k 16)) v15
def bs:=L (m (-3) (k 16)) v16
def fz:=E (m 4 (a g4 v2)) fU
def cY:=L z0 v4
def cZ:=E fS fU
def bo:=L (m (-8) (k 16)) v15
def w:=L (m (-6) (k 16)) v16
def eg:=L fV fS
def bt:=L (m (-12) (k 16)) v15
def eh:=L (a (a v4 v0) v1) z1
def ei:=L z0 (a (a v2 v5) v0)
def fA:=L fY (n (k 16))
def fB:=L fX (m 2 z1)
def q:=L g1 (s (m 2 v3) v7)
def dq:=L (a (a v6 v0) v2) z1
def dr:=L (m 2 v2) (a v3 v0)
def ej:=L fS (n (k 16))
def ds:=L (m 3 fS) v15
def bx:=L (n (k 16)) v14
def bz:=L g0 v16
def fC:=L (m 2 (a z1 z1)) g3
def V:=L v6 z1
def fD:=L z0 (a (a v3 v7) v0)
def fE:=L fY g0
def fF:=L fX (m 2 (k 3))
def fG:=L fS g0
def dt:=L (a (m (-6) (k 16)) (m 1 fS)) v16
def fH:=L (m 2 (a (k 3) z1)) g3
def e:=T (a (a (a (a (a (a (a (a fT (m 158043 v6)) (m 143526 v10)) (m (-35663) v17)) (m 4 v12)) (m 3129 v13)) (m 499 v14)) (m 610 v15)) (m 2694 v16)) z0
def fI:=L (n v0) v3
def b0:=L (a v2 v5) z1
def b1:=L (s v17 (k 16)) v11
def N:=L (k 16) v17
def j:=L (a v0 v2) v6
def d1:=L (a (m (-12) (k 16)) (m 3 fS)) v15
def ci:=L (s g5 v0) v4
def bd:=L z0 v8
def b7:=L (a v2 (m 3 v5)) v8
def du:=L fS z0
def cj:=L (a g5 v8) (a v7 v4)
def fJ:=L fU v0
def fK:=E v0 (k 16)
def cr:=L v17 v4
def cs:=L fU v17
def ek:=E v11 v17
def d2:=E v17 fV
def d3:=L g5 (m 3 v11)
def el:=L fZ v17
def dv:=L fZ v11
def ct:=L (s (m 3 fS) (m 15 (k 16))) v15
def fL:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fM:=L fU fS
def D:=L v2 z0
def dw:=L (k 16) v4
def fN:=L (a (m 2 v4) v3) (a v2 v1)
def em:=E v3 z1
def en:=L (k 4) (s (m 2 v0) v2)
def fO:=L v1 (k 17)
def W:=L z0 v10
def ck:=E v2 z1
def cl:=E v8 z1
def cm:=L v5 z0
def fP:=L (a (k 17) z1) v4
def fQ:=L fS fZ
def dx:=L (a (k 16) v6) v4
def dy:=L v7 v4
def fR:=L g7 fS
def bv:=L (m 7 (k 16)) fS
def b4:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def d4:=L (m (-5) (k 16)) v15
def bU:=L (m 4 (s (s (a v8 g5) v7) v4)) v18
def d5:=L v18 (k 16)
def cd:=L (m (-4) (k 16)) v16
def ce:=L fU v13
def d6:=L (k 16) v14
def eo:=L fZ v13
def ep:=L fV v14
def dz:=L (m 6 (k 16)) v16
def bV:=L (s (m 4 v17) (m 2 (a v4 v0))) v18
def d7:=L fU v15
def d8:=L v18 fU
def co:=L (m 9 (k 16)) v15
def d9:=L v18 fV
def cA:=L (s v18 (k 16)) v13
def da:=L (s v18 fU) v14
def dB:=L (s (m 4 v17) (m 2 (a v4 v0))) v19
def cB:=L (m 2 v2) v4
def t:=E v17 (k 16)
def er:=L (s v19 (k 16)) v13
def dC:=L (s v19 fU) v14
def dD:=L (m 4 (s (s (a v8 g5) v7) v4)) v19
def bg:=L (a v0 v2) z1
def cC:=L (a g0 (m 2 v18)) v16
def cD:=L (a (m (-3) (k 16)) (m 3 v19)) v15
def cE:=L g1 (s (m 2 v3) v5)
def cF:=L (k 16) v7
def dE:=L (a v4 z1) v5
def cG:=E v5 (s (a (m 2 v7) v6) v4)
def es:=E g8 (m 0 (k 16))
def et:=E g8 (m 1 (k 16))
def eu:=E g8 fU
def ev:=L v4 (k 15)
def ew:=L (a v4 z1) v7
def ey:=L (m (-9) (k 16)) v15
def ez:=L (a (k 15) z1) v4
def eA:=E (m 4 (a g4 v2)) fV
def eB:=E (m 4 (a g4 v2)) g7
def cH:=L v5 z1
def cI:=L z0 v7
def cJ:=L g1 (s (m 2 v3) v6)
def cg:=L (k 16) v8
def cK:=E v6 (s (a (m 2 v8) v7) v4)
def eC:=E (m 4 (a fX v6)) fV
def eD:=L (s v4 v5) (m 2 (k 6))
def b5:=L v8 (a z1 (s v8 v9))
def r:=E v7 (s (a g5 v8) v4)
def db:=E fS fV
def dc:=L (m (-6) (k 16)) v15
def cp:=L (m 2 (a (k 6) z1)) g3
def eE:=L v3 (k 8)
def eF:=L z0 v3
def dG:=E v2 (s (a (m 2 v4) v3) v1)
def eH:=L (a (k 8) z1) v0
def eI:=L v1 (k 14)
def eJ:=L (a (k 8) z1) v3
def eK:=L (a (k 14) z1) v4
def eL:=L g3 (m 2 (k 7))
def eM:=L (m 2 (a (k 7) z1)) g3
def dH:=L v2 z1
def dI:=L (k 16) v5
def dJ:=E v3 (s (a (m 2 v5) v4) v1)
def eN:=E (m 4 (a g4 v3)) fV
def dK:=E v4 z1
def dL:=L (k 4) (s (m 2 v0) v3)
def eO:=L (s v1 v2) (m 2 (k 7))
def cq:=L (a v0 v1) v3
def eP:=L (a v2 z1) v4
def cL:=E v4 (s (a (m 2 v6) v5) v2)
def dM:=E v6 (k 16)
def cM:=E v1 z1
def cN:=E v5 z1
def eQ:=L (m 2 (a (k 7) z1)) (s v2 v3)
def dN:=E (m 4 (a fX v6)) fZ
def de:=L (s v4 v5) (m 2 (k 5))
def eR:=L (a v0 v2) v5
def eS:=L (m 2 (a (k 5) z1)) (s v4 v5)
def eT:=L v4 (k 12)
def cO:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def df:=E fS fZ
def bL:=L (m (-3) (k 16)) v15
def cP:=L (a (k 12) z1) v4
def dg:=L g3 (m 2 (k 6))
def eU:=E (m 4 (a g4 v3)) fZ
def eV:=L (s v1 v2) (m 2 (k 6))
def eW:=E g8 g7
def eX:=L v4 (k 10)
def eY:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def dO:=E (m 4 (a fX v6)) g7
def dP:=L v0 z0
def cQ:=L (m 0 (k 16)) v15
def cR:=E fS g7
def dh:=L (a (k 10) z1) v4
def di:=L g3 (m 2 (k 5))
def eZ:=L v7 (k 21)
def f0:=L g6 v0
def f1:=L (a (k 21) z1) v6
def bW:=L (m 2 (a (k 5) z1)) g3
def f2:=L v3 (k 10)
def f3:=L (a (k 10) z1) v3
def f4:=L v1 (k 12)
def bM:=G (m 2 (s (m 3 v4) g5)) (a (m 3 (s v8 v0)) v6)
def bN:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bw:=E fS (m 6 (k 16))
def dQ:=L (k 2) v10
def cS:=L (a v0 v1) z1
def dj:=L (k 16) v6
def dR:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def f5:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def f6:=L v2 (k 10)
def dS:=L g2 fW
def dT:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def dU:=L v4 z1
def cT:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def cU:=E v5 (s (a (m 2 v7) v6) v3)
def cV:=E v7 (k 16)
def dk:=E fY (m 6 (k 16))
def dV:=L v1 z0
def dW:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def dX:=L v2 (k 13)
def dY:=L fW g2
def dZ:=L (a (k 13) z1) v3
def f7:=L v5 (a z1 (s v5 v6))
def e0:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def e1:=E v4 (s (a (m 2 v7) v5) v2)
def e2:=L g9 z0
def f8:=L (s v5 v6) (m 2 z0)
def e3:=L (s v6 v7) v6
def cW:=L (a v0 v1) v4
def e4:=E v5 (s (a (m 2 v8) v6) v3)
def e5:=L (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 35 v4)) (k 25)) (m 21 v0)) v9
def e6:=L (m 2 g6) (s v6 v7)
def f9:=L v9 (k 71)
def e7:=L v5 (k 22)
def e8:=L (a (k 22) z1) v4
def fa:=L v2 (k 12)
def fb:=L v3 z0
def dl:=L v3 z1
def fc:=L (s v5 v6) v5
def fd:=L (m 2 g6) (s v5 v6)
def e9:=L (s v2 v3) (m 2 (k 5))
def fe:=L v0 (k 12)
def ff:=L g6 v1
def fg:=L (m 2 (a (k 5) z1)) g4
def ch:=L (m 5 v7) (a (a (s (a (m 4 v17) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cX:=L g2 z1
def fh:=L (s v4 v5) v4
def fi:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def fj:=L (m 2 g6) (s v4 v5)
def fk:=L v2 (k 11)
def ea:=L v4 z0
def fl:=L v1 z1
def fm:=L (a (k 11) z1) v0
def fo:=L g4 (m 2 (k 5))
def dm:=L g6 v6
def eb:=L fW z0
def fp:=L (k 2) v0
def dn:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def fq:=L g9 (s (a (m 3 v3) v1) (m 2 v0))
def dp:=L (m 7 (k 16)) fY
def ec:=L v2 (k 17)
def ed:=E fS (m 7 (k 16))
def ee:=L (a (k 17) z1) v3
def fr:=L v9 (k 231)
def fs:=L (m 2 g6) (s v8 v9)
def ft:=L (a (k 22) z1) v7
def fu:=L (a (k 11) z1) v4
def ef:=L (m 8 (k 16)) fS
def fv:=E v17 fU
def fw:=L fS (m 15 (k 16))
def fx:=E fS (m 16 (k 16))
def fy:=L (m 17 (k 16)) fS
def x:Int:=44408
def y:Int:=10776
def z:Int:=12516
def A:Int:=1996
def B:Int:=2440
def I:Int:=400000
def U:Int:=258488
def b2:Int:=187081
def b3:Int:=574136
def b8:Int:=222040
def b9:Int:=12200
def ba:Int:=53880
def bb:Int:=9980
def be:Int:=32328
def bf:Int:=62580
def bi:Int:=1722408
def bj:Int:=37548
def bk:Int:=5988
def bl:Int:=7320
def bm:Int:=748324
def bp:Int:=175875
def bq:Int:=24125
def br:Int:=516066
def bA:=-58625
def bB:Int:=116108
def bC:Int:=116140
def bD:Int:=133224
def bE:Int:=16164
def bF:Int:=167704
def bG:Int:=18774
def bH:Int:=2870680
def bI:Int:=66612
def bJ:Int:=861204
def bK:Int:=916108
def bP:Int:=58070
def bQ:Int:=58625
def bR:Int:=7404792
def bS:Int:=748044
def bT:Int:=748244
def bX:Int:=1032132
def bY:Int:=1032144
def bZ:Int:=1175464
def ca:Int:=400016
def cb:Int:=563607
def cn:Int:=632264
def cu:Int:=1292440
def cv:Int:=1878690
def cw:Int:=1922276
def cx:Int:=2313356
def cy:Int:=2580330
def cz:Int:=3844552
@[reducible] def c0:List FQ.C:=[p [fJ,fK] [1,1],p [dP,fp] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fe,ff,fg] [1,1,1],p [fl,fm,fo] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [dw,fz,fN,em,en,fO] [12,1,6,-6,2,10],p [eF,dw,dG,eA,eH,eI] [4,8,-4,1,4,8],p [dw,dG,eB,em,en,f4] [12,-6,1,-6,2,10]]
@[reducible] def c3:List FQ.C:=[p [b,eh,ei,fA,fB] [4,4,4,1,4],p [b,eh,ei,fE,fF] [4,4,4,1,4],p [dH,dI,dJ,eN,dK,dL,eO] [10,12,-6,1,-6,2,10],p [dH,dI,dJ,eU,dK,dL,eV] [10,12,-6,1,-6,2,10],p [dl,o,dn,cM,cN,fq] [2,1,1,-3,1,1],p [cq,dn,cM,cN,e2] [1,1,-5,1,1]]
@[reducible] def c4:List FQ.C:=[p [o,cq,eP,cL,dM,cM,cN,eQ] [2,2,1,1,2,-2,1,2],p [cH,b6,bg,b,cJ,dO,de,f1] [4,14,6,2,2,1,4,6],p [b,cS,g,dj,dR,cL,f5,f6] [3,3,5,6,1,-1,1,9],p [b,cq,dR,cL,dM,e8,fa,fb] [3,3,1,3,2,3,3,2],p [b,cS,fh,dj,cq,fi,fj,fk] [3,2,3,4,1,1,3,6],p [dl,cS,dj,cL,dn,cM,cN,e9] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [b6,bg,M,b,cE,cF,dE,cG,es] [14,6,1,2,2,2,5,-1,1],p [b6,bg,M,b,cE,cF,dE,cG,et] [14,6,1,2,2,2,5,-1,1],p [b6,bg,M,b,cE,cF,cG,eu,ev] [14,6,6,2,2,12,-6,1,10],p [b6,bg,M,b,cE,cF,cG,eW,eX] [14,6,6,2,2,12,-6,1,10],p [dU,cT,cU,cV,dk,dV,dW,dX] [14,4,12,8,-3,6,6,12],p [b,f7,cq,e0,e1,e2,f8] [3,1,3,1,2,2,1],p [dl,b,cS,fc,e0,e1,fd,e8,e9] [3,3,3,1,1,2,1,2,4],p [b,cW,cT,cU,cV,dk,dX,ea] [12,12,4,12,8,-3,12,8],p [dU,cT,cU,cV,dp,dV,dW,ec] [14,4,12,8,3,6,6,12],p [b,cW,cT,cU,cV,dp,ec,ea] [12,12,4,12,8,3,12,8]]
@[reducible] def c6:List FQ.C:=[p [cH,b6,bg,cI,b,cJ,cg,cK,eC,eD] [10,14,6,6,2,2,12,-6,1,10],p [cH,b6,bg,cI,b,cJ,cg,cK,dN,de] [10,14,6,6,2,2,12,-6,1,10],p [b6,cI,b,cJ,cg,eR,cK,dN,eS,eT] [14,6,2,2,12,6,-6,1,6,16],p [cH,b6,cI,b,cg,eY,cK,dO,de,dP] [8,8,4,4,12,2,-6,1,10,8]]
@[reducible] def c7:List FQ.C:=[p [cY,b,e3,cg,cW,e4,dk,e5,e6,f9,e7] [19,21,45,80,21,-40,-10,1,45,1,100],p [cY,b,e3,cg,cW,e4,dp,e5,e6,fr,e7] [19,21,45,80,21,-40,10,1,45,1,100]]
@[reducible] def c8:List FQ.C:=[p [bu,h,M,o,d0,b,c,g,d,f,cc,cf,dA,J,bn,dF,eG] [5,55510,10,20,9,323110,20,1580453,717670,20,145144,499946,-293089,15645,2495,3050,13470],p [bu,h,M,o,d0,b,g,d,f,cc,cf,dA,J,bn,dF,dd,bc] [5,55510,10,20,9,323110,1580453,717670,20,145144,499946,-293089,15645,2495,3050,20,13470],p [bu,h,l,i,M,o,b6,b,c,g,d,f,cc,cf,bO,bh,bs] [4,x,z,A,44,16,72,U,16,1264348,b3,16,bB,I,bA,B,y],p [bu,h,l,i,M,o,b6,b,g,d,f,cc,cf,bO,bh,dd,bc] [4,x,z,A,44,16,72,U,1264348,b3,16,bB,I,bA,B,16,y],p [bu,h,l,i,M,o,cY,b,c,g,d,f,cc,cf,cZ,bo,w] [4,x,z,A,8,16,36,U,16,1264276,b3,16,116072,I,bA,B,y],p [bu,h,l,i,M,o,cY,b,c,g,d,f,cc,cf,eg,bt,w] [4,x,z,A,8,16,36,U,16,1264276,b3,16,116072,I,bQ,B,y],p [bu,h,l,o,b,q,c,g,d,f,dq,dr,ej,ds,bx,bz,fC] [3,33306,9387,258026,235819,41953,12,774099,430602,12,258014,174141,15053,1830,1497,8082,129034],p [bu,h,l,i,V,o,b,g,d,f,dq,dr,fD,ej,ds,dd,bc] [2,22204,6258,998,141960,58026,129244,br,287068,8,116072,200000,58054,31541,1220,8,5388],p [bu,h,l,i,o,b,q,c,g,d,f,dq,dr,ds,fG,dt,fH] [3,33306,9387,1497,258026,235819,41953,12,774099,430602,12,258014,174141,1830,6971,8082,129034]]
@[reducible] def c9:List FQ.C:=[p [e,l,i,V,fI,b,q,c,g,d,b0,f,b1,N,j,d1,dt,ci] [1,3129,499,23275,30163,87901,23279,4,370651,143534,112618,4,11102,80051,52302,610,2694,52306],p [e,l,i,V,bd,b,q,c,g,d,b7,f,b1,N,j,du,d1,dt,cj] [20,bf,bb,bF,280,2208548,bK,80,bR,bH,bS,80,b8,1005428,bT,74449,b9,ba,bm],p [e,l,i,V,b,q,c,g,d,b0,f,b1,N,j,du,d1,w,ci] [12,bj,bk,399952,bZ,I,48,cz,bi,748156,48,bD,1201916,748276,2165,bl,be,bm],p [e,l,i,V,bd,b,q,c,g,d,b7,f,b1,N,j,du,d1,w,cj] [20,bf,bb,bF,280,2208548,bK,80,bR,bH,bS,80,b8,1005428,bT,128329,b9,ba,bm],p [e,l,V,b,q,c,g,d,b0,f,b1,N,j,bO,bt,bn,w,ci] [12,bj,399952,bZ,I,48,cz,bi,748156,48,bD,1201916,748276,bq,bl,bk,be,bm],p [e,l,V,b6,b,q,c,g,d,b7,f,b1,N,j,bO,bt,bn,w,cj] [20,bf,bF,280,2208548,bK,80,7405632,bH,bm,80,b8,1005428,bT,164929,b9,bb,ba,bm],p [e,l,i,o,b,q,c,g,d,b0,f,j,cr,bO,bt,cs,ek,w] [12,bj,bk,348372,bZ,I,48,4244504,bi,1148108,48,348324,bm,bq,bl,453592,-133224,be],p [e,l,i,o,b,q,c,g,d,b0,f,j,cr,bO,bt,d2,d3,w] [12,bj,bk,348372,bZ,I,48,4244504,bi,1148108,48,348324,bm,bq,bl,-409184,x,be],p [e,l,i,V,b,q,c,g,d,b0,f,j,bO,bt,el,dv,ci,w] [12,bj,bk,399952,bZ,I,48,cz,bi,748156,48,748276,bq,bl,1068692,bD,bm,be],p [e,l,i,V,bd,b,q,c,g,d,b7,f,j,bO,bt,el,dv,cj,w] [20,bf,bb,bF,280,2208548,bK,80,bR,bH,bS,80,bT,164929,b9,783388,b8,bm,ba],p [e,i,V,b,q,c,g,d,b0,f,b1,N,j,ct,cZ,J,w,ci] [12,bk,399952,bZ,I,48,cz,bi,748156,48,bD,1201916,748276,bl,2165,bj,be,bm],p [e,i,M,o,b,c,g,d,f,b1,N,fL,cr,fM,ct,J,w,D] [4,A,216108,16,358488,16,bX,b3,16,x,117864,100000,216108,15945,B,z,y,632144],p [e,i,o,b,q,c,W,f,b1,j,ct,cZ,J,w,cj,ck,cl,cm,fP] [6,2994,100503,612293,224561,24,bJ,24,bI,174162,3660,13363,bG,bE,73683,475810,-73683,174210,251357],p [e,l,i,V,b,q,c,g,d,b0,f,b1,N,j,fQ,ct,w,ci] [12,bj,bk,399952,bZ,I,48,cz,bi,748156,48,bD,1201916,748276,2165,bl,be,bm],p [e,l,i,o,b,c,g,d,b0,b7,f,b1,j,dx,dy,ct,eg,w,cj] [4,z,A,533988,U,16,2028548,b3,849050,49122,16,x,133972,17864,449122,B,65945,y,49122],p [e,l,i,o,b,c,g,d,b0,f,b1,j,cr,dx,dy,fR,bh,w] [4,z,A,533988,U,16,1930304,b3,898172,16,x,133972,98244,17864,I,bQ,B,y],p [e,l,i,o,b,c,g,d,b0,f,b1,j,cr,dx,dy,bv,bt,w] [4,z,A,533988,U,16,1930304,b3,898172,16,x,133972,98244,17864,I,bQ,B,y],p [e,h,o,d0,b,q,c,g,d,f,j,b4,cB,t,eo,ep,co,dz] [6,bI,174186,17427,528753,141021,24,1548198,bJ,24,174162,bq,356735,213978,bG,2994,3660,bE],p [e,h,i,bg,b,q,c,g,d,f,j,ew,t,cZ,J,ey,w,ez] [28,310856,13972,683612,3241576,1432160,112,7224924,4018952,112,812756,1496480,998564,305705,87612,17080,75432,2244916],p [e,h,l,i,b6,b,q,c,g,d,b5,j,r,t,db,dc,cd,cp,eE] [2,22204,6258,998,390382,287310,158066,8,br,287068,8,274190,8,71342,-18831,1220,5388,216136,274206],p [e,h,l,i,o,b,c,g,d,f,t,db,dc,cd,D,eJ,eK,eL] [4,x,z,A,ca,U,16,bX,b3,16,142652,41375,B,y,bY,I,232216,bB],p [e,h,l,i,M,o,b,q,c,g,d,b5,r,t,db,dc,cd,D,eM] [4,x,z,A,365576,32,391816,133328,16,bX,b3,16,16,142684,8039,B,y,498832,249468],p [e,h,b,q,c,g,d,f,cO,r,t,df,J,bx,bL,bz,D,cP,dg] [4,x,391832,133328,16,bX,b3,16,8,-8,142636,8043,z,A,B,y,498800,365544,116116],p [e,h,M,o,b,q,c,g,d,b5,r,t,df,J,bx,bL,bz,D,cp] [4,x,365576,32,391816,133328,16,bX,b3,16,16,142684,8039,z,A,B,y,498832,249468],p [e,h,o,b,c,W,f,j,r,t,df,J,bx,bL,bz,ck,cl,cm,cp] [4,x,1432232,U,16,b3,16,1032216,I,942652,bA,z,A,B,y,-72,I,bC,bK],p [e,h,l,b,c,g,d,f,t,bn,cQ,cR,bc,dh,D,di,eZ,f0] [4,x,z,U,16,bX,b3,16,142652,A,B,bA,y,632216,bY,bB,I,ca],p [e,h,l,b6,b,q,c,g,d,b5,j,r,t,cR,bn,cQ,bc,bW,f2] [2,22204,6258,390382,287310,158066,8,br,287068,8,274190,8,71342,-18831,998,1220,5388,216136,274206],p [e,h,l,M,o,b,c,g,d,f,t,cR,bn,cQ,bc,D,bW,f3] [4,x,z,232216,ca,U,16,bX,b3,16,142652,41375,A,B,y,bY,bB,I],p [e,h,l,o,b,c,W,f,j,r,t,cR,bn,cQ,bc,ck,cl,cm,cP] [4,x,z,516124,U,16,b3,16,bB,I,942652,bA,A,B,y,916036,I,bC,bK],p [e,h,i,M,b,c,b7,f,j,bM,r,bN,t,bw,J,bh,D,bs,dQ] [12,bD,bk,cn,775464,48,bC,48,116092,400032,1083956,116044,995740,-175875,bj,bl,2400024,be,bi],p [e,h,i,bd,b,c,W,d,f,r,t,bw,J,bh,D,bs,dS,di,dh] [4,x,A,16,U,16,br,bP,16,199992,542636,bA,z,B,832136,y,200008,516124,832208],p [e,h,i,M,o,b,c,W,d,b5,r,t,bw,J,bh,D,bs,dT,bW] [4,x,A,232248,ca,U,16,br,bP,16,200008,542668,bA,z,B,bY,y,199992,316132]]
@[reducible] def c10:List FQ.C:=[p [e,h,i,o,bd,b,c,W,d,f,N,r,bw,J,bh,D,bs,dY,dZ] [16,177632,7984,2064496,bB,1033952,64,2064264,232280,64,126040,-348324,310635,50064,9760,4360792,43104,232216,2180540],p [e,h,i,b,c,W,d,b5,r,ch,t,bw,J,bh,D,bs,cX,cP,dg] [20,b8,bb,cu,80,cy,290350,80,80,399984,cx,-293125,bf,b9,5160640,ba,80,2361432,1380748],p [e,h,i,M,o,b,c,W,d,b5,r,ch,t,bw,J,bh,D,bs,cp] [20,b8,bb,2361192,160,cu,80,cy,290350,80,80,399984,cx,-293125,bf,b9,5160720,ba,980684],p [e,h,i,b,c,W,d,b5,r,ch,t,bw,J,bh,D,bs,cX,dm,bW] [20,b8,bb,cu,80,cy,290350,80,80,399984,cx,-293125,bf,b9,5160640,ba,80,2361432,980684],p [e,h,i,M,o,b,c,W,d,b5,N,r,bw,J,bh,D,bs,eb,dZ] [4,x,A,232248,ca,U,16,br,bP,16,89596,-116124,99441,z,B,bY,y,bC,cn],p [e,h,i,o,b,c,W,f,j,r,t,bw,J,bh,ck,cl,cm,bs,bW] [4,x,A,1432232,U,16,b3,16,1032216,I,942652,bA,z,B,-72,I,bC,y,bK],p [e,h,l,i,M,b,c,b7,f,j,bM,r,bN,t,bv,bo,D,w,dQ] [12,bD,bj,bk,cn,775464,48,bC,48,116092,400032,1083956,116044,995740,bp,bl,2400024,be,bi],p [e,h,l,i,bd,b,c,W,d,f,r,t,bv,bo,D,w,dS,di,dh] [4,x,z,A,16,U,16,br,bP,16,199992,542636,bQ,B,832136,y,200008,516124,832208],p [e,h,l,i,M,o,b,c,W,d,b5,r,t,bv,bo,D,w,dT,bW] [4,x,z,A,232248,ca,U,16,br,bP,16,200008,542668,bQ,B,bY,y,199992,316132],p [e,h,l,i,o,bd,b,c,W,d,f,N,r,ed,bo,D,w,dY,ee] [16,177632,50064,7984,2064496,bB,1033952,64,2064264,232280,64,126040,-348324,310635,9760,4360792,43104,232216,2180540],p [e,h,l,i,bg,b,c,W,d,bM,r,t,bv,bo,D,w,fs,ft,dm] [4,x,z,A,116092,U,16,br,bP,172036,516108,486724,bQ,B,916052,y,16,bB,288144],p [e,h,l,i,b,c,W,d,b5,r,ch,t,bv,bo,D,w,cX,cP,dg] [20,b8,bf,bb,cu,80,cy,290350,80,80,399984,cx,293125,b9,5160640,ba,80,2361432,1380748],p [e,h,l,i,M,o,b,c,W,d,b5,r,ch,t,bv,bo,D,w,cp] [20,b8,bf,bb,2361192,160,cu,80,cy,290350,80,80,399984,cx,293125,b9,5160720,ba,980684],p [e,h,l,i,b,c,W,d,b5,bM,r,t,bv,bo,D,w,cX,fu,dm] [4,x,z,A,U,16,br,bP,16,133328,I,409340,bQ,B,1032128,y,16,bC,249484],p [e,h,l,i,M,o,b,c,W,d,b5,N,r,ed,bo,D,w,eb,ee] [4,x,z,A,232248,ca,U,16,br,bP,16,89596,-116124,99441,B,bY,y,bC,cn],p [e,h,l,i,o,b,c,W,f,j,r,t,bv,bo,ck,cl,cm,w,bW] [4,x,z,A,1432232,U,16,b3,16,1032216,I,942652,bQ,B,-72,I,bC,y,bK],p [e,h,l,i,M,o,b,c,g,d,f,bM,r,bN,t,bt,ef,D,w] [12,bD,bj,bk,632216,48,775464,48,3096396,bi,48,283892,851676,348324,995740,bl,bp,1703136,be],p [e,h,l,i,o,b,c,W,f,j,r,bN,t,bt,ef,ck,cl,cm,w] [12,bD,bj,bk,cn,775464,48,bi,48,348324,283892,bK,995740,bl,bp,-916324,283892,348420,be],p [e,l,i,o,b,q,c,g,d,f,j,bM,cO,r,bN,fv,ek,bL,bz] [18,56322,8982,244896,2009341,209105,72,4644594,2583612,72,881864,40858,318520,-195946,413071,-113226,-199836,10980,48492],p [e,l,i,V,b6,b,q,c,g,d,f,j,cO,r,d2,d3,bL,bz,fw] [60,187740,29940,503112,840,8870616,503352,240,15481980,8612040,240,4489704,2244972,-2244972,-2794244,b8,36600,161640,494787],p [e,o,b,q,c,g,d,f,j,bM,cO,bN,d2,d3,bL,bz,fx,J,bx] [96,2089896,9475494,1180542,384,24771168,13779264,384,4180752,348540,1045620,2921514,1318960,355264,58560,258624,-293919,300384,47904],p [e,l,i,o,b,c,g,d,b0,b5,j,r,bN,ch,d2,d3,bL,bz,fy] [12,bj,bk,cn,775464,48,3599292,bi,502896,48,632168,48,490342,141922,906924,x,bl,be,bp],p [e,l,i,o,b,q,c,g,d,b7,f,b1,j,bM,r,bN,dv,bL,bz] [18,56322,8982,244896,1690821,527625,72,5600154,2583612,318520,72,86610,563344,40858,-195946,413071,113226,10980,48492]]
@[reducible] def c11:List FQ.C:=[p [e,h,V,bd,b,q,c,g,d,b7,f,N,j,b4,J,bx,d4,bU,d5,cd] [20,b8,bF,280,cv,586250,80,bR,bH,bS,80,783388,bT,329858,bf,bb,b9,b2,b2,ba],p [e,h,V,b,q,c,g,d,b0,f,N,j,b4,J,bx,d5,d4,bV,cd] [6,bI,199976,cb,bp,24,cw,bJ,374078,24,534346,374138,bq,bG,2994,b2,3660,b2,bE],p [e,h,V,b,q,c,g,d,b0,f,N,j,b4,J,bx,d4,bV,d5,cd] [6,bI,199976,cb,bp,24,cw,bJ,374078,24,534346,374138,bq,bG,2994,3660,b2,b2,bE],p [e,h,V,bd,b,q,c,g,d,b7,f,N,j,b4,ce,bn,d7,bU,d8,bc] [20,b8,bF,280,cv,586250,80,bR,bH,bS,80,783388,bT,329858,bf,bb,b9,b2,b2,ba],p [e,h,V,b,q,c,g,d,b0,f,N,j,b4,d8,ce,bn,d7,bV,bc] [6,bI,199976,cb,bp,24,cw,bJ,374078,24,534346,374138,bq,b2,bG,2994,3660,b2,bE],p [e,h,V,b,q,c,g,d,b0,f,N,j,b4,ce,bn,d7,bV,d8,bc] [6,bI,199976,cb,bp,24,cw,bJ,374078,24,534346,374138,bq,bG,2994,3660,b2,b2,bE],p [e,h,V,bd,b,q,c,g,d,b7,f,N,j,b4,ce,d6,co,bU,d9,bc] [20,b8,bF,280,cv,586250,80,bR,bH,bS,80,783388,bT,329858,bf,bb,b9,b2,b2,ba],p [e,h,V,bd,b,q,c,g,d,b7,f,N,j,b4,d9,ce,d6,co,bU,bc] [20,b8,bF,280,cv,586250,80,bR,bH,bS,80,783388,bT,329858,b2,bf,bb,b9,b2,ba],p [e,h,V,b,q,c,g,d,b0,f,N,j,b4,ce,d6,co,bV,d9,bc] [6,bI,199976,cb,bp,24,cw,bJ,374078,24,534346,374138,bq,bG,2994,3660,b2,b2,bE],p [e,h,o,bd,d0,b,q,c,g,d,f,j,b4,cB,cA,da,t,co,bU,dz] [30,333060,435570,435360,63,2817909,879249,120,7740990,4306020,120,870810,265745,1145147,93870,14970,199170,18300,108840,80820]]
@[reducible] def c12:List FQ.C:=[p [e,bg,bd,b,q,c,g,d,b7,f,b1,j,b4,J,bx,cA,cs,cC,cD,bU,dD] [20,bF,280,cv,586250,80,bR,bH,bS,80,b8,580540,329858,19859,bb,42721,1005428,ba,b9,150481,36600],p [e,bg,b,q,c,g,d,b0,b7,f,b1,j,b4,cA,da,dC,cs,cC,cD,bU,dB] [14,141264,1315083,410375,56,5136004,2009476,59482,488020,56,155428,406378,218965,43806,2767,4219,751542,37716,8540,122005,29839],p [e,bg,b,q,c,g,d,b0,b7,f,b1,j,b4,cB,er,dC,cs,cC,cD,bV,dD] [6,21462,cb,bp,24,2005746,bJ,64572,130992,24,bI,174162,67789,91186,bG,2994,243930,bE,3660,be,32748],p [e,o,b,q,c,g,d,b0,f,b1,j,b4,cB,cA,da,cs,cC,cD,bV,dB] [6,44034,cb,bp,24,1634232,bJ,86034,24,bI,174162,bq,244010,bG,2994,112938,bE,3660,54096,10980]]
end _F288_0
private theorem _k0:FQ.allOk 1 _F288_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F288_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F288_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F288_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F288_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F288_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F288_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _F288_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 17 _F288_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 18 _F288_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 18 _F288_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 19 _F288_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 20 _F288_0.c12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_high_01:MixRules62 .psi 16 ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w1:=h.q.he.1;have w4:=h.q.hv.1;have w7:=h.q.hc;have w8:=h.q.hL;have w9:=h.q.hi;have m2:=h.q.hX;have m7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q6,j0,j9,o2⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
  ·rcases compatibleZero67x0 (mix) q6 (by decide) with ⟨q1,q7,j1,y1⟩|⟨q1,q7,j1,y1,o1⟩
   ·exact FQ.g17 _k8 0 w7 w1 w9 h.q.hs m7 h.cz un ut yn ezr erz q6 j0 j9 o2 y1
   ·exact FQ.g17 _k8 1 w7 w1 w9 h.q.hs m7 un ut yn ezr erz q6 j0 j9 o2 y1 o1
  ·rcases compatibleZero67x1 (mix) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·exact FQ.g17 _k8 2 w7 w8 m2 w1 w9 w4 m7 h.cz un ut yn ezr erz q6 j0 q7
   ·exact FQ.g17 _k8 3 w7 w8 m2 w1 w9 w4 m7 un ut yn ezr erz q6 j0 q7 j1
  ·obtain ⟨q1,q7⟩:=compatibleZero67x2 (mix) q6 (by decide)
   exact FQ.g17 _k8 4 w7 w8 m2 w1 w9 h.q.hr m7 h.cz un ut yn ezr erz q6 j0 q7
  ·obtain ⟨q1,q7⟩:=compatibleZero67x3 (mix) q6 (by decide)
   exact FQ.g17 _k8 5 w7 w8 m2 w1 w9 h.q.hr m7 h.cz un ut yn ezr erz q6 j0 q7
  ·rcases compatibleZero67x4 (mix) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact _P fun z=>FQ.f6 _k3 0 w4 ez kwz q6 q0
    ·exact FQ.g17 _k8 6 w7 w8 w9 m7 h.so h.cz un ut yn ez kz q6 j0 q7 j1 q0
   ·exact FQ.g17 _k8 7 w7 w8 m2 h.q.he.2 w9 m7 un ut yn ez kz kwz q6 j0 q7 j1
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·exact _P fun z=>FQ.f6 _k3 1 w4 ez kwz q1 q0
    ·exact FQ.g17 _k8 8 w7 w8 m2 w9 m7 h.so h.cz un ut yn ez kz j0 q1 q7 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.q.he.2;have w8:=h.q.hL;have w9:=h.q.hi;have m2:=h.q.hX;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0,j9⟩|⟨q6,j0,j9⟩|⟨q6,j0⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q6 (by decide) with ⟨q1,q7⟩|⟨q1,q7,j1⟩
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k9 0 w8 m2 w3 h.q.hK m7 m8 m5 un ut uv yn cm hg ie j0 q7 q0
    ·exact FQ.g18 _k9 1 w8 m2 w3 h.q.ha m7 m8 m5 un ut av yn cm hg ie q6 j0 q7 q0
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k9 2 w8 m2 w3 m7 m8 m5 un ut uv yn cm hg ie q6 j0 j1 q0
    ·exact FQ.g18 _k9 3 w8 m2 w3 h.q.ha m7 m8 m5 un ut av yn cm hg ie q6 j0 j1 q0
  ·rcases h.far1 hg more q6 with q1|q1
   ·obtain ⟨q0,j6,j7⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
    rcases hf with q2|q2
    ·exact FQ.g18 _k9 4 w8 w3 m7 m8 m5 un ut uv yn cm hg ie q6 j0 q1 j7 q2
    ·exact FQ.g18 _k9 5 w8 w3 h.q.hv.1 m7 m8 m5 un ut av yn cm hg ie q6 j0 q1 j7 q2
   ·rcases h.bucket hg with q0|⟨q0,j6⟩|⟨q0,j6⟩|⟨q0,j6⟩
    ·exact _P fun z=>FQ.f1 _k0 0 q1 q0
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     exact FQ.g18 _k9 6 w8 m2 w9 m7 m8 m5 un ut uv yn ie gr q6 j0 q1 j6 q9
    ·obtain ⟨q2,q4,q9⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
     exact FQ.g18 _k9 7 w8 m2 w9 m7 m8 m5 un ut uv yn ie gr q6 j0 q0 j6 q9
    ·rcases hf with q2|q2
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      exact FQ.g18 _k9 8 w8 m2 w3 m7 m8 m5 un ut uv yn ie q6 j0 q0 j6 q2 y3
     ·obtain ⟨q3,y5,y3⟩:=compatibleFar67x1 (costs53 mix hp) q6 (by decide)
      exact FQ.g18 _k9 9 w8 m2 w3 h.q.ha m7 m8 m5 un ut av yn ie q6 j0 q0 j6 q2 y3
  ·rcases compatibleFar67x2 (costs53 mix hp) q6 (by decide) with ⟨q1,q7,j1⟩|⟨q1,q7⟩
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k9 10 m2 w3 m7 m8 m5 un ut uv yn cm hg ie j9 q1 q7 j1 q0
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·exact FQ.g18 _k9 11 m2 h.q.he.1 w9 m7 m5 un ut yn cm hg ef gr q6 j9 q7 j1 q2
     ·rcases step53 r (17) with q3|q3
      ·exact _P fun z=>FQ.f5 _k2 0 hg q1 q0 q4 j2 q3
      ·exact FQ.g18 _k9 12 m2 w9 m7 m8 m5 h.pay.pole.1 yn cm ie j9 q1 q7 j1 q0 q2 q4 o0 q3
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k9 13 w8 m2 w3 m7 m8 m5 un ut uv yn cm hg ie j0 j9 q7 q0
    ·exact FQ.g18 _k9 14 w8 m2 w9 m7 m5 un ut uv av yn cm ie her hw j9 q1 q7 q0
  ·obtain ⟨q1,q7⟩:=compatibleFar67x3 (costs53 mix hp) q6 (by decide)
   exact FQ.g18 _k9 15 w8 m2 w9 m7 m5 un ut uv yn cm ie gr her hw q6 j9 q7
  ·obtain ⟨q1,q7⟩:=compatibleFar67x4 (costs53 mix hp) q6 (by decide)
   exact FQ.g18 _k9 16 w8 m2 w9 m7 m5 un ut uv yn cm ie gr her hw q6 j0 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.q.he.2;have w7:=h.q.hc;have w9:=h.q.hi;have m1:=h.q.ha;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn2 q5
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      exact FQ.g19 _k11 0 w7 w3 m1 m7 m8 m5 un ut av yn hg ie hs hL hX wax1 q1 q2 q4
     ·obtain ⟨q2,q4⟩:=eqn2
      exact FQ.g19 _k11 1 w7 w3 m7 m8 m5 un ut uv yn hg ie hs hL hX wax0 wax1 q0 q4
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4⟩:=eqn2
      exact FQ.g19 _k11 2 w7 w3 m7 m8 m5 un ut uv yn hg ie hs hL hX wax1 q1 q2 q4
     ·obtain ⟨q2,q4⟩:=eqn2
      exact FQ.g19 _k11 2 w7 w3 m7 m8 m5 un ut uv yn hg ie hs hL hX wax1 q1 q2 q4
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 3 w7 w3 m1 m7 m8 m5 un ut av yn hg ie hs wax1 wax2 wax3 q1 q2 j2
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 4 w7 w3 m7 m8 m5 un ut uv yn hg ie hs wax0 wax1 wax2 wax3 q0 j2
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 5 w7 w3 m7 m8 m5 un ut uv yn hg ie hs wax1 wax2 wax3 q1 q2 j2
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 5 w7 w3 m7 m8 m5 un ut uv yn hg ie hs wax1 wax2 wax3 q1 q2 j2
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 6 w7 w3 m1 m7 m8 m5 un ut av yn hg ie hs wax1 wax2 wax3 q1 q2 j2
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 6 w7 w3 m1 m7 m8 m5 un ut av yn hg ie hs wax1 wax2 wax3 q1 q2 j2
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 7 w7 w3 m1 m7 m8 m5 un ut av yn hg ie hs wax0 wax1 wax2 wax3 q0 j2
     ·obtain ⟨q2,q4,q9,j2⟩:=eqn2
      exact FQ.g19 _k11 8 w7 w3 m7 m8 m5 un ut uv yn hg ie hs wax1 wax2 wax3 q1 q2 j2
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      exact FQ.g19 _k11 9 w7 w9 m1 h.q.hs m7 m8 m5 un ut yn ie hs rv lmu2 xmu2 q5 wax2 q1 q9
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      exact FQ.g19 _k11 9 w7 w9 m1 h.q.hs m7 m8 m5 un ut yn ie hs rv lmu2 xmu2 q5 wax2 q1 q9
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      exact FQ.g19 _k11 9 w7 w9 m1 h.q.hs m7 m8 m5 un ut yn ie hs rv lmu xmu q5 wax2 q0 q9
     ·obtain ⟨q2,q4,q9⟩:=eqn2
      exact FQ.g18 _k9 17 w7 w9 h.q.hs m7 m8 m5 un ut yn ie hs rv q5 wax0 wax1 wax2 q9
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k12 0 h.q.hv.2 m1 m7 m8 m5 un ut av yn cm ie hs hL hX lmu2 q5 y2 y q1 q0
    ·exact FQ.g20 _k12 1 h.q.hv.2 m7 m8 m5 un ut uv av yn cm ie hs lmu2 xmu2 xmu q5 y2 y q1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k12 2 h.q.hv.2 m7 m8 m5 un ut uv av yn cm ie hs rv lmu xmu q5 y2 y q1 q0
    ·exact FQ.g20 _k12 3 w9 m7 m8 m5 un ut uv yn cm ie hs rv lmu2 xmu2 q5 y2 y q1 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w1:=h.q.he.1;have w3:=h.q.he.2;have w4:=h.q.hv.1;have w6:=h.q.hv.2;have w7:=h.q.hc;have w8:=h.q.hL;have w9:=h.q.hi;have m1:=h.q.ha;have m2:=h.q.hX;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,y4⟩|⟨q5,y4⟩|⟨q5,y4⟩
  ·have extra:=mainY q5
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 0 w4 w6 m1 m7 m8 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 1 w4 w6 m1 m7 m8 hg hw high.eq wax0
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with q0|q0
    ·exact _P fun z=>FQ.f8 _k5 2 w4 w6 m1 m7 m8 hg high.eq wax0 q0
    ·exact FQ.g18 _k9 18 w7 m2 w6 m7 m8 m5 un ut yn ie hw q5 wax0 wax1 wax2 j1 q0
   ·obtain ⟨q1,q7⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·exact _P fun z=>FQ.f9 _k6 0 w3 w4 w6 m1 m7 m8 hg high.eq wax0 q0
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·rcases step53 k (8) with q3|q3
      ·exact FQ.g18 _k9 19 w7 w8 m2 w4 m7 m8 m5 un ut ay ie high.eq q5 wax0 wax1 q7 q0 q3
      ·rcases step53 r (14) with q8|q8
       ·exact _P fun z=>FQ.f5 _k2 1 m1 hg high.eq wax0 q3 q8
       ·rcases splitGap53 h.q.hp (by decide) (7) with j3|j3
        ·exact FQ.g18 _k9 20 w7 w8 m2 w9 m7 m5 un ut yn q5 wax0 wax1 q7 q2 q3 q8 j3
        ·exact FQ.g18 _k9 21 w7 w8 m2 w1 w9 m7 m8 m5 un ut ay high.eq q5 wax0 wax1 q7 q2 j3
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·exact _P fun z=>FQ.f6 _k3 2 w3 hg high.eq wax0 q4 j2 q3
      ·exact _P fun z=>FQ.f7 _k4 0 w9 ie hw high.eq q5 q2 q4 q3
   ·obtain ⟨q1,q7,j1,y1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·exact _P fun z=>FQ.f9 _k6 1 w3 w4 w6 m1 m7 m8 hg high.eq wax0 q0
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·rcases step53 r (12) with q3|q3
      ·exact _P fun z=>FQ.f9 _k6 2 w4 m1 m7 m8 hg ie high.eq wax0 q0 q3
      ·rcases splitGap53 h.q.hp (by decide) (6) with q8|q8
       ·exact FQ.g18 _k9 22 w7 m7 m8 m5 un ut yn la high.eq q5 wax0 wax1 wax2 wax3 y1 q2 q3 q8
       ·exact FQ.g18 _k9 23 w7 w1 w9 m7 m8 m5 un ut ay high.eq q5 wax0 wax1 wax2 wax3 y1 q2 q8
     ·rcases splitGap53 h.q.hp (by decide) (6) with q3|q3
      ·exact _P fun z=>FQ.f6 _k3 3 w3 hg high.eq wax0 q4 j2 q3
      ·exact FQ.g18 _k9 24 w7 w9 m7 m5 t7 yn ie high.eq q5 wax0 wax1 wax2 wax3 y1 q2 q4 o0 q3
   ·obtain ⟨q1,q7,j1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with q0|q0
    ·exact _P fun z=>FQ.f8 _k5 3 w4 w6 m1 m7 m8 hg high.eq wax0 q0
    ·rcases h.vCases with q2|⟨q2,q4,q9,j2,y6,o0⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·rcases step53 w (21) with q8|q8
       ·rcases step53 i (0) with j3|j3
        ·exact _P fun z=>FQ.f9 _k6 3 w3 w4 m1 m7 hg la high.eq wax0 q3 j3
        ·exact FQ.g18 _k9 25 w7 w8 m7 m5 un ut yn q5 wax1 wax2 q1 j1 q0 q2 q3 q8 j3
       ·exact _P fun z=>FQ.f7 _k4 1 w3 w4 w6 m7 m8 wax0 q3 q8
      ·rcases step53 k (10) with q8|q8
       ·exact FQ.g18 _k9 26 w7 w8 w4 m7 m8 m5 un ut ay ie high.eq q5 wax0 wax1 wax2 j1 q3 q8
       ·exact FQ.g18 _k9 27 w7 w8 w1 w9 m7 m5 un ut yn q5 wax0 wax1 wax2 j1 q2 q3 q8
     ·rcases step53 r (12) with q3|q3
      ·exact _P fun z=>FQ.f5 _k2 2 hg high.eq wax0 q4 j2 q3
      ·exact FQ.g18 _k9 28 w7 w8 w9 m7 m5 t7 yn ie high.eq q5 wax0 wax1 wax2 j1 q2 q4 o0 q3
   ·rcases h.vCases with q1|⟨q1,q7,j1,y1,o1,o5⟩
    ·obtain ⟨q0,j6,j7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
     ·exact FQ.g18 _k9 29 w7 m2 w1 m7 m5 av yn ie lm high.eq high.w2 q5 wax0 wax1 wax2 q1 j7 q2
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·rcases step53 r (10) with q8|q8
       ·exact _P fun z=>FQ.f7 _k4 2 w4 w6 m1 hg lm high.eq q4 q8
       ·exact FQ.g18 _k9 30 w7 m2 m1 m7 m5 t7 ut yn high.eq q5 wax0 wax1 wax2 q1 j7 q9 q3 q8
      ·exact FQ.g18 _k9 31 w7 m2 w1 w9 m7 m5 t7 ut ay high.eq q5 wax0 wax1 wax2 q1 j7 q4 q3
     ·rcases step53 k (13) with q3|q3
      ·exact _P fun z=>FQ.f8 _k5 4 w3 lm high.eq q5 wax0 q1 q4 q3
      ·exact FQ.g18 _k10 0 w7 m2 w9 m1 m7 m5 t7 ut yn hg high.eq wax0 wax1 wax2 q1 j7 q9 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k5 5 w4 ay ie lm high.eq q4 q3
      ·rcases step53 p (71) with q8|q8
       ·rcases step53 w (22) with j3|j3
        ·exact _P fun z=>FQ.f10 _k7 0 w1 w4 ya hg ie high.eq wax0 j2 q3 q8 j3
        ·rcases step53 r (12) with j4|j4
         ·rcases step53 e (0) with j5|j5
          ·exact _P fun z=>FQ.f7 _k4 3 w4 ie lm high.eq q5 j3 j4 j5
          ·rcases splitGap53 h.q.hp (by decide) (5) with y0|y0
           ·exact _P fun z=>FQ.f8 _k5 6 w3 w4 w6 ya lm high.eq q3 j3 y0
           ·exact _P fun z=>FQ.f2 _k1 0 j4 j5 y0
         ·rcases splitGap53 h.q.hp (by decide) (6) with j5|j5
          ·exact FQ.g18 _k10 1 w7 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 q9 j4 j5
          ·exact FQ.g18 _k10 2 w7 m2 w1 w9 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 j5
       ·rcases step53 r (11) with j3|j3
        ·exact _P fun z=>FQ.f7 _k4 4 w4 w6 ya hg ie lm q3 j3
        ·rcases step53 k (13) with j4|j4
         ·rcases step53 e (0) with j5|j5
          ·exact _P fun z=>FQ.f8 _k5 7 w4 ie lm high.eq q5 wax0 j4 j5
          ·rcases splitGap53 h.q.hp (by decide) (5) with y0|y0
           ·exact _P fun z=>FQ.f2 _k1 1 w3 j3 y0
           ·exact FQ.g18 _k10 3 w7 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 q9 j5 y0
         ·exact FQ.g18 _k10 4 w7 m2 w1 w9 m7 m5 t7 ut ay hg high.eq wax0 wax1 wax2 q1 j7 q4 j4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k5 5 w4 ay ie lm high.eq q4 q3
      ·rcases step53 p (71) with q8|q8
       ·rcases step53 w (22) with j3|j3
        ·exact _P fun z=>FQ.f10 _k7 0 w1 w4 ya hg ie high.eq wax0 j2 q3 q8 j3
        ·rcases step53 r (12) with j4|j4
         ·rcases step53 e (0) with j5|j5
          ·exact _P fun z=>FQ.f7 _k4 3 w4 ie lm high.eq q5 j3 j4 j5
          ·rcases splitGap53 h.q.hp (by decide) (5) with y0|y0
           ·exact _P fun z=>FQ.f8 _k5 6 w3 w4 w6 ya lm high.eq q3 j3 y0
           ·exact _P fun z=>FQ.f2 _k1 0 j4 j5 y0
         ·rcases splitGap53 h.q.hp (by decide) (6) with j5|j5
          ·exact FQ.g18 _k10 1 w7 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 q9 j4 j5
          ·exact FQ.g18 _k10 2 w7 m2 w1 w9 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 j5
       ·rcases step53 r (11) with j3|j3
        ·exact _P fun z=>FQ.f7 _k4 4 w4 w6 ya hg ie lm q3 j3
        ·rcases step53 k (13) with j4|j4
         ·rcases step53 e (0) with j5|j5
          ·exact _P fun z=>FQ.f8 _k5 7 w4 ie lm high.eq q5 wax0 j4 j5
          ·rcases splitGap53 h.q.hp (by decide) (5) with y0|y0
           ·exact _P fun z=>FQ.f2 _k1 1 w3 j3 y0
           ·exact FQ.g18 _k10 3 w7 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 wax1 wax2 q1 j7 q9 j5 y0
         ·exact FQ.g18 _k10 4 w7 m2 w1 w9 m7 m5 t7 ut ay hg high.eq wax0 wax1 wax2 q1 j7 q4 j4
    ·obtain ⟨q0,j6,j7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 o1 q2
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·exact _P fun z=>FQ.f7 _k4 5 w3 w6 hg high.eq high.w2 q1 q7 q3
      ·exact FQ.g18 _k10 5 w7 m2 w9 m7 m5 t7 yn ie high.eq q5 wax0 wax1 wax2 q1 q7 o5 j7 q3
     ·exact _P fun z=>FQ.f6 _k3 4 w3 w9 high.w2 q1 q7 q9
     ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 q1 q7 q4
     ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 q1 q7 q4
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q1|⟨q1,q7,j1,y1,o1,o5⟩
     ·obtain ⟨q0,j6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
      ·exact FQ.g18 _k10 6 w7 w8 m2 w1 m7 m5 av yn ie lm high.eq high.w2 q5 wax0 y7 q1 j6 q2
      ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
       ·rcases step53 r (10) with q8|q8
        ·exact _P fun z=>FQ.f7 _k4 2 w4 w6 m1 hg lm high.eq q4 q8
        ·exact FQ.g18 _k10 7 w7 w8 m2 m1 m7 m5 t7 ut yn high.eq q5 wax0 y7 q1 j6 q9 q3 q8
       ·exact FQ.g18 _k10 8 w7 w8 m2 w1 w9 m7 m5 t7 ut ay high.eq q5 wax0 y7 q1 j6 q4 q3
      ·rcases step53 k (17) with q3|q3
       ·exact _P fun z=>FQ.f8 _k5 8 w3 lm high.eq q5 wax0 q1 q4 q3
       ·exact FQ.g18 _k10 9 w7 w8 m2 w9 m1 m7 m5 t7 ut yn hg high.eq eq7 y7 q1 j6 q9 q3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·exact _P fun z=>FQ.f8 _k5 5 w4 ay ie lm high.eq q4 q3
       ·rcases step53 p (231) with q8|q8
        ·rcases step53 w (22) with j3|j3
         ·exact _P fun z=>FQ.f10 _k7 1 w1 w4 ya hg ie high.eq wax0 j2 q3 q8 j3
         ·rcases step53 r (12) with j4|j4
          ·rcases step53 e (0) with j5|j5
           ·exact _P fun z=>FQ.f7 _k4 3 w4 ie lm high.eq q5 j3 j4 j5
           ·exact FQ.g18 _k10 10 w7 w8 m2 w6 m7 m5 t7 ut lm high.eq q5 wax0 y7 q1 j6 q3 j3 j5
          ·rcases splitGap53 h.q.hp (by decide) (6) with j5|j5
           ·exact FQ.g18 _k10 11 w7 w8 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 y7 q1 j6 q9 j4 j5
           ·exact FQ.g18 _k10 12 w7 w8 m2 w1 w9 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 y7 q1 j6 j5
        ·rcases step53 r (11) with j3|j3
         ·exact _P fun z=>FQ.f7 _k4 4 w4 w6 ya hg ie lm q3 j3
         ·rcases step53 k (17) with j4|j4
          ·rcases step53 e (0) with j5|j5
           ·exact _P fun z=>FQ.f8 _k5 9 w4 ie lm high.eq q5 wax0 j4 j5
           ·exact FQ.g18 _k10 13 w7 w8 m2 m7 m5 t7 ut ay lm high.eq q5 wax0 y7 q1 j6 q9 j3 j5
          ·exact FQ.g18 _k10 14 w7 w8 m2 w1 w9 m7 m5 t7 ut ay hg high.eq eq7 y7 q1 j6 q4 j4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·exact _P fun z=>FQ.f8 _k5 5 w4 ay ie lm high.eq q4 q3
       ·rcases step53 p (231) with q8|q8
        ·rcases step53 w (22) with j3|j3
         ·exact _P fun z=>FQ.f10 _k7 1 w1 w4 ya hg ie high.eq wax0 j2 q3 q8 j3
         ·rcases step53 r (12) with j4|j4
          ·rcases step53 e (0) with j5|j5
           ·exact _P fun z=>FQ.f7 _k4 3 w4 ie lm high.eq q5 j3 j4 j5
           ·exact FQ.g18 _k10 10 w7 w8 m2 w6 m7 m5 t7 ut lm high.eq q5 wax0 y7 q1 j6 q3 j3 j5
          ·rcases splitGap53 h.q.hp (by decide) (6) with j5|j5
           ·exact FQ.g18 _k10 11 w7 w8 m2 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 y7 q1 j6 q9 j4 j5
           ·exact FQ.g18 _k10 12 w7 w8 m2 w1 w9 m7 m5 t7 ut ay high.eq high.w5 q5 wax0 y7 q1 j6 j5
        ·rcases step53 r (11) with j3|j3
         ·exact _P fun z=>FQ.f7 _k4 4 w4 w6 ya hg ie lm q3 j3
         ·rcases step53 k (17) with j4|j4
          ·rcases step53 e (0) with j5|j5
           ·exact _P fun z=>FQ.f8 _k5 9 w4 ie lm high.eq q5 wax0 j4 j5
           ·exact FQ.g18 _k10 13 w7 w8 m2 m7 m5 t7 ut ay lm high.eq q5 wax0 y7 q1 j6 q9 j3 j5
          ·exact FQ.g18 _k10 14 w7 w8 m2 w1 w9 m7 m5 t7 ut ay hg high.eq eq7 y7 q1 j6 q4 j4
     ·obtain ⟨q0,j6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2⟩|⟨q2,q4,q9,j2,y6⟩|⟨q2,q4,q9,j2,y6⟩
      ·exact _P fun z=>FQ.f1 _k0 1 o1 q2
      ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
       ·exact _P fun z=>FQ.f7 _k4 5 w3 w6 hg high.eq high.w2 q1 q7 q3
       ·exact FQ.g18 _k10 15 w7 w8 m2 w9 m7 m5 t7 yn ie high.eq q5 wax0 y7 q1 q7 o5 j6 q3
      ·exact _P fun z=>FQ.f6 _k3 4 w3 w9 high.w2 q1 q7 q9
      ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 q1 q7 q4
      ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 q1 q7 q4
    ·rcases h.vCases with q1|⟨q1,q7,j1,y1,o1,o5⟩
     ·obtain ⟨q0,j6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k10 16 w7 w8 m2 w1 w9 m7 m5 un ut yn lm high.eq high.w2 q5 wax1 ge8 q1 j6
     ·obtain ⟨q0,j6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k10 17 w7 w8 m2 w9 m7 m5 t7 yn ie high.eq high.w2 q5 wax1 ge8 q1 q7 o5 j6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g18 _k10 18 w8 m2 w9 m7 m8 m5 un ut yn ie lm la high.eq high.w2 q5 y4 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q5 with q1|⟨q1,q7,j1⟩|q1
   ·exact FQ.g18 _k10 19 w8 m2 w3 w4 m7 m8 m5 un ut yn ie la high.eq q5 y4 y y2 q1
   ·exact FQ.g18 _k10 20 w9 m7 m8 m5 un ut yn ie lm la high.w2 q5 y4 y y2 q1 q7 j1
   ·exact FQ.g18 _k10 21 w8 m2 w9 m7 m5 un ut uv ay ie high.eq high.w2 high.w5 q5 y4 y y2 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g18 _k10 22 w8 m2 w9 m7 m8 m5 un ut av yn cm ie lm high.eq high.w2 y4 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_high_01
