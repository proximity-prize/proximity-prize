import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.EarlySkip70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_range_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_range_01
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71ScoreEarly60x117z10:MixRules62 .aux 16 ⟨10598995443,4799499222,-5082333272,1903621035,1827251388,-1750952677,-516506612,0,788762890,682317879,0,60000006000,-1718921110,397020723,149984257,7565531,11526881⟩ 66170104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,j0,j7,f4⟩|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kz,j0,j7,f4,j2]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,un,ut,ezr,kz,j0,j7,f4,j2,f0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,q7,j0,q2,q5]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·rcases splitGap53 h.q.hp (by decide) (1) with q4|q4
    ·linarith only[h.q.hv.1,ez,kwz,q7,q4]
    ·rcases h.vCases with q1|⟨q1,q3,q6,q8,f3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,kwz,j0,q0,q2,q5,q4,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q9|⟨q9,j3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,j0,q0,q2,q5,q1,q8,f2,ve,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,q7,j0,q2,q5,q1,f2,ve,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,un,ut,ez,kz,kwz,q7,j0,q2,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kz,kwz,j0,q0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0,j7⟩|⟨q7,j0,j7⟩|⟨q7,j0⟩
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·rcases hf with q4|q4
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j0,q2,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,q7,j0,q2,q4]
   ·rcases hf with q4|q4
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j0,q0,q5,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,q7,j0,q5,q4]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases h.far1 hg more q7 with q0|q0
   ·rcases costs53 mix hp with ⟨q4,j5⟩|⟨q4,j5,j8⟩|⟨q4,j5,j8⟩|⟨q4,j5⟩
    ·linarith only[q7,q4]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q7,j0,q0,j8,q1]
     ·rcases step53 w (14) with q9|q9
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,q7,j0,q0,j8,q1,q9]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,q7,j0,q0,j8,q1,q9]
    ·linarith only[q7,q4]
    ·linarith only[q7,q4]
   ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
    ·linarith only[q0,q4]
    ·rcases costs53 mix hp with ⟨q1,q3⟩|⟨q1,q3,q6⟩|⟨q1,q3,q6⟩|⟨q1,q3⟩
     ·linarith only[q7,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,q7,j0,q0,j5,q6]
     ·linarith only[q7,q1]
     ·linarith only[q7,q1]
    ·rcases costs53 mix hp with ⟨q1,q3⟩|⟨q1,q3,q6⟩|⟨q1,q3,q6⟩|⟨q1,q3⟩
     ·linarith only[q7,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,q7,j0,q4,j5,q6]
     ·linarith only[q7,q1]
     ·linarith only[q7,q1]
    ·rcases hf with q1|q1
     ·rcases costs53 mix hp with ⟨q9,j3⟩|⟨q9,j3,j6⟩|⟨q9,j3,j6⟩|⟨q9,j3⟩
      ·linarith only[q7,q9]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,q7,j0,q4,j5,q1,j6]
      ·linarith only[q7,q9]
      ·linarith only[q7,q9]
     ·rcases costs53 mix hp with ⟨q9,j3⟩|⟨q9,j3,j6⟩|⟨q9,j3,j6⟩|⟨q9,j3⟩
      ·linarith only[q7,q9]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,q7,j0,q4,j5,q1,j6]
      ·linarith only[q7,q9]
      ·linarith only[q7,q9]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·rcases hf with q4|q4
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q7,j7,q2,q5,q4]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,her,j7,q0,q2,q5,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j7,q0,q2]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q7,j7,q2]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q7,j0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.pole.1;have y1:=h.q.he.2;have y3:=h.q.hv.1;have y5:=h.q.hc;have y8:=h.q.hi;have o0:=h.q.ha;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax0,wax1,q4,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q1,q3,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q4,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,av,hg,hk,lmu2,xmu2,wax0,wax3,q0,q4,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,wax3,q4,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q9|q9
       ·rcases step53 w (5) with j1|j1
        ·linarith only[y5,y1,h.q.hv.2,o4,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8,q9,j1]
        ·linarith only[y1,y3,h.q.hv.2,hs,q9,j1]
       ·rcases step53 w (4) with j1|j1
        ·linarith only[y5,y8,o4,o3,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,q8,q9,j1]
        ·rcases h.vCases with j4|⟨j4,g0,g1,f9,g2,f7⟩
         ·rcases step53 k (2) with f1|f1
          ·linarith only[y5,y3,h.q.hv.2,o6,o3,un,ut,ie,hk,g0x0,wax1,wax2,wax3,q8,q9,f1]
          ·linarith only[y5,h.q.he.1,y8,o4,o3,un,ut,hk,g0x0,wax1,wax2,wax3,q8,q9,j4,f1]
         ·have vr:=hv j4
          rcases step53 k (4) with f1|f1
          ·linarith only[j1,f9,f1]
          ·linarith only[y5,y1,y8,o4,o3,g6,hk,g0x0,wax1,wax2,wax3,q8,j1,j4,f7,f1]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,av,ue,hk,rv,lmu2,xmu2,g0x0,wax2,q0,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o0,o4,o6,o3,un,ut,av,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,av,ue,hk,rv,lmu2,xmu2,g0x0,wax2,q0,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,av,hg,hk,lmu,xmu,wax2,q0,q4,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,av,ue,hk,rv,lmu,xmu,g0x0,wax2,q4,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y8,h.q.hs,o4,o6,o3,re,un,ut,hk,rv,g0x0,wax0,wax1,wax2,q6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q4|q4
    ·linarith only[y1,y8,o0,o4,o6,o3,un,ut,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q0,q4]
    ·linarith only[y1,y8,o0,o4,o6,o3,re,un,ut,av,cm,hk,lmu2,xmu2,g0x0,y2,y,q0,q4]
   ·rcases nu with q4|q4
    ·linarith only[y1,y8,o4,o6,o3,re,un,ut,av,cm,hk,rv,lmu,xmu,g0x0,y2,y,q0,q4]
    ·rcases h.bucket hg with q1|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
     ·linarith only[g0x0,q1]
     ·linarith only[y1,y8,o4,o6,o3,re,un,ut,hk,rv,lmu2,xmu2,g0x0,y2,y,q0,q4,q3]
     ·rcases h.vCases with q9|⟨q9,j3,j6,f5,g3,f6⟩
      ·rcases nearDiv53 nuq2 with j1|⟨j1,j9⟩
       ·linarith only[y1,y8,o4,o6,o3,un,ut,hk,lmu2,xmu2,y2,y,q0,q4,q1,q3,q9,j1]
       ·linarith only[y8,h.q.hr,h.q.hs,o4,o3,un,ut,ue,hk,xmu2,y2,y,q4,q1,q3,q9,j1,j9]
      ·have vr:=hv q9
       rcases nearDiv53 nuq2 with j1|⟨j1,j9⟩
       ·linarith only[y1,y8,o4,o6,o3,g6,hk,lmu2,xmu2,y2,y,q0,q4,q1,q3,q9,f6,j1]
       ·linarith only[y1,y8,o4,o6,o3,g6,hk,xmu2,y2,y,q4,q1,q3,q9,f6,vr,j1,j9]
     ·linarith only[y1,y8,o4,o6,o3,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,q0,q4,q3]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,q5]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,q5,q4]
     ·rcases h.vCases with q1|⟨q1,q3,q6,q8,f3,f2⟩
      ·rcases h.highCash64 high with ⟨q9,j3⟩|q9|⟨q9,j3,j6,f5⟩|⟨q9,j3,j6,f5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·linarith only[ay,j3,j1]
        ·rcases step53 r (12) with j4|j4
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q4,j3,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q5,q1,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q3,f2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·rcases h.vCases with q4|⟨q4,j5,j8,g4,g5,f8⟩
     ·rcases h.mains60 high with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8,f3⟩|⟨q1,q3,q6,q8,f3⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1]
      ·rcases step53 k (13) with q9|q9
       ·rcases step53 r (10) with j1|j1
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q3,q6,q9,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q6,q9]
      ·rcases step53 k (13) with q9|q9
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q9]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q4,j5,f8]
    ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,q2]
    ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
theorem pay71ScoreEarly60x117z3:MixRules62 .aux 16 ⟨28428476341,13714239670,-14909548853,5837151819,5658361580,-5622249210,-1589824253,0,2543382926,3403514939,0,60000006000,-5313880431,1283102802,428569896,1737991,42959569⟩ 213850450:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,j0,j7,f4⟩|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,j0,j7,f4,j2]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,kz,j0,j7,f4,j2,f0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,q7,j0,q2,q5]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q7,j0,q2]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases mix with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5,j2,f0⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
   ·rcases splitGap53 h.q.hp (by decide) (1) with q4|q4
    ·linarith only[h.q.hv.1,ez,kwz,q7,q4]
    ·rcases h.vCases with q1|⟨q1,q3,q6,q8,f3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,j0,q0,q2,q5,q4,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q9|⟨q9,j3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,j0,q0,q2,q5,q1,q8,f2,ve,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,q7,j0,q2,q5,q1,f2,ve,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,ez,kz,kwz,q7,j0,q2,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,j0,q0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0,j7⟩|⟨q7,j0,j7⟩|⟨q7,j0⟩
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·rcases hf with q4|q4
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j0,q2,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q7,j0,q2,q4]
   ·rcases hf with q4|q4
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j0,q0,q5,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q7,j0,q5,q4]
   ·linarith only[q7,q0]
   ·linarith only[q7,q0]
  ·rcases h.far1 hg more q7 with q0|q0
   ·rcases costs53 mix hp with ⟨q4,j5⟩|⟨q4,j5,j8⟩|⟨q4,j5,j8⟩|⟨q4,j5⟩
    ·linarith only[q7,q4]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q7,j0,q0,j8,q1]
     ·rcases step53 w (14) with q9|q9
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,q7,j0,q0,j8,q1,q9]
      ·rcases h.bucket hg with j1|⟨j1,j9⟩|⟨j1,j9⟩|⟨j1,j9⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,q7,j0,q0,j8,q9,j1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,q7,j0,q0,j8,q1,j1,j9]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,q7,j0,q0,j8,q1,j1,j9]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,q7,j0,q0,j8,q1,j1,j9]
    ·linarith only[q7,q4]
    ·linarith only[q7,q4]
   ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
    ·linarith only[q0,q4]
    ·rcases costs53 mix hp with ⟨q1,q3⟩|⟨q1,q3,q6⟩|⟨q1,q3,q6⟩|⟨q1,q3⟩
     ·linarith only[q7,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,q7,j0,q0,j5,q6]
     ·linarith only[q7,q1]
     ·linarith only[q7,q1]
    ·rcases costs53 mix hp with ⟨q1,q3⟩|⟨q1,q3,q6⟩|⟨q1,q3,q6⟩|⟨q1,q3⟩
     ·linarith only[q7,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,gr,q7,j0,q4,j5,q6]
     ·linarith only[q7,q1]
     ·linarith only[q7,q1]
    ·rcases hf with q1|q1
     ·rcases costs53 mix hp with ⟨q9,j3⟩|⟨q9,j3,j6⟩|⟨q9,j3,j6⟩|⟨q9,j3⟩
      ·linarith only[q7,q9]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,q7,j0,q4,j5,q1,j6]
      ·linarith only[q7,q9]
      ·linarith only[q7,q9]
     ·rcases costs53 mix hp with ⟨q9,j3⟩|⟨q9,j3,j6⟩|⟨q9,j3,j6⟩|⟨q9,j3⟩
      ·linarith only[q7,q9]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,q7,j0,q4,j5,q1,j6]
      ·linarith only[q7,q9]
      ·linarith only[q7,q9]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·rcases hf with q4|q4
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q7,j7,q2,q5,q4]
    ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,ie,ef,her,q7,j7,q2,q5,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j7,q0,q2]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q7,j7,q2]
  ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩
   ·linarith only[q7,q0]
   ·linarith only[q7,q2]
   ·linarith only[q7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q7,j0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g6:=h.pay.pole.1;have y1:=h.q.he.2;have y3:=h.q.hv.1;have y5:=h.q.hc;have y8:=h.q.hi;have y9:=h.q.hr;have o0:=h.q.ha;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=y9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax0,wax1,q4,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q1,q3,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,hL,hX,wax1,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q3,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q4,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax3,q4,q6,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,av,hg,hk,lmu2,xmu2,wax0,wax3,q0,q4,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,wax3,q4,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax3,q4,q1,q3,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax1,wax2,wax3,q0,q1,q8]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q9|q9
       ·rcases step53 w (5) with j1|j1
        ·linarith only[y5,y1,h.q.hv.2,o4,o3,un,ut,hg,hk,wax1,wax2,wax3,q0,q1,q8,q9,j1]
        ·linarith only[y1,y3,h.q.hv.2,hs,q9,j1]
       ·rcases step53 w (4) with j1|j1
        ·linarith only[y5,y8,o4,o3,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,q8,q9,j1]
        ·rcases h.vCases with j4|⟨j4,g0,g1,f9,g2,f7⟩
         ·rcases step53 k (2) with f1|f1
          ·linarith only[y5,y3,o6,o3,un,ut,ie,hk,hs,g0x0,wax1,wax2,wax3,q8,q9,f1]
          ·linarith only[y5,h.q.he.1,y8,o4,o3,un,ut,hk,g0x0,wax1,wax2,wax3,q8,q9,j4,f1]
         ·have vr:=hv j4
          linarith only[y5,y1,y8,o4,o6,o3,g6,hk,g0x0,wax1,wax2,wax3,q8,j1,j4,f7]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax3,q4,q1,q3,q6]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y8,y9,o0,o4,o6,o3,re,un,ut,hk,rv,lmu2,xmu2,g0x0,wax2,q0,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,y3,o0,o4,o6,o3,un,ut,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y8,y9,o0,o4,o6,o3,re,un,ut,hk,rv,lmu2,xmu2,g0x0,wax2,q0,q6]
    ·rcases nu with q4|q4
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,av,hg,hk,lmu,xmu,wax2,q0,q4,q1,q8]
      ·linarith only[y5,y8,y9,o0,o4,o6,o3,re,un,ut,hk,rv,lmu,xmu,g0x0,wax2,q4,q6]
     ·rcases eqn2 with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6⟩
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y1,y8,o4,o6,o3,un,ut,uv,hg,hk,wax0,wax1,wax2,q0,q1,q8]
      ·linarith only[y5,y8,y9,o4,o6,o3,re,un,ut,hk,rv,g0x0,wax0,wax1,wax2,q6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q4|q4
    ·linarith only[y1,y8,y3,o0,o4,o6,o3,un,ut,cm,hk,hL,hX,lmu2,g0x0,y2,y,q0,q4]
    ·linarith only[y1,y8,o0,o4,o6,o3,re,un,ut,av,cm,hk,lmu2,xmu2,g0x0,y2,y,q0,q4]
   ·rcases nu with q4|q4
    ·linarith only[y1,y8,o0,o4,o6,o3,re,un,ut,av,cm,hk,lmu,xmu,g0x0,y2,y,q0,q4]
    ·rcases h.bucket hg with q1|⟨q1,q3⟩|⟨q1,q3⟩|⟨q1,q3⟩
     ·linarith only[g0x0,q1]
     ·linarith only[y1,y8,o4,o6,o3,un,ut,ue,hk,rv,lmu2,xmu2,g0x0,y2,y,q0,q4,q3]
     ·rcases h.vCases with q9|⟨q9,j3,j6,f5,g3,f6⟩
      ·rcases nearDiv53 nuq2 with j1|⟨j1,j9⟩
       ·linarith only[y1,y8,o4,o6,o3,un,ut,hk,lmu2,xmu2,y2,y,q0,q4,q1,q3,q9,j1]
       ·linarith only[y8,y9,h.q.hs,o4,o3,un,ut,ue,hk,xmu2,y2,y,q4,q1,q3,q9,j1,j9]
      ·have vr:=hv q9
       rcases nearDiv53 nuq2 with j1|⟨j1,j9⟩
       ·linarith only[y1,y8,o4,o6,o3,g6,hk,lmu2,xmu2,y2,y,q0,q4,q1,q3,q9,f6,j1]
       ·linarith only[y1,y8,o4,o6,o3,g6,hk,xmu2,y2,y,q4,q1,q3,q9,f6,vr,j1,j9]
     ·linarith only[y1,y8,o4,o6,o3,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,q0,q4,q3]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,q5]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,j2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,q5,q4]
     ·rcases h.vCases with q1|⟨q1,q3,q6,q8,f3,f2⟩
      ·rcases h.highCash64 high with ⟨q9,j3⟩|q9|⟨q9,j3,j6,f5⟩|⟨q9,j3,j6,f5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·linarith only[ay,j3,j1]
        ·rcases step53 r (12) with j4|j4
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q4,j3,j4]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q5,q1,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q1,q3,f2]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
   ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·linarith only[wax0,q0]
    ·rcases h.vCases with q4|⟨q4,j5,j8,g4,g5,f8⟩
     ·rcases h.mains60 high with ⟨q1,q3⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8⟩|⟨q1,q3,q6,q8,f3⟩|⟨q1,q3,q6,q8,f3⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q4,q1]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q9|q9
       ·rcases step53 k (13) with j1|j1
        ·rcases step53 r (10) with j4|j4
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q3,j4]
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q6,q9,j1,j4]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q3,q9]
      ·rcases step53 k (13) with q9|q9
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q3,q9]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q4,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q3,q9]
       ·rcases step53 p (71) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q8,q9,j1]
        ·rcases step53 w (22) with j4|j4
         ·linarith only[h.q.he.1,ya,hg,high.eq,q3,q9,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,j4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q3,q9]
       ·rcases step53 p (71) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q8,q9,j1]
        ·rcases step53 w (22) with j4|j4
         ·linarith only[h.q.he.1,ya,hg,high.eq,q3,q9,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q5,q4,j4]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q4,j5,f8]
    ·linarith only[wax0,q0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,q2]
    ·rcases extra with ⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5⟩|⟨q0,q2⟩|⟨q0,q2,q5,j2⟩|⟨q0,q2,q5⟩|⟨q0,q2,q5,_⟩|⟨q0,q2⟩
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[ge8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
