import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x130q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x62q0:Rules53 .g 64 ⟨65139364,63775727,-61212909,13667564,36348436,-50000000,-10548280,0,1718958,48463799,909591,62902078,-19064192,100,1741884,343062,1230386⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q7,f3,g1⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q4,q7,f3,g1]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,q4,q7,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,q4,q7,q0,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q1,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,f0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,q4,q7,j2,f0]
    ·rcases h.neg hz with q2|⟨q2,q8⟩
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,q3]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q4,q7,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q4,q7,q9,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q4,q7,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q4,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,f3⟩|⟨q4,q7,f3⟩|⟨q4,q7⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,lf,q7,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,ie,lf,q7,q0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,q7,q0,q2,q3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q1,q2,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1]
  ·rcases h.far1 hg more q4 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q4,q7,q1,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,q4,q7,q1]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·linarith only[q4,q1]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q4,f3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,f3,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,f3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t1:=h.q.he.2;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,t1,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.hv.1,h.q.ha,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,t6,h.q.hr,h.q.hs,h.bi,w1,o9,o6,ut,ue,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q1]
   ·linarith only[t6,w4,w6,w1,o9,o6,ut,ur,ue,cm,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,q1]
    ·rcases h.vCases with q0|⟨q0,q6,j2,f0,f6,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (28) with q2|q2
      ·linarith only[h.q.he.2,q1,q2]
      ·rcases step53 k (35) with q3|q3
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,ie,g0x0,wax0,wax1,q2,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q1,q0,q2,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,q0,q6,g6]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q1|q1
    ·rcases step53 r (44) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,q1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,q1]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q5]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
     ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
      ·rcases step53 r (42) with q3|q3
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q5,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,j3,q0,q2,q3]
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q2,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q9,j3,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j2,f0,f6,g6⟩
     ·rcases step53 k (53) with q2|q2
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q5,q0,q2]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q9,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,y7,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,q1,q5]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6,j2,f0,f6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q6,f0]
    ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q6,f0,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q2,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q5,q9⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y,q1,q5,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
theorem pay71PriceCaseG64y60x745q0:MixRules62 .aux 64 ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q7,f3,g1⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,q4,q7,f3,g1,j3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,q4,q7,f3,g1,j3,f2]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,q4,q7,q5,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,q4,q7,q5,q0,q6]
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,q4,q7,q5,q2,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q5,q0,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,j8]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·linarith only[q2,q3]
      ·linarith only[q8,q3]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q2,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,q3,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q5,j8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,q3,j1]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q2,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q5,j8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q5,q3,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q4,q7,q5,j6,j8]
     ·rcases h.neg hz with q3|⟨q3,j0⟩
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q2,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,yn,ezr,erz,q4,q7,q5,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.oddLimit,ut,yn,ezr,erz,q4,q7,q5,j8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,yn,ezr,erz,q4,q7,q5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q5,j1]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q2,j1]
       ·linarith only[q8,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q5,q3,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q5,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q5,q3,j1]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q2,q3]
      ·linarith only[q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q5,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q5,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q5,j8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q5,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q4,q7,q5,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ut,rb,ez,erz,q4,q7,q5,q9]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q4,q7,q5]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q4,q7,q5]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q4,q0]
    ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
     ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,q4,q7,q5,q9,q0,q2,q3,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
       ·rcases step53 r (16) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,q7,q1,q5,q9,q0,q2,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,q7,q1,q5,q9,q2,j0,j1,j4]
       ·rcases step53 w (0) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,q7,q1,q5,q9,q0,q2,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,q4,q7,q5,q9,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q4,q7,q5,q9,q2,j0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,q4,q7,q5,q9,q2,j0,j5,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,q4,q7,q5,q9,q2,j0,j5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,q4,q7,q5,q9,q2,j0,j5,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,q4,q7,q5,q9,q2,j0,j5,j7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases h.neg hz with q3|⟨q3,j0⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q4,q7,q5,q9,q2,j8,g4,ve,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q4,q7,q5,q9,q2,g4,ve,j0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q4,q7,q5,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q7,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,f3⟩|⟨q4,q7,f3⟩|⟨q4,q7⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q7,q1,q0,j2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q7,q1,j2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
  ·rcases h.far1 hg more q4 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·rcases hf with q2|q2
     ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q7,q1,j2,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1,j2,q2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,q4,q7,q1,q0,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q4,q7,q1,q0,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·linarith only[q4,q1]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·linarith only[q4,q6]
    ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,gr,her,q4,f3,q5,j2]
    ·linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·linarith only[q1,q6]
    ·linarith only[q1,q0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,f3,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q5]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,f3,q5]
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q5]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,q7,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t0:=h.q.he.1;have t2:=h.q.hv.1;have t3:=h.q.hv.2;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,hL,hX,wax1,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q8,j6,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q8,j6,j8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q0,q2,q8,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,hL,hX,wax0,wax1,q0,q8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q0,q8,j6,j8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q0,q8,j6,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax1,q0,q2,q8,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,hL,hX,wax1,q1,q3,j0]
       ·linarith only[t4,t0,t6,t2,w4,w6,w1,o9,o6,un,av,hg,hs,wax0,wax1,q2,j0,j5,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,q2,j0,j5,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,q2,q3,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,hL,hX,wax1,q1,q3,j0]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q2,j0,j5,j7]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q2,j0,j5,j7]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q2,q3,j0,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q2,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,q0,q2,j0,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax2,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax2,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q0,j6,j8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax3,q0,q2,q8,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,w4,w6,w1,o9,o6,un,av,hg,hs,wax1,wax2,wax3,q1,q2,q8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0,j8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax3,q0,j6,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax3,q0,q2,q8,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j0]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax3,q2,j5,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax3,q2,q3,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j0]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j7]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax3,q2,j5,j7]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax3,q2,q3,j0,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax3,q0,q2,j0,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax2,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax2,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax2,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax3,q0,q2,q8,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax1,wax2,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax1,wax2,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax1,wax2,wax3,q1,q2,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax3,q0,q2,q8,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j0]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q2,j7]
       ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax3,q2,q3,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j0]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,j7]
       ·rcases splitGap53 h.q.hp (by decide) (15) with j1|j1
        ·linarith only[t4,h.q.he.2,t3,w4,w6,w1,o9,o6,ut,hk,g0x0,wax1,wax2,wax3,q1,q0,j7,j1]
        ·rcases step53 k (10) with j4|j4
         ·linarith only[t4,t2,w4,w6,w1,o9,un,ut,ie,hk,g0x0,wax1,wax2,wax3,j7,j1,j4]
         ·rcases h.vCases with j9|⟨j9,g0,y6,y8,g9,y3⟩
          ·linarith only[t4,t0,t6,h.bi,w1,o9,o6,ut,hk,g0x0,wax1,wax2,wax3,j7,j1,j4,j9]
          ·have vr:=hv j9
           linarith only[t4,t6,w4,w6,w1,o9,o6,ie,hk,g0x0,wax1,wax2,wax3,j7,j1,j9,y3]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,ie,hk,g0x0,wax3,q1,q0,q3,j0,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j0,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax3,q0,q2,j0,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,q8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,t8,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,w4,w6,w1,o9,o6,un,av,hk,rv,lmu2,xmu2,g0x0,wax2,q1,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax2,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,w4,w6,w1,o9,o6,un,av,hk,rv,lmu2,xmu2,g0x0,wax2,q1,j6]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q2,q8]
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,o6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,w4,w6,w1,o9,o6,un,av,hk,rv,lmu,xmu,g0x0,wax2,q0,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,q8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t6,t3,w4,w6,w1,o9,o6,ut,hg,ie,hk,wax0,wax1,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hr,w4,w6,w1,o9,o6,ut,uk,rv,g0x0,wax0,wax1,wax2,j6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t0,t6,t8,w4,w6,w1,o9,o6,ut,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,q1,q0]
    ·linarith only[t0,t6,t8,w4,w6,w1,o9,o6,ut,cm,ie,hk,rv,lmu2,xmu2,g0x0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t0,t6,t8,w4,w6,w1,o9,o6,ut,cm,ie,hk,lmu,xmu,g0x0,y2,y,q1,q0,q2]
     ·linarith only[t6,t3,w4,w6,w1,o9,o6,ut,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[t0,t6,t8,h.q.hs,w4,w6,w1,o9,o6,av,cm,hk,rv,lmu,xmu,g0x0,y2,y,q1,q2]
     ·rcases h.bucket hg with q3|⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0⟩
      ·linarith only[g0x0,q3]
      ·linarith only[t0,t6,h.q.hr,w4,w6,w1,o9,o6,ut,uk,rv,xmu2,g0x0,y2,y,q0,q6,q2,j0]
      ·linarith only[t0,t6,h.q.hr,w4,w6,w1,o9,o6,ut,uk,rv,xmu2,y2,y,q0,q6,q2,q3,j0]
      ·linarith only[t0,t6,h.q.hs,w4,w6,w1,o9,o6,ut,cm,hk,rv,xmu,y2,y,q1,q0,q2,j0]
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
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2,q9]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,q5]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,wax2,wax3,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,q9,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,q9,q0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6,j2,f0,f6⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q0,q6]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 r (42) with q3|q3
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q3]
       ·rcases h.vCases with j1|⟨j1,f4,g2,g3,y4,o0⟩
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,j2,f0,q2,q3,j1]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q2,j1,f4]
      ·rcases h.vCases with q3|⟨q3,j0,j5,j7,y0,g7⟩
       ·rcases h.highCash64 high with ⟨j1,f4⟩|j1|⟨j1,f4,g2,g3⟩|⟨j1,f4,g2,g3⟩
        ·linarith only[q0,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,f0,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q6,q2,q3,f4,g3]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q6,q2,q3,g2,g3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q9,f0,q2,q3,j0,g7]
     ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
      ·rcases step53 k (53) with q3|q3
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q2,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,j2,f0,q2,q3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q2,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q6,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q6,f0]
    ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q5,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3,q6]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q5,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x69b2r0:Rules53 .g 64 ⟨9673611743,9790651988,-9398112841,2097418839,5578785329,-7676203768,-1621898408,0,270137517,7699460230,139567346,40000000200,-2928512618,10,267465341,52330357,189073376⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q7,f3,g1⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q4,q7,f3,g1]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,erz,az,q4,q7,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,q4,q7,q0,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q1,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,f0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,q4,q7,j2,f0]
    ·rcases h.neg hz with q2|⟨q2,q8⟩
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,ezr,erz,hz.hw,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,ezr,erz,hz.hw,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q4,q7,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,q4,q7,q9,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q4,q7,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,q4,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,f3⟩|⟨q4,q7,f3⟩|⟨q4,q7⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,lf,q7,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pole.1,ut,ie,lf,q7,q0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,uk,ie,q7,q0,q2,q3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,ie,lf,q7,q1,q2,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1]
  ·rcases h.far1 hg more q4 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q7,q1,q0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,q4,q7,q1]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·linarith only[q4,q1]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q4,f3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,f3,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,f3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t0:=h.q.he.1;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,t0,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,ie,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t0,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t0,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t6,h.q.hv.2,w4,w6,w1,o9,o6,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t4,t0,t6,h.q.hr,w4,w6,w1,o9,o6,ut,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t0,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q1]
   ·linarith only[t0,t6,h.q.hr,w4,w6,w1,o9,o6,ut,cm,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,q1]
    ·rcases h.vCases with q0|⟨q0,q6,j2,f0,f6,g6⟩
     ·rcases step53 k (35) with q2|q2
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,ie,g0x0,wax0,wax1,q1,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q1,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q0,q6,g6]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q1|q1
    ·rcases step53 r (44) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,un,ut,hg,la,high.eq,wax0,wax1,wax2,q1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,q1]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q5]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
     ·rcases step53 r (42) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q5,q2]
      ·rcases h.vCases with q3|⟨q3,j0,j5,j7,y0,g7⟩
       ·rcases step53 p (194) with j1|j1
        ·rcases step53 k (53) with j4|j4
         ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,j3,q0,q2,q3,j4]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,j3,q0,q3,j1,j4]
        ·linarith only[h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,av,cm,high.eq,g0x0,wax0,wax1,wax2,q9,q0,q2,q3,j1]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q3,j0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q5,q9,j3,q0]
    ·rcases h.vCases with q0|⟨q0,q6,j2,f0,f6,g6⟩
     ·rcases step53 k (53) with q2|q2
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q5,q0,q2]
      ·rcases step53 p (194) with q3|q3
       ·rcases step53 a (0) with j1|j1
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,q9,j3,q0,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q2,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q9,q0,q2,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q9,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,y7,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1,q5]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6,j2,f0,f6⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q6]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q6,f0]
    ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q6,f0,q2]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q2,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q1,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q5,q9⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,high.w2,g0x0,g0x1,y,q1,q5,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y]

theorem payCase72x64x69b3r0:Rules53 .g 64 ⟨10000003000,9790651988,-9398112841,2087148154,5589056015,-7676203768,-1548316927,0,190522820,120,139567346,9696573412,-2905426165,10,266155151,62341263,183753552⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q7,f3,g1⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q4,q7,f3,g1]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,q4,q7,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,q4,q7,q0,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q1,q6]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,f0]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,ue,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,q4,q7,j2,f0]
    ·rcases h.neg hz with q2|⟨q2,q8⟩
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j0⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q6,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q2,q3]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q4,q7,f0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q4,q7,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,q2]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q4,q7,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q4,q7,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q4,q7,q9,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q4,q7,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q4,q7,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q4,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,f3⟩|⟨q4,q7,f3⟩|⟨q4,q7⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,cm,hg,ie,lf,q7,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,lf,q7,q0,q2,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,q7,q0,q2,q3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lf,q7,q1,q2,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,lf,q7,q1,q2,q8]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1]
  ·rcases h.far1 hg more q4 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q7,q1,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q4,q7,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,q4,q7,q1]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·linarith only[q4,q1]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q4,f3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,f3,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q4,f3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t1:=h.q.he.2;have t4:=h.q.hc;have t6:=h.q.hi;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t4,t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,hg,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,un,uv,hg,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q5,q9,j3,f2,g8⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith only[t4,t6,h.bi,w1,o9,o6,h.oddLimit,un,ue,yn,hk,g0x0,wax0,wax1,wax2,q1,q0]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[t4,t1,h.q.hv.1,w4,w6,w1,o9,o6,ut,hs,g0x0,wax0,wax1,wax2,q0,q2]
      ·linarith only[t4,t1,w4,w6,w1,o9,o6,re,ut,hs,g0x0,wax0,wax1,wax2,q1,q2]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[t1,vr,q0]
     ·linarith only[t4,t1,t6,w4,w6,w1,o9,o6,hs,g0x0,wax0,wax1,wax2,q1,g8,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t1,t6,h.q.ha,w4,w6,w1,o9,o6,ut,av,cm,hs,hL,hX,lmu,g0x0,y,q1]
   ·linarith only[t1,t6,w4,w6,w1,o9,o6,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,q1]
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
   ·rcases splitGap53 h.q.hp (by decide) (28) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1,q5]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
      ·rcases step53 k (53) with q3|q3
       ·rcases step53 a (0) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q5,q9,j3,q2,j1]
       ·rcases step53 p (194) with j1|j1
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q9,j3,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax1,wax2,q9,q2,q3,j1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,q2,q8,g4]
    ·rcases h.vCases with q0|⟨q0,q6,j2,f0,f6,g6⟩
     ·rcases step53 k (53) with q2|q2
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q5,q0,q2]
      ·rcases step53 p (194) with q3|q3
       ·rcases step53 a (0) with j1|j1
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,q9,j3,q0,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,j3,q0,q2,j1]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q0,q2,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q9,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,q9,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,y7,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q5,j3]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,q9,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q5,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q1|⟨q1,q5,q9,j3,f2,g8⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q1,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q1,q0,q6]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8,f7⟩|⟨q2,q8,j6,j8,f7⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y,q1,q0,q2,q8]
     ·rcases step53 p (53) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q0,q8,j6,j8,q3]
      ·rcases step53 b (0) with j1|j1
       ·linarith only[h.q.hL,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j6,j8,q3,j1]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,q3,j1]
     ·rcases step53 r (85) with q3|q3
      ·linarith only[h.q.he.2,h.q.ha,lm,g0x0,q1,q8,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q1,q0,j8,q3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q8,j8]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q8,j8]
   ·rcases hb2 g0x0 with q0|⟨q0,q6⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q1,q5,g8,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q1,q5,g8,q0,q6]
    ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8,f7⟩|⟨q2,q8,j6,j8,f7⟩
     ·linarith only[f2,q2]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q1,q5,g8,q0,j8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q1,q5,j6]
     ·linarith only[ie,high.w2,q1,q5,q8]
     ·linarith only[ie,high.w2,q1,q5,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q5,q9⟩|q1
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,la,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q1,q5,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end


section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x170r2:MixRules62 .psi 64 ⟨3264407450,3041771291,-3395532573,620604365,2149338882,-2769942847,-558414711,0,136794605,4360866938,61857210,89500652,-1115443056,10,103746096,0,63910795⟩ 20876953:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q7,f3,g1⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q4,q7,g1,j3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q4,q7,g1,j3,f2]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·rcases h.fix with q0|⟨q0,q6,j2⟩
    ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q4,q7,q5,q0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩
      ·linarith only[q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q5,q2,j0]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j5,j7,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q4,q7,q5,j1,f4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j5,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j1]
      ·rcases h.zero66 with j1|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67 with j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·rcases h.zero67plus with j9|j9|j9|j9|⟨j9,g0⟩|j9|j9|j9
         ·linarith only[q0,j9]
         ·linarith only[j0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q4,q7,q5,q0,j7,j4,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q4,q7,q5,q0,j1,j9,g0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
        ·rcases h.zero67plus with j9|j9|j9|j9|⟨j9,g0⟩|j9|j9|j9
         ·linarith only[q0,j9]
         ·linarith only[j0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,f8,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j1,j9,g0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j4]
        ·rcases h.zero67plus with j9|j9|j9|j9|⟨j9,g0⟩|j9|j9|j9
         ·linarith only[q0,j9]
         ·linarith only[j0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q4,q7,q5,q0,j7,j1,j4,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j1,j9,g0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
        ·rcases h.zero67plus with j9|j9|j9|j9|⟨j9,g0⟩|j9|j9|j9
         ·linarith only[q0,j9]
         ·linarith only[j0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j4,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j1,g0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j9]
       ·rcases h.zero67 with j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q4,q7,q5,j7,j1,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q4,q7,q5,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q4,q7,q5,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j5,j1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q4,q7,q5,q0,j5,j7]
      ·rcases h.neg hz with j1|⟨j1,f4⟩
       ·rcases h.vCases with j4|⟨j4,f8,o2,o3,o4,o1⟩
        ·rcases h.zero67 with j9|j9|j9|⟨j9,g0⟩|j9|j9|j9
         ·linarith only[q0,j9]
         ·linarith only[j0,j9]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g5⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,g5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g5⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q4,q7,q5,q0,j9,g0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,f1,g5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j9]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g5⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,erz,q4,q7,q5,q0,j7,j4,j9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,g5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g5⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q4,q7,q5,q0,j7,j9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,g5]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,f1]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j4
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q7,q1,q5,j7,j1,j4,f8,o1,ve,vr]
       ·rcases h.zero67 with j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q4,q7,q5,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q5,j1,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q4,q7,q5,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q5,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q4,q7,q5,j1,j4]
      ·rcases h.zero67 with j1|j1|j1|⟨j1,f4⟩|j1|j1|j1
       ·linarith only[q0,j1]
       ·linarith only[j0,j1]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q4,q7,q5,q0,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q4,q7,q5,j4,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q4,q7,q5,q0,j7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q4,q7,q5,q0,j7,f4,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q4,q7,q5,q0,j7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q4,q7,q5,q0,j7,j1]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q4,q7,q5,q0,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q4,q7,q5,q0,j7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
       ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f8⟩|j4|j4|j4
        ·linarith only[q0,j4]
        ·linarith only[j0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q4,q7,q5,q0,j7,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q4,q7,q5,q0,j4,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q4,q7,q5,q0,j7,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q4,q7,q5,q0,j4]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q4,q7,q5,q8]
   ·rcases h.fix with q0|⟨q0,q6,j2⟩
    ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,ut,erz,az,q4,q7,q5,q9,q0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩
      ·linarith only[q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q5,q9,q2,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q4,q7,q5,q9,q0,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q4,q7,q5,q9,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,q4,q7,q5,q9,q0,j5,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q5,q9,q2,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q4,q7,q5,q9,q2,j7]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,q4,q7,q5,q9,q8]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
  ·rcases h.fix with q1|⟨q1,q5,q9⟩
   ·rcases mix with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q4,q7,q1,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q4,q7,q1,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,erz,q4,q7,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q4,q7,q1,q6,j6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,rb,ez,ezr,q4,q7,q1,q6,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q4,q7,q6,j8]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8,f7⟩|⟨q2,q8⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q4,q7,q6,q8]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q4,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8,f7⟩|⟨q2,q8⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,q4,q7,q6,q8]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
     ·linarith only[q4,q2]
   ·rcases mix with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ez,ezr,erz,az,hz.hw,q4,q7,q1,q6]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
  ·rcases mix with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q4,q7,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q4,q7,q5,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q7,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,f3⟩|⟨q4,q7,f3⟩|⟨q4,q7⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·rcases h.fix with q2|⟨q2,q8,j6⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·rcases step53 p (2509) with j1|j1
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,q3,j1,j4]
        ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,av,cm,hg,ie,q7,q1,q6,q2,q3,j4]
       ·rcases step53 w (-646) with j4|j4
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j9|j9
         ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,cm,hg,ie,lf,q7,q1,q6,q2,q3,j9]
         ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,ut,cm,hg,ie,lf,q7,q1,q6,q2,q3,j4,j9]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j9|j9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q3,j4,j9]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hK,h.bi,h.cz,ut,cm,hg,ie,q7,q1,q6,q2,q3,j1,j9]
      ·rcases h.bucket hg with j1|⟨j1,f4⟩|⟨j1,f4⟩|⟨j1,f4⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,uv,ie,lf,q7,q6,q2,q3,j1,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,q7,q6,q2,q3,j1,j4]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q7,q1,q6,q2,j1,f4]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q7,q1,q6,q2,j1,f4]
       ·linarith only[h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lf,q7,q1,q6,q2,j1,f4]
     ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,uk,cm,hg,ie,q7,q1,q6,q8,j6]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q7,q1,q0,j2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q4,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q4,q7,q1,j2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
  ·rcases h.far1 hg more q4 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·rcases hf with q2|q2
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q4,q7,j2,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q4,q7,j2,q2]
    ·linarith only[q4,q0]
    ·linarith only[q4,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q4,q7,q1,q0,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q4,q7,q1,q0,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
     ·rcases costs53 mix hp with ⟨q3,j0⟩|⟨q3,j0,j5⟩|⟨q3,j0,j5⟩|⟨q3,j0⟩
      ·linarith only[q4,q3]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q4,q7,q0,q2,q8,j5]
      ·linarith only[q4,q3]
      ·linarith only[q4,q3]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·linarith only[q4,q1]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q4,q0]
    ·linarith only[q4,q6]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,her,q4,f3,q5,j2]
    ·linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·linarith only[q1,q6]
    ·linarith only[q1,q0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,f3,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q5]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q4,f3,q5]
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·linarith only[q4,q1]
   ·linarith only[q4,q5]
   ·linarith only[q4,q1]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q4,q7,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have o9:=h.pay.pos;have t0:=h.q.he.1;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w1:=h.cz;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,hL,wax1,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q8,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q8,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q2,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,q8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,hL,wax1,q1,q3,j0]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q2,j0,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q2,j0,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q2,q3,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,hL,wax1,q1,q3,j0]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q2,q3,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,q0,q2,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j0]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q2,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q2,q3,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j0]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q2,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax3,q2,q3,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax1,wax3,q1,q2,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j0]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax1,wax3,q2,j7]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q2,q3,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j0]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,ie,hs,g0x0,wax1,wax3,q1,q0,j7]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,ie,hs,g0x0,wax3,q1,q0,q3,j5]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax3,q0,q2,j5]
      ·rcases eqn2 with ⟨q3,j0⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5,j7⟩|⟨q3,j0,j5⟩
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[hg,q6,q3]
       ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j5]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,t2,t8,w4,w6,w1,o9,o6,av,hg,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j6]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hs,h.bi,w1,o9,o6,av,uk,ur,hs,rv,lmu,g0x0,wax2,q0,j6]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t6,w4,w6,w1,o9,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j8]
      ·linarith only[t4,t0,t6,h.q.hr,h.q.hs,h.bi,w1,o9,o6,ue,ie,hs,g0x0,wax0,wax2,j6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t0,t6,t2,t8,w4,w6,w1,o9,o6,av,cm,hs,hL,lmu2,g0x0,y2,y,q1,q0]
    ·linarith only[t0,t6,t8,w4,w6,w1,o9,o6,av,ur,cm,ie,hs,lmu2,g0x0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t0,t6,t2,t8,w4,w6,w1,o9,o6,av,cm,hs,lmu2,lmu,g0x0,y2,y,q1,q2]
     ·linarith only[t6,w4,w6,w1,o9,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[t0,t6,t2,t8,w4,w6,w1,o9,o6,av,uk,cm,hs,lmu,g0x0,y2,y,q6,q2]
     ·linarith only[t0,t6,w6,w1,o9,ut,uk,ur,cm,ie,hs,rv,g0x0,y2,y,q1,q0,q2]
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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,q9]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,q5,q0]
     ·rcases h.uCases with q2|⟨q2,q8,j6,j8,f7⟩
      ·rcases h.vCases with q3|⟨q3,j0,j5,j7,y0,g7⟩
       ·rcases step53 k (35) with j1|j1
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q5,q0,q2,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q5,q0,q2,q3,j1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q5,q2,q3,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q5,q8,j6]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,j3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q3|⟨q3,j0,j5,j7,y0⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,wax2,q9,q0,q2,q3]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j5]
     ·rcases h.uCases with q2|⟨q2,q8,j6,j8,f7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,q9,q0,q2]
      ·rcases step53 r (46) with q3|q3
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,j6,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax2,q9,q2,q8,q3]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9⟩|⟨q1,q5,q9,_⟩|⟨q1,q5⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6,j2,f0,f6⟩
     ·rcases h.cash67 with q2|⟨q2,q8⟩
      ·linarith only[q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
       ·rcases splitGap53 h.modT (by decide) (23) with j1|j1
        ·rcases step53 r (42) with j4|j4
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j4]
         ·rcases h.vCases with j9|⟨j9,g0,y6,y8,g9,y3⟩
          ·rcases h.uCases with f1|⟨f1,g5,y1,y9,y5⟩
           ·rcases splitGap53 h.modT (by decide) (22) with f9|f9
            ·rcases step53 p (66) with f5|f5
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j4,j9,f1,f9,f5]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j4,j9,f1,f5,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q1,q9,q8,q3,j4,j9,f1,f9,d10x0]
            ·rcases step53 a (0) with f5|f5
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,q1,q9,q8,q3,j1,j4,j9,f1,f5]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,j4,j9,f1,f5]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q3,y1]
          ·linarith only[q0,g9]
        ·rcases step53 r (42) with j4|j4
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j4]
         ·rcases h.vCases with j9|⟨j9,g0,y6,y8,g9,y3⟩
          ·rcases h.uCases with f1|⟨f1,g5,y1,y9,y5⟩
           ·rcases step53 p (30) with f9|f9
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q3,j4,f9,d10x0]
              ·rcases step53 T (99) with d11x0|d11x0
               ·rcases step53 p (15) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q3,j4,d11x0,d12x0]
                ·rcases step53 k (52) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q8,q3,f9,d10x0,d11x0,d13x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q9,q8,j4,j9,f1,f5,d10x0,d12x0]
             ·rcases step53 T (99) with d10x0|d10x0
              ·rcases step53 p (15) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q3,j4,d10x0,d11x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q8,q3,f9,f5,d10x0,d12x0]
              ·rcases step53 k (52) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j4,j9,f1,f5,d11x0]
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (53) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q3,j4,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,q1,q9,q3,j1,j4,j9,f1,f5,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,j1,j4,j9,f1,f9,f5,d10x0]
             ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q3,j1,j4,j9,f1,f9,f5]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q3,y1]
          ·linarith only[un,j1,g9]
       ·rcases h.uCases with j1|⟨j1,f4,g2,g3,y4⟩
        ·rcases step53 p (48) with j4|j4
         ·rcases step53 T (84) with j9|j9
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q8,j4,j9,f1]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q8,j1,j4,j9,f1]
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,f1]
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,j4,f1]
         ·rcases step53 k (53) with j9|j9
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,j4,j9]
          ·rcases h.vCases with f1|⟨f1,g5,y1,y9,y5,o5⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f9|f9
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,f1,f9]
            ·rcases step53 T (91) with f5|f5
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ya,g0x0,wax0,wax1,wax2,q9,q8,q3,j1,j9,f1,f9,f5]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ya,hg,high.eq,wax0,wax1,wax2,q9,j1,j9,f1,f9,f5]
           ·linarith only[q0,y5]
        ·rcases step53 k (53) with j4|j4
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j9|j9
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q3,j4,j9]
          ·rcases step53 r (44) with f1|f1
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,q3,j9,f1]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q9,q8,j4,f1]
         ·rcases step53 r (44) with j9|j9
          ·linarith only[hg,high.eq,wax0,g2,j4,j9]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f1|f1
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q9,q8,j1,j4,j9,f1]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q9,q8,j1,j4,f1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 r (42) with q3|q3
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q3]
       ·rcases h.vCases with j1|⟨j1,f4,g2,g3,y4,o0⟩
        ·rcases step53 p (158) with j4|j4
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,f0,q2,j4]
         ·rcases step53 k (53) with j9|j9
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q0,j2,q2,q3,j1,j4,j9]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q1,q9,q0,f0,q2,q3,j1,j9]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q2,j1,f4]
      ·rcases h.vCases with q3|⟨q3,j0,j5,j7,y0,g7⟩
       ·rcases h.highCash64 high with ⟨j1,f4⟩|j1|⟨j1,f4,g2,g3⟩|⟨j1,f4,g2,g3⟩
        ·linarith only[q0,j1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q0,f0,q2,q3,j1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q0,q6,q2,q3,g3]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q9,q0,q6,q2,q3,g2,g3]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q9,f0,q2,q3,j0,g7]
     ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
      ·rcases step53 k (53) with q3|q3
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q2,q3]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q9,q0,j2,f0,q2,q3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q2,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q0,q6,f0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q9,q0,q6,f0]
    ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6,_⟩|⟨q2,q8⟩
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
        ·rcases splitGap53 h.modT (by decide) (55) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q3,j1]
         ·rcases step53 r (42) with j4|j4
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j4]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q3,j4]
        ·rcases h.uCases with j1|⟨j1,f4,g2,g3,y4⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,q6,q8,q3,j1]
         ·rcases step53 k (69) with j4|j4
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q8,q3,j4]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,eq7,y7,q6,q8,j1,g2,j4]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q1,j3,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,y7,q1,q5,q9,j3,q6,q2]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases h.vCases with q2|⟨q2,q8,j6,j8,f7,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q1,q5,j3,q6,q2]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,q9,q2,q8]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q5,j3,q6]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3⟩|⟨q1,q5,q9,j3,f2⟩|⟨q1,q5,q9,j3,f2⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6⟩|⟨q2,q8⟩|⟨q2,q8,j6,j8⟩|⟨q2,q8,j6⟩|⟨q2,q8,j6,_⟩|⟨q2,q8⟩
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q8]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q1,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q1,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q5,j3,q6]
     ·rcases extra with ⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2⟩|⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2⟩|⟨q0,q6,j2,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q5,j3,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q1|⟨q1,q5⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1,q5]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0⟩|⟨q0,q6,j2,f0,f6⟩|⟨q0,q6,j2,f0,f6⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q8]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q0,q6,f0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y,y2,q1,q0,q6,f0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q1|⟨q1,q5,q9⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q5]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,high.eq,high.w2,g0x1,y,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
