import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section UnitPointGOver51263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointGOver51263
section UnitStationaryA128Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stA128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5,j4,j9,g5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,q3,q5,j9,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q5,j9,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q5,j9,q7,q2,j3,g9,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j9,q7,j1]
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,hmin,ezr,q3,q5,j9,g5,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.pay.pole.1,re,ut,hmin,erz,q3,q5,j9,g5,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,hmin,q3,q5,j9,g5,q7,q2,j3,g9,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hmin,ezr,q3,q5,j9,g5,q7,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,un,ut,hmin,ezr,erz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.neg hz with q1|⟨q1,j2⟩
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·rcases h.zeros60 with ⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,uk,hmin,q3,j4,q0,q2,q6]
      ·rcases step53 k (-1) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,hmin,q3,j4,q0,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,q3,j4,q0,q2,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,q3,j4,q2,f0,f4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,q3,j4,q2,f0,f4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,q3,j4,q2,f0,f4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,q3,j4,q2,f0,f4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,hmin,ez,q3,j4,q2,f0,f4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,q3,j4,q1,q2,f7,g9,ve]
    ·rcases splitMultiple53 hwke (by decide) (0) with q2|q2
     ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,q3,j4,q0,q1,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j2,q2,q6,ve]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,q3,j4,q1,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,un,ut,hmin,ez,kz,kwz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,un,ut,hmin,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q3,j4,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,q5,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases step53 w (1) with q1|q1
     ·rcases step53 e (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,un,ut,uk,hmin,ie,hs,q4,wax0,wax2,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hmin,hk,q4,wax0,wax2,q0,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,q4,wax0,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,q4,wax0,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,re,un,ut,av,cm,hmin,hk,lmu,q4,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,q4,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,q4,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,hmin,hk,rv,q4,y,q1,j2,j3]
     ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
      ·rcases step53 w (1) with q8|q8
       ·rcases step53 e (0) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hr,h.bi,h.cz,un,ut,uk,cm,hmin,ie,hs,y,q0,q1,q2,q6,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,y,q1,j2,q2,q6,q8,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,hk,y,q1,j2,q2,q8]
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hmin,ie,hk,y,q1,j2,q2,q6,y2,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,rv,y,q1,j2,j3]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,av,hmin,hg,la,high.eq,wax0,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,q4,wax0,wax1,wax2]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,q4,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,av,hmin,lm,la,high.eq,high.w2,q4,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,av,cm,hmin,la,high.eq,high.w2,q4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,av,yn,ya,hmin,la,high.eq,high.w2,q4,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryA128Bound64
section UnitStationaryE32Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE32gap0x64:EvenRules53 32 ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,un,ut,erz,kz,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,erz,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,kz,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with q0|q0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,un,ut,ue,hg,hw,q0]
  ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,q0,q1]
   ·rcases step53 k (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q1,f3,f5,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q0,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,cm,hg,high.w2,q0,q1]
  ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q2,j3⟩|q2|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,lm,high.eq,q0,q1,q2]
    ·rcases step53 k (21) with q6|q6
     ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
      ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,q8,j0]
       ·rcases step53 a (0) with q9|q9
        ·rcases splitMultiple53 hb0 (by decide) (1) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,un,ut,hg,ie,la,hw,high.eq,q9,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,av,high.eq,q1,j0,q9,j5]
        ·rcases step53 k (19) with j5|j5
         ·rcases step53 w (38) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,la,high.eq,q9,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q1,q2,j0,j5,j7]
         ·rcases h.vCases with j7|⟨j7,t2,t3,t4,t5,t6⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,high.eq,q1,q2,q8,j0,j5,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,la,high.eq,q1,q2,j0,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,q0,q1,q2,q6,q8]
     ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,q1,q2,q6,q8,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,q0,q1,q2,q8,j0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,q2,q6,q8,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q0,q1,q2,q8,j0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j3,q6]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
      ·rcases step53 k (19) with j0|j0
       ·rcases step53 r (26) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j3,q8,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,hg,j0,q9]
       ·rcases h.vCases with q9|⟨q9,g6,y6,y8,o3,o0⟩
        ·rcases splitGap53 h.q.hp (by decide) (13) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q8,j0,q9,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,hg,q8,j5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j3,g6]
      ·rcases h.mains60 high.toHigh53 with ⟨j0,g8⟩|⟨j0,g8,o4,o1⟩|⟨j0,g8,o4,o1⟩|⟨j0,g8,o4,o1,o7⟩|⟨j0,g8,o4,o1,o7⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,f1,q6,q8,g8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,f1,q6,q8,g8]
       ·rcases step53 k (26) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j3,f1,q8,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,f1,q6,g8,q9]
       ·rcases step53 k (26) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q1,j3,f1,q8,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q1,f1,q6,g8,q9]
    ·rcases h.mains60 high.toHigh53 with ⟨q6,f0⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8,y1⟩|⟨q6,f0,f4,f8,y1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j3,q8]
      ·rcases step53 w (43) with j0|j0
       ·rcases step53 k (21) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q0,f1,j0,q9]
        ·rcases h.vCases with j5|⟨j5,o2,o8,o9,t0,o5⟩
         ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,f1,j0,q9,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,j3,j0,j5,j7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j3,o2]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,hg,high.eq,f1,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,f0,f4,j0,q9]
     ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
      ·rcases step53 a (2) with j0|j0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j3,q9]
        ·rcases splitMultiple53 hb0 (by decide) (2) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f1,j0,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q0,q1,f0,q8,j0,j5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,hg,high.eq,f1,q9]
        ·rcases step53 a (3) with j5|j5
         ·rcases step53 p (58) with j7|j7
          ·rcases step53 e (0) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,f0,q8,f2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q0,q1,q8,q9,j5,f2]
          ·rcases step53 e (0) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,f0,q8,f2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q0,q1,q8,q9,j5,f2]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j5,j7]
          ·rcases splitGap53 h.q.hp (by decide) (11) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,f0,q8,j5,f2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q1,f0,q8,q9,f2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j3,y0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j3,q8]
      ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hg,ie,hw,high.eq,f0,j0]
       ·rcases h.vCases with q9|⟨q9,g6,y6,y8,o3,o0⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
         ·rcases splitGap53 h.q.hp (by decide) (11) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,j3,j0,q9,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,f1,j5,j7]
         ·rcases splitGap53 h.q.hp (by decide) (11) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q1,j0,q9,j5,j7]
          ·rcases step53 k (26) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,j0,j7,f2]
           ·rcases splitGap53 h.q.hp (by decide) (12) with g0|g0
            ·rcases step53 w (45) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,j0,q9,j7,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q1,f4,q9,f2,g0,g3]
            ·rcases step53 k (27) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,q1,j0,q9,g0,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q1,j0,q9,g3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j3,g6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j3,q8]
      ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,hg,ie,hw,high.eq,f0,j0]
       ·rcases h.vCases with q9|⟨q9,g6,y6,y8,o3,o0⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
         ·rcases splitGap53 h.q.hp (by decide) (11) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q1,j3,j0,q9,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q1,f1,j5,j7]
         ·rcases splitGap53 h.q.hp (by decide) (11) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q1,j0,q9,j5,j7]
          ·rcases step53 k (26) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,j0,j7,f2]
           ·rcases splitGap53 h.q.hp (by decide) (12) with g0|g0
            ·rcases step53 w (45) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,j0,q9,j7,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q1,f4,q9,f2,g0,g3]
            ·rcases step53 k (27) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,q1,j0,q9,g0,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q1,j0,q9,g3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j3,g6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q1,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE32Bound64
section UnitStationaryE64Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE64high0x64:EvenRules53 64 ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,un,ut,yn,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q0|q0
  ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,re,un,ut,ue,yn,hg,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q1,q2]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
    ·rcases step53 w (-1) with q6|q6
     ·rcases step53 k (1) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q1,f3,f5,f6,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q1,f3,f6,q6,q8]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,f5,q2,q6,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,ie,q0,q1,f6,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q0,q1,q2]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q0,q1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q1,q2]
   ·rcases step53 k (3) with q2|q2
    ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q0,q6]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q0,q6,f8,y2,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q2,q6,q8]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q6|q6
     ·rcases splitMultiple53 hb0 (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q2,q6,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q6,q8]
     ·rcases step53 k (4) with q8|q8
      ·rcases h.vCases with j0|⟨j0,g8,o4,o1,o7,t1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q2,j0]
       ·rcases splitMultiple53 hb0 (by decide) (0) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hg,q2,j0,o1,t1,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q8,j0,q9]
      ·rcases splitGap53 h.q.hp (by decide) (2) with j0|j0
       ·rcases splitMultiple53 hb0 (by decide) (0) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q8,j0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,j0,q9]
       ·rcases step53 k (5) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,hg,ie,hw,j0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,q9]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (25) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,cm,hg,la,high.eq,q1,q2]
    ·rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q8,y0⟩|q8|⟨q8,y0,y4,y5⟩|⟨q8,y0,y4,y5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,av,ay,high.eq,q0,q1,q2,q6,q8]
      ·rcases step53 k (38) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,hg,q2,j0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,q0,q1,q2,q6,q8,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,y0,j0]
       ·rcases step53 r (52) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q1,q2,y0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,hg,q0,q1,j0,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,hg,high.eq,q1,y4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.so,un,ut,yn,ie,la,hw,high.eq,q1,q6,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q1,q6]
   ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q6,f0⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8,y1⟩|⟨q6,f0,f4,f8,y1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,av,yn,ay,lm,high.eq,q0,q1,q2,q6]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
      ·rcases step53 k (53) with j0|j0
       ·rcases step53 r (42) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,f0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,q0,q1,q2,f4,q8,j0,q9]
       ·rcases step53 r (42) with q9|q9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,f0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,q0,f4,q8,j0,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q1,q2,f0,f4,q8]
     ·rcases step53 k (53) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q0,q1,q2,f0,q8]
      ·rcases splitGap53 h.q.hp (by decide) (21) with j0|j0
       ·rcases step53 p (189) with q9|q9
        ·rcases step53 a (0) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q0,q2,f0,f8,q8,q9,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,q0,f0,j0,j5]
        ·rcases step53 w (85) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,yn,hg,high.eq,q0,q8,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q0,q2,f0,j0,j5]
       ·rcases h.highCash64 high.toHigh53 with ⟨q9,g6⟩|q9|⟨q9,g6,y6,y8⟩|⟨q9,g6,y6,y8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,q0,q2,f0,f4,j0,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q1,q2,f0,j0,y6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q1,q2,f0,j0,j5]
         ·rcases splitGap53 h.q.hp (by decide) (22) with j7|j7
          ·rcases step53 e (0) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q0,f0,f2]
           ·rcases step53 p (156) with g0|g0
            ·rcases step53 a (4) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,q0,q2,f0,q8,j0,y8,g0,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,q0,f0,j7,g3]
            ·rcases step53 w (87) with g3|g3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,hg,q0,q8,j0,j5,f2,g3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q0,q2,f0,j7,g3]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f0,q8,j7]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,f0,q8]
      ·rcases step53 p (386) with j0|j0
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 e (0) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q2,q9,j5]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q8,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q1,q2,f4,j5,j7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f8,j0,q9]
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 e (0) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q2,q9,j5]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q8,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q1,q2,f4,j5,j7]
        ·rcases step53 p (413) with j5|j5
         ·rcases step53 r (44) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,q2,f8,q9,j5,j7]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,q2,f8,q9,j5,j7,f2]
           ·rcases step53 w (88) with g0|g0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q2,q9,f2,g0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,q9,g0]
         ·rcases step53 r (44) with j7|j7
          ·rcases step53 w (86) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,f0,q8,f2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,q0,q2,q8,q9,j7,f2]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f4,q9,j7,f2]
           ·rcases step53 w (88) with g0|g0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q2,q9,f2,g0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,q9,g0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,f0,q8]
      ·rcases step53 p (386) with j0|j0
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 e (0) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q2,q9,j5]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q8,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q1,q2,f4,j5,j7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f8,j0,q9]
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 e (0) with j5|j5
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q2,q9,j5]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q8,j7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q1,q2,f4,j5,j7]
        ·rcases step53 p (413) with j5|j5
         ·rcases step53 r (44) with j7|j7
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ie,lm,high.eq,q2,f8,q9,j5,j7]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,q2,f8,q9,j5,j7,f2]
           ·rcases step53 w (88) with g0|g0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q2,q9,f2,g0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,q9,g0]
         ·rcases step53 r (44) with j7|j7
          ·rcases step53 w (86) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,f0,q8,f2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,q0,q2,q8,q9,j7,f2]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f2|f2
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f4,q9,j7,f2]
           ·rcases step53 w (88) with g0|g0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q2,q9,f2,g0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,q9,g0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,q0,q2,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,yn,lm,la,high.eq,q0,q2,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,ya,cm,lm,la,high.eq,q0,j3]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases step53 w (76) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,q7,j8,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,cm,hg,high.eq,q0,q7,g1,q2,q6]
    ·rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q7,j8,q1,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,q7,j8,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,q7,j8,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,q7,j8,q1,q6]
   ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q6,f0⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8⟩|⟨q6,f0,f4,f8,y1⟩|⟨q6,f0,f4,f8,y1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g2,q6]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q7,q8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,q0,q7,g1,q1,q2,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,q7,f4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,q7,f0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,q7,f0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,q0,q7,g1,q2,j3]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q6|q6
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q0,q7,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,q0,q7,g1,q2,j3,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,q0,q7,g1,j3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE64Bound64
section UnitStationaryG128Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,q3,q5,j4,j9,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,q3,q5,j4,j9,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q5,j4,j9,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q5,j4,j9,q7,q2,j3,g9,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j4,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j4,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j4,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j4,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j4,j9,q7,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.so,h.cz,un,ut,av,hmin,hg,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitMultiple53 hwke (by decide) (85) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,q3,q0,q2]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
      ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
       ·rcases h.bucket hg with j0|⟨j0,g8⟩|⟨j0,g8⟩|⟨j0,g8⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,q3,q5,q1,q2,q6,q8,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,q3,q5,q0,q1,q8,j0,g8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,q3,q5,q0,q1,q8,j0,g8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,q3,q5,q0,q1,q8,j0,g8]
       ·rcases splitMultiple53 hwke (by decide) (86) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hmin,hg,q3,q0,y0,y5,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,q3,q5,q0,q1,q6,q8,y0,y3,j0]
      ·rcases splitMultiple53 hwke (by decide) (96) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,q6,q8]
       ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
        ·rcases h.vCases with q9|⟨q9,g6,y6,y8,o3,o0⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,q3,q5,q0,q1,q8,j0,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q5,q0,q1,q6,q9,g6,o0]
        ·rcases splitMultiple53 hwke (by decide) (107) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,j0,q9]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j5|j5
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,q3,q5,q0,q1,q9,j5]
          ·rcases step53 k (78) with j7|j7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.cz,un,ut,hg,q3,q5,q0,q1,j5,j7]
           ·rcases splitMultiple53 h.hd (by decide) (11) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,q3,q5,q0,q1,j7,f2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,q3,q5,q0,q1,f2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hmin,q3,q5,q0,q1]
  ·rcases hp with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,q3,j4,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,hX,lmu,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases step53 w (1) with q1|q1
     ·rcases step53 e (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,un,ut,uk,hmin,ie,hs,q4,wax0,wax1,wax2,q0,q2]
      ·rcases step53 b (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.so,h.cz,re,un,ut,hmin,hs,q4,wax0,wax1,wax2,q0,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,re,un,ut,hmin,hk,q4,wax0,wax1,wax2,q0,q1,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,q4,wax0,wax1,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,q4,wax0,wax1,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hmin,hk,hL,hX,lmu,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,ie,hk,rv,lmu,xmu,q4,y,q0]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-46) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,high.eq,q4,wax0,wax1,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,q1]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·rcases splitMultiple53 hgre (by decide) (-44) with q2|q2
      ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,high.eq,q4,wax0,wax1,q1,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,hg,la,high.eq,wax0,wax1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hmin,hg,high.eq,wax0,q0,j2,f5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,hmin,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,high.eq,high.w2,q4,wax0,wax1,wax2,q7]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,wax1,wax2,q7,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,q4,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,la,high.eq,q4,j6,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,la,high.eq,q4,j6,y,q0,q7]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·rcases h.mains60 high with ⟨q2,j3⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7,g7⟩|⟨q2,j3,f1,f7,g7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,q4,j6,y,q0,q1,q2]
     ·rcases splitMultiple53 hkpe (by decide) (45) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.ha,hmin,high.eq,q4,q0,j3,q6]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,j6,y,q0,q1,j3,f1,q6,q8]
       ·rcases splitMultiple53 hrp (by decide) (-49) with j0|j0
        ·rcases splitMultiple53 h.hd (by decide) (9) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,j0,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,j6,y,q0,q1,j3,f1,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,j3,f1,q8,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,j6,y,q0,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,j6,y,q0,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,j6,y,q0,q1,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,q4,j6,y,q0,q1,j2,f6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,q7,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,la,high.eq,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,la,high.eq,high.w2,q4,y,q0,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,cm,hmin,lm,high.eq,high.w2,high.w5,q4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,lm,la,high.eq,high.w2,q4,j6,y]
theorem stG128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5369850,6915713,-4480624,-3340829,0,188332,50,0,5000000000,-3594473,20,328055,0,253589⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,q5,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases splitMultiple53 hwke (by decide) (86) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hmin,hg,q3,q5,q0,q2]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,q3,q5,q0,q2,q6]
      ·rcases splitGap53 h.q.hp (by decide) (79) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,q3,q5,q0,q6,q8]
       ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,q3,q5,q0,q8,j0]
        ·rcases step53 r (177) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,q3,q5,q0,j0,q9]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j5|j5
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,q3,q5,q0,q9,j5]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,q3,q5,q0,j5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,q3,q5,q0,q1]
  ·rcases hp with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,q3,j4,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,lmu,wax0,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hmin,hs,q4,wax0,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,q4,wax0,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,hs,hL,lmu,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hs,rv,lmu,q4,y,q0]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-46) with q0|q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,high.eq,q4,wax0,wax1,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax1,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,hmin,high.w2,high.w5,q4,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,wax1,wax2,j1,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,q4,wax0,wax1,wax2,q1,j2,f6]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,wax1,wax2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,hmin,high.w2,high.w5,q4,wax0,y7,q0]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,y7,j1,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,q4,wax0,y7,q1,j2,f6]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,y7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,y7,q7,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,y7,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,q4,j6,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,q4,j6,y,q0,q7]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,hmin,lm,high.eq,q4,j6,y,q0,q1]
    ·rcases h.mains60 high with ⟨q2,j3⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7,g7⟩|⟨q2,j3,f1,f7,g7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f9,q2]
     ·rcases splitMultiple53 hrp (by decide) (-43) with q6|q6
      ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q4,q1,j2,q6,q8]
       ·rcases splitMultiple53 hkpe (by decide) (52) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ie,high.eq,high.w2,q4,q0,q1,j2,q8,j0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,j6,y,q1,j2,f6,j0,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,j6,y,q0,q1,j2,f6,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,q4,j6,y,q0,q1,j2,f6,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q1,j2,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,q7,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,high.eq,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,hmin,la,high.eq,high.w2,q4,y,q0,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,high.w2,high.w5,q4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,high.w2,q4,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryG128Bound64
section UnitStableA3263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableA32_0_63:Rules53 .a 32 ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5,j4,j9,g5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,re,ez,ezr,q3,q5,j9,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.cz,h.pay.pole.1,un,ez,ezr,q3,q5,j9,q1]
    ·rcases step53 r (0) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q3,q5,j9,q1,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,erz,q3,q5,j9,q7,q2,q6]
      ·rcases step53 e (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,q3,q5,j9,q1,q2,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q2,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,erz,q3,q5,j9,q7,j1]
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,ez,ezr,q3,q5,j9,g5,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.so,h.pay.pole.1,un,ez,ezr,q3,q5,j9,g5,q1]
    ·rcases step53 r (0) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,un,ezr,q3,q5,j9,g5,q1,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ez,erz,q3,q5,j9,g5,q7,q2,q6]
      ·rcases step53 e (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,q3,q5,j9,g5,q1,q2,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q2,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,erz,q3,q5,j9,g5,q7,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ez,erz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ez,erz,q3,q5]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q3,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.so,h.cz,un,ut,ez,q3,j4,q0,q1]
    ·rcases h.zeros60 with ⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,uv,uk,ez,kz,j4,q0,q2]
     ·rcases step53 a (1) with q6|q6
      ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
       ·rcases step53 r (8) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,q3,j4,q0,q1,q8,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,q6,q8,j0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,kz,q3,j4,q0,q8,y3,ve]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q6,q8]
       ·rcases step53 r (8) with j0|j0
        ·rcases h.vCases with q9|⟨q9,g6,y6,y8,o3,o0⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,q3,j4,q0,q1,j0,q9]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,g6]
        ·rcases step53 w (0) with q9|q9
         ·rcases h.vCases with j5|⟨j5,o2,o8,o9,t0,o5⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,q3,j4,j0,q9,j5]
          ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
           linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,o2]
         ·rcases step53 e (0) with j5|j5
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,q3,j4,q1,j0,j5]
          ·rcases step53 k (0) with j7|j7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ez,q9,j5,j7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ez,q3,j4,q9,j5,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q3,j4,j3,f1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ez,kz,kwz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hg,q3,j4,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,q5,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,un,ut,cm,ie,ef,gr,her,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,q0]
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·rcases step53 k (-1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,re,un,ut,hk,q4,wax0,wax2,q0,q1,q2]
     ·have vr:=hv q1
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,q4,wax0,wax2,q1,f6,vr]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,hk,q4,wax0,wax2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,q4,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,ie,hk,lmu,q4,y,q0,j2]
    ·rcases nearDiv53 nuq with q2|⟨q2,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hk,lmu,y,q0,q1,j2,q2]
     ·rcases step53 w (1) with q6|q6
      ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
       ·rcases step53 k (-1) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,q6,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.cz,re,un,ut,hk,y,q1,j2,q2,j3,q6,q8,j0]
       ·have vr:=hv q8
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,q1,j2,q2,j3,q8,y3,vr]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ie,hk,y,q1,j2,q2,j3,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,ie,hk,lmu,y,q0,j2]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
      ·rcases step53 k (20) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q4,wax0,q0,q1,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,q4,wax0,wax2,q0,q2,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax2,q2,j3,g9]
     ·rcases step53 k (20) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,q1,q2]
      ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,un,ut,ya,high.eq,q4,wax0,wax2,q1,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,q1,f0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,q4,wax0,wax1,wax2]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,q4,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,q4,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,q4,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ie,lm,la,high.eq,q4,j6,y]
theorem stableA32_1_63:Rules53 .a 32 ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5,j4,j9,g5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kz,q5,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ezr,kz,q5,j9,g5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·rcases h.neg hz with q0|⟨q0,q7⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q3,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,kwz,j4,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,j4,q0,q2,f7,g9,ve]
   ·rcases splitGap53 h.q.hp (by decide) (4) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,q3,j4,q0,q7,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q7,q1,q2,ve]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,q3,j4,q0,q1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,uv,ez,kz,kwz,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,j4,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q5,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q3,q5,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,q4,wax0,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,q4,wax0,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hk,rv,lmu,q4,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hk,rv,lmu,q4,y,q0,j2]
    ·rcases nearDiv53 nuq with q2|⟨q2,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hk,lmu,y,q0,q1,j2,q2]
     ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y,q1,j2,q2,j3,q6]
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,y,q1,j2,q2,j3,q6,y2,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hk,rv,lmu,y,q0,j2]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,yn,ya,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·rcases step53 r (22) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax2,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax2,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q0,j2,f5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,q4,wax0,wax2,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,lm,high.eq,q4,wax0,wax1,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,wax0,wax1,wax2,q0,q7,g1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,wax0,wax1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,la,high.eq,high.w2,q4,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,la,high.eq,high.w2,q4,j6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,av,la,high.eq,high.w2,q4,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStableA3263
section UnitStableG12863
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableG128_0_63 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q3,q5,j4,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.oddLimit,re,un,ut,ue,yn,hmin,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,hmin,ezr,erz,hz.hw,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hmin,ez,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,uv,hmin,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,q3,q5,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,q3,q5,q0]
   ·rcases h.far1 hg more q3 with q1|q1
    ·rcases step53 k (57) with q2|q2
     ·rcases step53 r (140) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,q3,q0,q6]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,q3,q5,q0,q1,q2,q6,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,q2,q8]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
      ·rcases h.vCases with q8|⟨q8,y0,y4,y5,y9,y3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,un,ut,cm,hg,q3,q5,q0,q1,q2,q6,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,cm,hmin,hg,q3,q5,q0,q1,q8,y0,y3]
      ·rcases step53 r (158) with q8|q8
       ·rcases splitGap53 h.q.hp (by decide) (78) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,q6,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,q3,q0,q6,q8,j0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with j0|j0
        ·rcases h.bucket hg with q9|⟨q9,g6⟩|⟨q9,g6⟩|⟨q9,g6⟩
         ·rcases h.vCases with j5|⟨j5,o2,o8,o9,t0,o5⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,q3,q5,q1,q8,j0,q9,j5]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,q3,q5,q0,q1,q6,q9,j5,o2,o5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,q3,q5,q0,q1,q6,q9,g6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,q3,q5,q0,q1,q6,q9,g6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,q3,q5,q0,q1,q6,q9,g6]
        ·rcases splitGap53 h.q.hp (by decide) (87) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,j0,q9]
         ·rcases splitMultiple53 h.hd (by decide) (10) with j5|j5
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,q3,q5,q0,q1,q9,j5]
          ·rcases step53 r (193) with j7|j7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,un,ut,hg,q3,q5,q0,q1,j5,j7]
           ·rcases splitGap53 h.q.hp (by decide) (96) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j7,f2]
            ·rcases splitMultiple53 h.hd (by decide) (11) with g0|g0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,un,ut,av,cm,q3,q5,q0,q1,f2,g0]
             ·rcases step53 k (86) with g3|g3
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,q3,q5,q0,q1,g0,g3]
              ·rcases splitMultiple53 h.hd (by decide) (12) with o6|o6
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,av,cm,hg,q3,q5,q0,q1,g3,o6]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hg,q3,q5,q0,q1,o6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,hmin,q3,q5,q0,q1]
  ·rcases hp with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hmin,gr,her,q3,j4,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,q3,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,uv,cm,hmin,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,hk,hX,lmu,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,hmin,hg,hk,lmu,wax0,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,un,ut,hmin,hk,q4,wax0,wax1,wax2,q0,q1]
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,hmin,hs,q4,wax0,wax1,wax2,q1,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,un,ut,hmin,hk,q4,wax0,wax1,wax2,q0,q1,q2,q6]
      ·rcases step53 w (1) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,re,un,ut,hmin,ie,hk,q4,wax0,wax1,wax2,q0,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hmin,hk,q4,wax0,wax1,wax2,q6]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hmin,hk,q4,wax0,wax1,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,cm,hmin,hk,hL,hX,lmu,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,cm,hmin,hk,rv,lmu,xmu,q4,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,un,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,hmin,hg,la,high.eq,wax0,wax1,q0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,q4,wax0,wax1,q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (64) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hg,la,high.eq,wax0,wax1,q1,q2]
      ·rcases splitMultiple53 h.hd (by decide) (9) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,q4,wax0,wax1,q2,q6]
       ·rcases step53 r (144) with q8|q8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,hg,la,high.eq,wax0,wax1,q6,q8]
        ·rcases splitMultiple53 h.hd (by decide) (10) with j0|j0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,la,high.eq,q4,wax0,wax1,q8,j0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,j0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,un,ut,hmin,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,q4,wax0,wax1,wax2,q0,q1]
     ·rcases step53 r (101) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (50) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q2,q6]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,q4,wax0,wax1,wax2,q6,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hg,la,high.eq,wax0,wax1,wax2,q8]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,hmin,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,high.eq,high.w2,q4,wax0,wax1,wax2,j1]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·rcases step53 r (85) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hmin,hg,lm,q7,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,wax0,wax1,wax2,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q7,j1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,uv,av,hmin,lm,high.eq,high.w2,q4,wax0,y7,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,high.eq,high.w2,q4,wax0,y7,j1]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,q4,wax0,y7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,y7,q7,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,ie,lm,high.eq,q4,wax0,y7,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,hmin,lm,high.eq,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hmin,la,high.eq,q4,j6,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,hmin,la,high.eq,q4,j6,y,q0,q7]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·rcases h.mains60 high with ⟨q2,j3⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7,g7⟩|⟨q2,j3,f1,f7,g7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,av,hmin,lm,high.eq,q4,j6,y,q0,q1,q2]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hmin,lm,q4,q6]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,f1,q6,q8]
       ·rcases splitGap53 h.q.hp (by decide) (95) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q8,j0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,f1,j0,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,high.w2,q4,j6,y,q0,f1,q9]
     ·rcases step53 k (181) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hmin,lm,high.eq,q4,q0,q1,j3,q6]
      ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
       ·rcases step53 p (192) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q1,f7,q6,q8,j0]
        ·rcases step53 r (170) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hmin,lm,q4,q1,j3,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q1,q6,q8,q9]
       ·rcases splitGap53 h.q.hp (by decide) (95) with j0|j0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q4,j3,q8,j0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with q9|q9
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,j0,q9]
         ·rcases step53 w (426) with j5|j5
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,high.eq,q4,q1,f1,q9,j5]
          ·rcases splitMultiple53 h.hd (by decide) (10) with j7|j7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,j3,j5,j7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,lm,high.eq,q4,j6,y,q0,q1,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,q4,j6,y,q0,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,hmin,lm,high.eq,q4,j6,y,q0,q1,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,hmin,high.eq,high.w2,q4,j6,y,q0,q1,j2,f6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,q7,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,un,ut,cm,hmin,la,high.eq,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,hmin,lm,la,high.eq,q4,y,q0,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,cm,hmin,lm,high.eq,high.w2,high.w5,q4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hmin,lm,la,high.eq,high.w2,q4,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStableG12863
section UnitStationaryG64Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG64high0x64:Rules53 .g 64 ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,q5,j9]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q3,q5,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,q5,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q3,q5,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,q3,q5,q0]
  ·rcases hp with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,q3,j4,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hs,q4,wax0,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,q4,wax0,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hs,hL,lmu,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hs,rv,lmu,q4,y,q0]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,q4,wax0,wax2,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q4,wax0,wax2,q0,q1,j2,f6]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5,f9⟩|⟨q1,j2,f3,f5,f9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,q4,wax0,wax1,wax2,q0,q1]
     ·rcases step53 k (53) with q2|q2
      ·rcases step53 r (42) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,wax0,wax1,wax2,q0,j2,f3,q2,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,wax0,wax1,wax2,q0,f3,q2]
     ·rcases step53 k (53) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q4,wax0,q0,j2,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q0,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q0,j2]
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5,f9⟩|⟨q1,j2,f3,f5,f9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q7,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q4,wax0,wax1,wax2,q0,q7,g1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q0,q7,f3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,q7,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q0,q7,j2]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,high.w2,high.w5,q4,wax0,y7,q0]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·rcases step53 k (69) with q2|q2
       ·rcases step53 r (42) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,wax0,y7,q7,j1,q1,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,eq7,y7,j1,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,j2,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q4,wax0,y7,q1,j2,f6,q2]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·rcases step53 k (69) with q2|q2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q4,wax0,q7,q1,q2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,eq7,y7,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,y7,q7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q7,q1,j2]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,y7,q7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q7,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q4,j6,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q4,j6,y,q0,q7]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,lm,high.eq,q4,j6,y,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,j6,y,q0,q1,j2,f6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,q7,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,high.eq,q4,j6,y,q0]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,high.eq,high.w2,q4,j6,y,q7,q1,q2]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q4,q1,j2,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,q4,j6,y,q0,q7,q1,j2,f6,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,j6,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,la,high.eq,high.w2,q4,j6,y]
theorem stG64range0x64:Rules53 .g 64 ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,j4,j9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,q3,q5,j9,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,ez,q3,q5,j9,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f1,f7,g7,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,q3,q5,j9,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,q3,q5,j9,q7,q2,j3,g9,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j9,q7,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,q3,q5,j9,q7,j1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q3,q5]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,j4⟩|⟨q3,q5,j4⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q5,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,q3,q5,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,q5,q1]
    ·rcases splitGap53 h.q.hp (by decide) (34) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q1,q2]
     ·rcases h.vCases with q6|⟨q6,f0,f4,f8,y1,y2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,q3,q5,q1,q2,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hg,q3,q5,q1,q6,f0,y2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,gr,q3,q5,q0]
  ·rcases hp with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,q3,j4,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,j4,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,j4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,hs,wax0,wax1,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases step53 w (1) with q1|q1
     ·rcases step53 k (-1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hs,re,ie,hk,q1,q2]
      ·rcases step53 b (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,un,ut,ue,hs,q4,wax0,wax2,q0,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,re,un,ut,ie,hk,q4,wax0,wax2,q0,q1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hk,q4,wax0,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,q4,wax0,wax2,q0,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hk,hL,lmu,q4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hk,rv,lmu,q4,y,q0]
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
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,q4,wax0,wax2,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5⟩|⟨q1,j2,f3,f5,f9⟩|⟨q1,j2,f3,f5,f9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q2]
      ·rcases step53 a (0) with q6|q6
       ·rcases step53 r (42) with q8|q8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,j2,q2,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,wax0,wax1,wax2,q0,q6,q8]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,q4,wax0,wax1,wax2,q0,j2,f3,q6]
     ·rcases step53 b (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,q4,wax0,wax1,wax2,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q0,j2,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q2]
      ·rcases step53 k (52) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q4,wax0,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.eq,wax0,wax1,wax2,q0,j2,f3,q6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q2]
      ·rcases step53 k (52) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q4,wax0,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.eq,wax0,wax1,wax2,q0,j2,f3,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,wax0,wax1,wax2,q0,q7,g1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8⟩|⟨q0,q7,j1,j8,g2⟩|⟨q0,q7,j1,j8,g2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,lm,high.eq,high.w2,high.w5,q4,wax0,y7,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,q4,wax0,y7,q7,j1]
     ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,lm,high.eq,q4,wax0,y7,q7,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q1,j2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,y7,q7,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,q4,wax0,y7,q7,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q7,j1,j8,g2,g1⟩
   ·rcases hb2 q4 with q1|⟨q1,j2⟩|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,la,high.eq,q4,j6,y,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,la,high.eq,q4,j6,y,q0,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,q4,j6,y,q0,q1]
   ·rcases hb2 q4 with q1|⟨q1,j2⟩|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,q4,j6,y,q0,q7,g1,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,q4,j6,y,q0,q7,g1,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,j6,y,q0,q7,g1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,q7,j1⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,la,high.eq,q4,j6,y,q0]
   ·rcases h.vCases with q1|⟨q1,j2,f3,f5,f9,f6⟩
    ·rcases h.mains60 high with ⟨q2,j3⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7⟩|⟨q2,j3,f1,f7,g7⟩|⟨q2,j3,f1,f7,g7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,av,la,high.eq,q4,j6,y,q0,q7,q1,q2]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.cz,h.pay.pole.1,ut,high.eq,q4,j6,y,q0,q7,q1,j3,f1,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,lm,la,high.eq,q4,j6,y,q0,q7,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,q4,j6,y,q0,q7,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,q4,j6,y,q0,q7,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,q4,j6,y,q0,q7,q1,j2,f6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.w2,high.w5,q4,j6,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,q4,j6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryG64Bound64
