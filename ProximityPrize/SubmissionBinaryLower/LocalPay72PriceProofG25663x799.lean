import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG25663x799
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x799 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g2:=h.pay.floor;have g3:=h.pay.pos;have g5:=h.q.he.1;have g6:=h.q.he.2;have g7:=h.q.hv.1;have g9:=h.q.hc;have y0:=h.q.hL;have y1:=h.q.hi;have y2:=h.q.hr;have y3:=h.q.ha;have y4:=h.q.hX;have y5:=h.oddLimit;have y6:=h.limit;have y8:=h.cz;have y9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j6,f0⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[g9,y1,y9,y8,g3,g0,un,ue,ezr,erz,kwz,q3,q4,j6,f0]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[g5,g7,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y3,y9,y8,g2,hmin,ezr,erz,q3,q4,q8]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,av,ur,hmin,erz,q3,q4,q0,j2]
    ·linarith only[g9,y0,y4,g6,y9,y8,y6,g0,y5,un,ay,hmin,ez,ezr,q3,q4,q0,q8]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,j1]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67 with j0|j0|j0|⟨j0,f1⟩|j0|j0|j0
      ·exfalso;linarith only[q1,j0]
      ·exfalso;linarith only[q8,j0]
      ·linarith only[g9,y0,y4,g5,y1,y9,y8,y6,ut,hmin,ezr,erz,hz.hw,q3,q4,q1,j0]
      ·linarith only[g9,y0,y4,g5,g7,y9,y8,y6,y5,ut,yn,hmin,ezr,erz,q3,q4,q1,f1]
      ·linarith only[g3,g9,y0,y4,g5,g7,y3,y9,y8,ut,hmin,erz,q3,q4,q1,j1,j0]
      ·linarith only[g9,y0,y4,g5,g7,y9,y8,y6,y5,ut,yn,hmin,ezr,erz,q3,q4,q1,j0]
      ·linarith only[g9,y0,y4,g5,g7,y9,y8,y6,y5,ut,yn,hmin,ezr,erz,q3,q4,q1,j0]
     ·rcases h.zero67 with j0|j0|j0|⟨j0,f1⟩|j0|j0|j0
      ·exfalso;linarith only[q1,j0]
      ·exfalso;linarith only[q8,j0]
      ·linarith only[g9,y0,y4,g5,y1,g7,y9,y8,ut,hmin,ezr,erz,q3,q4,q1,q2,j0]
      ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,ut,ue,hmin,erz,q3,q4,q1,q2,f1]
      ·linarith only[g9,y0,y4,y1,g7,y2,y3,y9,y8,ut,hmin,erz,q3,q4,q1,j1,j0]
      ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,ut,ue,hmin,erz,q3,q4,q1,q2,j0]
      ·linarith only[g3,g9,y0,y4,y1,g7,y2,y9,y8,ut,hmin,erz,q3,q4,q1,q2,j0]
    ·linarith only[g9,y0,y4,g7,y3,y9,y8,re,ut,ue,hmin,erz,q3,q4,q1,j3,j1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,ue,hmin,erz,q3,q4,q1,j2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,ut,hmin,erz,q3,q4,q1,j1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,ue,hmin,erz,q3,q4,q1,q2]
     ·linarith only[g3,g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,ue,hmin,erz,q3,q4,q1,j2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,ut,hmin,erz,q3,q4,q1,j1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,ue,hmin,erz,q3,q4,q1,q2]
     ·linarith only[g3,g9,y0,y4,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,q2]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[g5,g7,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,g2,av,hmin,ezr,erz,q3,q4,q8]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩
    ·linarith only[g9,y0,y4,g5,g7,y3,y9,y8,av,hmin,ez,ezr,erz,q3,q4,q0,q8]
    ·linarith only[g9,y0,y4,g6,y1,y9,y8,y6,g0,un,hmin,ez,ezr,q3,q4,q0,q8]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,ut,hmin,erz,q3,q4,q1,j1]
    ·linarith only[g9,y0,y4,g6,y1,g7,y9,y8,y6,g0,un,hmin,ezr,erz,q3,q4,j1]
    ·linarith only[g9,y0,y4,g7,y3,y9,y8,ut,ue,hmin,ezr,erz,q3,q4,q1,j3,j1]
    ·linarith only[g9,y0,y4,g6,y1,y9,y8,y6,g0,un,hmin,ez,ezr,q3,q4,q0,j1]
    ·linarith only[g9,y0,y4,g6,y1,y9,y8,y6,g0,un,hmin,ez,ezr,erz,q3,q4,j1]
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exfalso;linarith only[g5,g7,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,g2,av,hmin,ezr,erz,q3,q4,q8]
   ·linarith only[g9,y0,y4,g5,g7,y3,y9,y8,g0,av,hmin,ez,ezr,erz,q3,q4,q0]
  ·linarith only[g9,y0,y4,y1,y9,y8,g3,ut,uv,uk,hmin,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g2:=h.pay.floor;have g3:=h.pay.pos;have g6:=h.q.he.2;have g8:=h.q.hv.2;have g9:=h.q.hc;have y0:=h.q.hL;have y1:=h.q.hi;have y4:=h.q.hX;have y8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j6⟩|⟨q3,q4,j6⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·by_cases tt:0<T
    ·linarith only[g9,y0,y4,g6,g8,y1,h.q.hK,h.b0,h.so,y8,g2,av,uk,hmin,hg,q4,q0,(h.pay.fixed67 tt)]
    ·linarith only[g9,y0,y4,g6,g8,y1,h.q.hK,h.bi,y8,g2,av,uk,hmin,hg,lf,q4,q0,(le_of_not_gt tt)]
   ·linarith only[g9,y0,y4,g6,y1,h.q.hv.1,h.q.ha,h.b0,h.so,y8,g3,g0,av,hmin,hg,q3,q4,q0]
  ·rcases hf with q0|q0
   ·linarith only[g9,y0,y4,g6,y1,g8,h.b0,h.so,y8,g3,g0,uv,hmin,hg,q3,q4,q0]
   ·linarith only[g9,y0,y4,g6,y1,h.q.hv.1,h.q.ha,h.b0,h.so,y8,g3,g0,av,hmin,hg,q3,q4,q0]
  ·linarith only[y0,y4,g6,y1,h.b0,h.so,y8,g3,g0,uv,cm,hmin,ie,gr,her,q3,j6]
  ·linarith only[y0,y4,g6,y1,g8,h.bi,y8,g0,g2,uv,av,cm,hmin,gr,her,hw,q3,j6]
  ·linarith only[y0,y4,g6,y1,h.bi,y8,g0,g2,uv,av,cm,hmin,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g3:=h.pay.pos;have g6:=h.q.he.2;have g7:=h.q.hv.1;have g9:=h.q.hc;have y1:=h.q.hi;have y8:=h.cz;have o0:=h.b0;have o1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,g7,h.q.ha,o0,o1,y8,g3,g0,av,hmin,hg,hs,hX,lmu,wax0,wax1,q0]
    ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,uv,hmin,hg,ie,hs,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,g7,h.q.ha,o0,o1,y8,g3,g0,av,hmin,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g9,g6,y1,h.q.hv.2,o0,o1,y8,g3,g0,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,g7,h.q.ha,o0,o1,y8,g3,g0,av,hmin,hg,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,uv,hmin,hg,ie,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,q9,q7,j5,f2⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[g9,y1,h.bi,y8,g3,g0,un,uk,ue,hmin,hk,q5,wax0,wax1,wax2,q0,q1]
     ·rcases h.uCases with q2|⟨q2,j2,f3,f4,f5⟩
      ·linarith only[g9,g6,g7,o0,o1,y8,g3,g0,re,hmin,hs,q5,wax0,wax1,wax2,q1,q2]
      ·linarith only[g9,g6,y1,h.bi,y8,g3,uk,ur,hmin,hk,q5,wax0,wax1,wax2,q0,q2,j2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[g6,vr,q1]
     ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,hmin,hs,q5,wax0,wax1,wax2,q0,f2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g6,y1,g7,h.q.ha,o0,o1,y8,g3,g0,av,cm,hmin,hs,hL,hX,lmu,q5,y,q0]
   ·linarith only[g6,y1,o0,o1,y8,g3,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.floor;have g3:=h.pay.pos;have g6:=h.q.he.2;have g7:=h.q.hv.1;have g8:=h.q.hv.2;have g9:=h.q.hc;have y0:=h.q.hL;have y1:=h.q.hi;have y3:=h.q.ha;have y4:=h.q.hX;have y8:=h.cz;have y9:=h.bi;have o0:=h.b0;have o1:=h.so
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
  rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g7,g8,y3,o0,o1,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g7,g8,y3,o0,o1,hmin,hg,hw,high.eq,wax0]
   ·linarith only[g9,y4,g6,g7,o0,o1,y8,g3,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q6,q9,q7,j5⟩
    ·linarith only[g9,y0,y4,g6,y1,y3,o0,y8,g3,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[g9,y0,y4,g6,y1,o0,o1,y8,g3,um,uv,hmin,hg,high.eq,wax0,wax1,q6,q9]
   ·linarith only[g9,g6,y1,g7,o0,o1,y8,g3,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[g9,y0,g6,y1,g7,o0,o1,y8,g3,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[g9,y4,g6,y1,y9,y8,g2,uv,av,hmin,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q8]
    ·linarith only[g9,y4,g6,g7,y3,y9,y8,ut,hmin,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q9,q7]
    ·rcases h.vCases with q1|⟨q1,q8,j3,j1,j9,f9⟩
     ·rcases step53 r (1365) with q2|q2
      ·exfalso;linarith only[g6,y3,hmin,hg,lm,q6,q1,q2]
      ·rcases splitMultiple53 hkpe (by decide) (427) with j0|j0
       ·exfalso;linarith only[y1,y3,lm,high.eq,high.w2,q5,wax0,q6,q2,j0]
       ·rcases splitMultiple53 hgap (by decide) (342) with j7|j7
        ·linarith only[g9,y4,g6,y1,y9,y8,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q1,j0,j7]
        ·rcases splitMultiple53 hwke (by decide) (2226) with f6|f6
         ·rcases splitMultiple53 htri (by decide) (-1) with j8|j8
          ·exfalso;linarith only[g6,y3,lm,q6,q1,j8]
          ·exfalso;linarith only[g6,high.eq,q5,wax0,j7,f6,j8]
         ·rcases splitMultiple53 hgre (by decide) (1) with j8|j8
          ·rcases splitMultiple53 h.hd (by decide) (128) with f7|f7
           ·exfalso;linarith only[high.eq,q5,wax0,j7,f6,f7]
           ·linarith only[g9,y4,g6,y1,y9,y8,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,q7,q1,j8,f7]
          ·exfalso;linarith only[g6,y3,lm,high.eq,high.w2,q6,j8]
     ·exfalso;linarith only[g6,y1,high.w2,q9,q1,q8]
    ·linarith only[g9,y4,g7,g8,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q6,q7]
    ·linarith only[g9,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q6,q7]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[g9,y0,y4,g6,y1,y9,y8,g2,uv,av,hmin,lm,high.eq,high.w2,q5,wax0,y7,q8]
     ·linarith only[g9,y0,y4,g6,g7,y3,y9,y8,ut,hmin,high.eq,high.w2,q5,wax0,y7,q0,q9,q7]
     ·linarith only[g9,y0,y4,g6,y1,y9,y8,ut,uv,hmin,high.eq,high.w2,high.w5,q5,wax0,y7,q0,q7]
     ·linarith only[g9,y0,y4,g7,g8,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax0,y7,q0,q6,q7]
     ·linarith only[g9,y0,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax0,y7,q0,q6,q7]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[g9,y0,y4,g6,y1,y9,y8,g2,uv,av,hmin,lm,high.eq,high.w2,q5,wax1,ge8,q8]
     ·linarith only[g9,y0,y4,g6,g7,y3,y9,y8,ut,hmin,high.eq,high.w2,q5,wax1,ge8,q0,q9,q7]
     ·linarith only[g9,y0,y4,g6,y1,y9,y8,ut,uv,hmin,high.eq,high.w2,high.w5,q5,wax1,ge8,q0,q7]
     ·linarith only[g9,y0,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax1,ge8,q0,q6,q7]
     ·linarith only[g9,y0,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,wax1,ge8,q0,q6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q6⟩|q0
   ·linarith only[y0,y4,g6,y1,g7,o0,o1,y8,g3,ut,av,hmin,la,high.eq,q5,j4,y,q0]
   ·linarith only[y4,g6,y1,g7,o0,o1,y8,g3,ut,av,hmin,la,high.eq,q5,j4,y,q0,q6]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1,j9⟩|⟨q1,q8,j3,j1,j9⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[y0,y4,g6,y1,y9,y8,g2,uv,av,hmin,lm,high.eq,high.w2,q5,j4,y,q0,j2]
    ·linarith only[y0,y4,g6,g7,y3,y9,y8,ut,hmin,high.eq,high.w2,q5,j4,y,q0,q1,j3,j1]
    ·rcases h.vCases with q2|⟨q2,j2,f3,f4,f5,f8⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with j0|j0
      ·linarith only[y0,y4,g6,y1,y9,y8,ut,hmin,lm,high.eq,q5,j4,y,q0,q1,j1,q2,j0]
      ·exfalso;linarith only[g6,y3,lm,high.eq,high.w2,q8,j0]
     ·exfalso;linarith only[g6,y1,high.w2,j3,q2,j2]
    ·linarith only[y0,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,j4,y,q0,q1,q8,j1]
    ·linarith only[y0,y4,g6,g7,y9,y8,ut,hmin,ie,lm,high.eq,q5,j4,y,q0,q1,q8,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q6,q9⟩|q0
   ·linarith only[y0,y4,g6,y1,g7,o0,o1,y8,g3,ut,av,cm,hmin,la,high.eq,q5,y,q0]
   ·linarith only[g6,y1,o0,o1,y8,g3,ut,av,cm,hmin,lm,la,high.eq,q5,y,q0,q6,q9]
   ·linarith only[y0,y4,g6,g8,y9,y8,g2,ut,uv,av,cm,hmin,lm,high.eq,high.w2,q5,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y0,y4,g6,y1,o0,o1,y8,g3,ut,av,hmin,lm,la,high.eq,high.w2,q5,j4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x799
section ProofsLocalPay72PriceProofG25663x789
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x789:Rules53 .g 1024 ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g5:=h.q.he.1;have g6:=h.q.he.2;have g7:=h.q.hv.1;have g9:=h.q.hc;have y0:=h.q.hL;have y1:=h.q.hi;have y2:=h.q.hr;have y4:=h.q.hX;have y6:=h.limit;have y8:=h.cz;have y9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j6,f0⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[g9,y1,y9,y8,h.pay.pos,g0,un,ue,ezr,erz,kwz,q3,q4,j6,f0]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩
   ·linarith only[g9,y0,y4,g5,g7,h.q.hv.2,y2,y9,y8,av,ezr,erz,q3,q4,q0,q6]
   ·linarith only[g9,y0,y4,y1,y9,y8,y6,g0,ut,uv,rb,ez,ezr,q3,q4,q6]
   ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q7]
   ·rcases h.zero66 with q1|q1|q1|q1
    ·exfalso;linarith only[q0,q1]
    ·exfalso;linarith only[q6,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[g9,y0,y4,g5,y1,y2,y9,y8,y6,g0,ut,erz,hz.hw,q3,q4,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q1,j2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,g0,ut,erz,q3,q4,q7,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[g9,y0,y4,y1,g7,y9,y8,g0,un,ezr,erz,q3,q4,q7,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,g0,ut,ue,erz,q3,q4,q1,j2]
     ·linarith only[g9,y0,y4,y1,g7,y2,h.q.ha,y9,y8,g0,ut,erz,q3,q4,q7,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,g0,ut,ue,erz,q3,q4,q1,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,g0,ut,ue,erz,q3,q4,q1,q2]
   ·linarith only[g9,y0,y4,g7,h.q.ha,y9,y8,g0,re,ut,ue,erz,q3,q4,q9,q7]
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·exfalso;linarith only[g5,g7,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,j2]
     ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,g0,ut,erz,q3,q4,q7,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,q2]
     ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,q2]
   ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
    ·exfalso;linarith only[q0,q1]
    ·exfalso;linarith only[q6,q1]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q1]
    ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,q8]
    ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,g0,ut,erz,q3,q4,q7,q1]
    ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,q1]
    ·linarith only[g9,y0,y4,y1,g7,y2,y9,y8,y6,g0,ut,ue,erz,q3,q4,q1]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩
   ·linarith only[g9,y0,y4,g5,g7,h.q.hv.2,y2,y9,y8,av,ezr,erz,q3,q4,q0,q6]
   ·linarith only[g9,y0,y4,y1,y9,y8,y6,g0,ut,uv,rb,ez,ezr,q3,q4,q6]
   ·linarith only[g9,y0,y4,g5,y1,g7,y2,y9,y8,y6,g0,ut,erz,q3,q4,q7]
   ·linarith only[g9,y0,y4,g6,y1,g7,y9,y8,y6,g0,un,ezr,erz,q3,q4,q7]
   ·linarith only[g9,y0,y4,g7,h.q.ha,y9,y8,g0,re,ut,ue,erz,q3,q4,q9,q7]
   ·linarith only[g9,y0,y4,g6,y1,y9,y8,y6,g0,un,rb,ez,ezr,q3,q4,q7]
   ·linarith only[g9,y0,y4,g6,y1,y9,y8,y6,g0,un,ez,ezr,erz,q3,q4,q7]
  ·linarith only[g9,y0,y4,g5,g7,y2,y9,y8,g0,ut,rb,ez,erz,q3,q4]
  ·linarith only[g9,y0,y4,g6,y1,y9,y8,h.pay.pos,g0,ut,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g2:=h.pay.floor;have g3:=h.pay.pos;have g6:=h.q.he.2;have g8:=h.q.hv.2;have y0:=h.q.hL;have y1:=h.q.hi;have y4:=h.q.hX;have y8:=h.cz;have y9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j6⟩|⟨q3,q4,j6⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (1023) with q1|q1
    ·linarith only[y0,y4,g6,h.q.ha,y9,y8,g0,g2,un,uk,cm,hg,ie,lf,q4,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
      ·linarith only[h.q.hc,y0,y4,g6,y1,g8,h.q.hK,y9,y8,g0,ut,lf,q4,q1,q2,j0]
      ·linarith only[h.q.hc,y0,y4,g6,y1,g8,y9,y8,g0,g2,un,av,uk,q4,q1,q2,j0]
     ·linarith only[y0,y4,g6,y1,g8,h.q.hK,y9,y8,g0,g2,ut,av,lf,q4,q0,q2,j2]
     ·linarith only[y0,y4,g6,y1,g8,h.q.hK,y9,y8,g0,g2,ut,av,lf,q4,q0,q2,j2]
     ·linarith only[y0,y4,g6,y1,g8,y9,y8,g0,g2,un,av,uk,lf,q4,q0,q2,j2]
   ·linarith only[y0,y4,g6,y1,h.q.ha,h.b0,h.so,y8,g3,g0,ut,av,cm,hg,q3,q4,q0]
  ·rcases hf with q0|q0
   ·linarith only[y0,y4,g6,y1,h.b0,h.so,y8,g3,g0,ut,cm,hg,ie,q3,q4,q0]
   ·linarith only[y0,y4,g6,y1,h.q.ha,h.b0,h.so,y8,g3,g0,ut,av,cm,hg,q3,q4,q0]
  ·linarith only[y0,y4,g6,y1,g8,h.b0,h.so,y8,g3,g0,ut,cm,gr,her,q3,j6]
  ·linarith only[y0,y4,g6,y1,g8,y9,y8,g0,g2,ut,av,cm,gr,her,hw,q3,j6]
  ·linarith only[y0,y4,g6,y1,y9,y8,g0,g2,ut,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g3:=h.pay.pos;have g6:=h.q.he.2;have g9:=h.q.hc;have y1:=h.q.hi;have y8:=h.cz;have o0:=h.b0;have o1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,h.q.ha,o0,o1,y8,g3,g0,ut,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,un,uv,hg,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,h.q.ha,o0,o1,y8,g3,g0,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,un,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g9,g6,y1,h.q.ha,o0,o1,y8,g3,g0,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,un,uv,hg,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q6,q9,q7,j5,f2⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[g9,y1,h.bi,y8,g3,g0,un,uk,ue,hk,q5,wax0,wax1,wax2,q0,q1]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[g9,g6,h.q.hv.1,o0,o1,y8,g3,g0,ut,hs,q5,wax0,wax1,wax2,q1,q2]
      ·linarith only[g9,g6,o0,o1,y8,g3,g0,re,ut,hs,q5,wax0,wax1,wax2,q0,q2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[g6,vr,q1]
     ·linarith only[g9,g6,y1,o0,o1,y8,g3,g0,hs,q5,wax0,wax1,wax2,q0,f2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g6,y1,h.q.ha,o0,o1,y8,g3,g0,ut,av,cm,hs,hL,hX,lmu,q5,y,q0]
   ·linarith only[g6,y1,o0,o1,y8,g3,g0,ut,ue,cm,hs,rv,lmu,xmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g3:=h.pay.pos;have g6:=h.q.he.2;have g7:=h.q.hv.1;have g8:=h.q.hv.2;have g9:=h.q.hc;have y0:=h.q.hL;have y1:=h.q.hi;have y3:=h.q.ha;have y4:=h.q.hX;have y8:=h.cz;have y9:=h.bi;have o0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g7,g8,y3,o0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g7,g8,y3,o0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[g9,y4,g6,g7,y3,o0,y8,g3,g0,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
    ·linarith only[g9,y0,y4,g6,g7,y3,o0,y8,g3,g0,ut,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[g9,y0,y4,g6,y1,o0,y8,g3,g0,ut,av,hg,la,high.eq,wax0,wax1,q0]
   ·linarith only[g9,g6,y1,y3,o0,y8,g3,g0,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[g9,y0,g6,y1,y3,o0,y8,g3,g0,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
    ·linarith only[g9,y4,g6,y9,y8,uv,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q6]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·exfalso;linarith only[g6,g7,g8,y3,hg,lm,q1]
     ·rcases h.vCases with q2|⟨q2,j2,f3,f4,f5,f8⟩
      ·rcases step53 k (853) with j0|j0
       ·rcases step53 a (0) with j7|j7
        ·linarith only[g9,y4,y9,y8,g0,ut,lm,high.eq,q5,wax0,wax1,wax2,q7,q1,q2,j0,j7]
        ·linarith only[g9,y4,g6,y9,y8,g0,ut,high.eq,q5,wax0,wax1,wax2,q6,q9,q7,q2,j7]
       ·linarith only[g9,y4,g6,y1,y3,y9,y8,g0,ut,high.eq,q5,wax1,wax2,q9,q7,q2,j0]
      ·linarith only[g9,y4,g6,y1,y9,y8,g0,high.eq,high.w2,q5,wax0,wax1,wax2,q7,q2,j2,f8]
    ·rcases h.vCases with q1|⟨q1,q8,j3,j1,j9,f9⟩
     ·rcases step53 k (853) with q2|q2
      ·exfalso;linarith only[g6,lm,high.eq,q5,wax0,q6,q1,q2]
      ·linarith only[g9,y4,g6,y1,y3,y9,y8,g0,ut,high.eq,q5,wax0,wax1,wax2,q7,q1,q2]
     ·exfalso;linarith only[g6,y1,high.w2,q9,q1,q8]
    ·linarith only[g9,y4,g6,g7,y9,y8,g0,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q6,q7]
    ·linarith only[g9,y4,g7,g8,y9,y8,g0,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q6,q7]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
     ·linarith only[g9,y0,y4,g6,y9,y8,uv,av,ie,lm,high.eq,high.w2,q5,wax0,y7,q0,q6]
     ·linarith only[g9,y0,y4,g6,g7,y3,y9,y8,g0,ut,high.eq,high.w2,q5,wax0,y7,q9,q7]
     ·linarith only[g9,y0,y4,g6,y1,y9,y8,g0,ut,uv,high.eq,high.w2,high.w5,q5,wax0,y7,q7]
     ·linarith only[g9,y0,y4,g6,g7,y9,y8,g0,ut,ie,lm,high.eq,q5,wax0,y7,q6,q7]
     ·linarith only[g9,y0,y4,g7,g8,y9,y8,g0,ut,ie,lm,high.eq,q5,wax0,y7,q6,q7]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7⟩|⟨q0,q6,q9,q7,j5⟩|⟨q0,q6,q9,q7,j5⟩
     ·linarith only[g9,y0,y4,g6,y9,y8,uv,av,ie,lm,high.eq,high.w2,q5,wax1,ge8,q0,q6]
     ·linarith only[g9,y0,y4,g6,g7,y3,y9,y8,g0,ut,high.eq,high.w2,q5,wax1,ge8,q9,q7]
     ·linarith only[g9,y0,y4,g6,y1,y9,y8,g0,ut,uv,high.eq,high.w2,high.w5,q5,wax1,ge8,q7]
     ·linarith only[g9,y0,y4,g7,g8,y9,y8,g0,ut,ie,lm,high.eq,q5,wax1,ge8,q6,q7]
     ·linarith only[g9,y0,y4,g6,g7,y9,y8,g0,ut,ie,lm,high.eq,q5,wax1,ge8,q6,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q6⟩|q0
   ·linarith only[y0,y4,g6,y1,o0,y8,g3,g0,ut,av,yn,ya,la,high.eq,q5,j4,y,q0]
   ·linarith only[y4,g6,y1,y3,o0,y8,g3,g0,ut,av,la,high.eq,q5,j4,y,q0,q6]
   ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1⟩|⟨q1,q8,j3,j1,j9⟩|⟨q1,q8,j3,j1,j9⟩
    ·linarith only[y0,y4,g6,y9,y8,uv,av,ie,lm,high.eq,high.w2,q5,j4,y,q0,q1,q8]
    ·linarith only[y0,y4,g6,g7,y3,y9,y8,g0,ut,high.eq,high.w2,q5,j4,y,q0,j3,j1]
    ·rcases h.vCases with q2|⟨q2,j2,f3,f4,f5,f8⟩
     ·rcases step53 r (1365) with j0|j0
      ·exfalso;linarith only[g6,y3,lm,q5,q8,q2,j0]
      ·linarith only[y0,y4,g6,y1,y9,y8,g0,ut,lm,high.eq,q5,j4,y,q0,j1,q2,j0]
     ·exfalso;linarith only[g6,y1,high.w2,j3,q2,j2]
    ·linarith only[y0,y4,g7,g8,y9,y8,g0,ut,ie,lm,high.eq,q5,j4,y,q0,q8,j1]
    ·linarith only[y0,y4,g7,g8,y9,y8,g0,ut,ie,lm,high.eq,q5,j4,y,q0,q8,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q6,q9⟩|q0
   ·linarith only[y0,y4,g6,y1,o0,y8,g3,g0,ut,av,yn,ya,la,high.eq,q5,j4,y,q0]
   ·linarith only[g6,y1,y3,o0,y8,g3,g0,ut,av,la,high.eq,q5,j4,y,q0,q6,q9]
   ·linarith only[y0,y4,g6,g7,y3,y9,y8,g0,h.pay.floor,ut,lm,high.eq,high.w2,q5,j4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y0,y4,g6,y1,o0,y8,g3,g0,ut,av,lm,la,high.eq,high.w2,q5,j4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x789
section ProofsLocalPay71PriceProofG25663x624
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x624
