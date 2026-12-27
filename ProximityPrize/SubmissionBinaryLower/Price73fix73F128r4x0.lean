import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsPrice73fix73F128r4x0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem fix73F128r4x0:Rules53 .f 128 ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have p0:=h.q.he.2;have p1:=h.q.hv.1;have p3:=h.q.hc;have p4:=h.q.hL;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[p3,p5,h.q.hs,r2,r1,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[p3,p4,p5,p1,r2,r1,h.oddLimit,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
   ·linarith only[p1,ez,kwz,tf,q1]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
    ·linarith only[p3,p4,p5,r2,r1,un,ut,uk,ez,kz,kwz,y0,q0]
    ·rcases h.neg hz with q3|⟨q3,y3⟩
     ·rcases h.vCases with q4|⟨q4,y6,o6,t4,x8,w0⟩
      ·rcases h.zeros60 with ⟨q8,y9⟩|⟨q8,y9⟩|⟨q8,y9,t1,t8⟩|⟨q8,y9,t1,t8⟩|⟨q8,y9,t1,t8⟩|⟨q8,y9,t1,t8⟩|⟨q8,y9,t1,t8⟩
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,uk,y0,q1,q0,q4,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·rcases step53 w (0) with q7|q7
         ·linarith only[p3,p4,h.q.he.1,p5,r2,r1,k5,ut,y0,q1,q0,q4,q7]
         ·linarith only[p3,p4,p1,h.b0,r4,r1,k5,ut,ay,ez,y0,q1,y9,q6,q7]
        ·rcases step53 w (0) with q7|q7
         ·linarith only[p3,p4,p5,r2,r4,r1,k5,ut,y0,q1,q0,q4,q7]
         ·rcases step53 k (0) with y1|y1
          ·linarith only[p3,p4,p1,h.b0,r4,r1,k5,ut,ez,tf,y0,q7,y1]
          ·linarith only[p3,p4,p0,p5,r2,r1,k5,ut,tf,y0,q4,q7,y1]
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,k5,ut,tf,y0,q4,y9,t1]
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,k5,ut,tf,y0,q4,y9,t1]
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,k5,ut,tf,y0,q4,y9,t1]
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,k5,ut,tf,y0,q4,y9,t1]
       ·linarith only[p3,p4,p0,p5,r2,r4,r1,k5,ut,tf,y0,q4,y9,t1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[p3,p4,p5,r2,r1,k5,tf,y0,q3,q4,t4,w0,ve]
     ·rcases h.vCases with q4|⟨q4,y6,o6,t4,x8,w0⟩
      ·linarith only[p3,p4,p5,r2,r1,un,ut,y0,q1,q0,q3,y3,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       rcases splitGap53 h.q.hp (by decide) (16) with q8|q8
       ·linarith only[tf,y3,q4,ve,q8]
       ·linarith only[p3,p4,h.q.he.1,p5,r2,r1,k5,y0,q0,q3,q4,w0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o2,y5⟩|⟨o2,y5⟩
  ·rcases hf with q1|q1
   ·rcases more (by omega) with q0|q0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,y5,q1,q0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,o2,y5,q0]
   ·rcases more (by omega) with q0|q0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,o2,y5,q0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,o2,y5,q0]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,o2,y5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.1;have p3:=h.q.hc;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[p3,k9,p5,r2,r4,r1,un,ut,av,hg,ie,hk,hL,wax0,wax1,q1]
    ·linarith only[p3,p5,r2,r4,r1,un,ut,uv,hg,ie,hk,hL,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[p3,k9,p5,r2,r4,r1,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q1]
    ·linarith only[p3,p5,r2,r4,r1,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[p3,k9,p5,r2,r4,r1,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
     ·linarith only[p3,h.q.he.2,r2,r4,r1,un,ut,hg,ie,hk,wax0,wax1,wax3,q1,q0]
     ·linarith only[p3,k9,p5,r2,r4,r1,un,ut,ie,hk,q2,wax1,wax3,q0]
   ·linarith only[p3,k9,p5,h.q.hs,r2,r4,r1,un,ut,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[k9,p5,h.q.ha,r2,r4,r1,un,ut,cm,ie,hs,rv,lmu,q2,y,q1]
   ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
    ·linarith only[p5,r2,r4,r1,un,ut,uv,cm,ie,hk,lmu,q2,y,q1,q0]
    ·rcases h.bucket hg with q3|⟨q3,y3⟩|⟨q3,y3⟩|⟨q3,y3⟩
     ·linarith only[q2,q3]
     ·linarith only[k9,p5,h.q.hs,r2,r4,r1,un,ut,hk,rv,q2,y,q0,q9,y3]
     ·linarith only[k9,p5,h.q.hs,r2,r4,r1,un,ut,hk,rv,y,q0,q9,q3,y3]
     ·linarith only[p5,h.q.hr,r2,r4,r1,un,ut,cm,ie,hk,rv,y,q1,q0,y3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have k9:=h.q.he.1;have p1:=h.q.hv.1;have p3:=h.q.hc;have p4:=h.q.hL;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,o0⟩|⟨q2,o0⟩|⟨q2,o0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[p1,h.q.hv.2,h.q.ha,h.b0,r4,hg,hw,high.eq,wax0]
   ·linarith only[p1,h.q.hv.2,h.q.ha,h.b0,r4,hg,hw,high.eq,wax0]
   ·linarith only[p3,p1,h.b0,r4,r1,un,ut,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·linarith only[p3,p4,p1,h.b0,r4,r1,un,ut,av,hg,la,high.eq,wax0,wax1,q1]
    ·rcases h.highCash64 high with ⟨q0,q9⟩|q0|⟨q0,q9,o7,o9⟩|⟨q0,q9,o7,o9⟩
     ·linarith only[p3,p4,k9,p5,r2,r4,r1,av,ie,high.eq,q2,wax0,wax1,q1,q0]
     ·linarith only[p3,p4,k9,p5,r2,r1,un,ut,ie,high.eq,q2,wax0,wax1,q1,q0]
     ·linarith only[p3,p4,k9,p5,r2,r4,r1,k5,ut,hg,ie,high.eq,wax0,wax1,q9]
     ·linarith only[h.q.he.2,p1,h.q.hv.2,h.b0,r4,hg,hw,high.eq,wax0,o7]
   ·linarith only[p3,k9,p5,r2,r4,r1,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[p3,p4,p1,h.b0,r4,r1,un,ut,av,hg,ie,high.eq,wax0,wax2,q1]
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases step53 a (0) with q3|q3
      ·linarith only[p3,p4,k9,p5,r2,r1,un,ut,high.eq,q2,wax0,wax2,q1,q0,q3]
      ·rcases step53 k (83) with q4|q4
       ·linarith only[p3,p4,p1,h.b0,r4,r1,un,ut,ie,q2,wax0,wax2,q1,q4]
       ·linarith only[p3,p4,k9,p5,r2,r1,un,ut,high.eq,q2,wax0,wax2,q0,q3,q4]
     ·linarith only[p3,p4,p5,r2,r4,r1,k5,hg,ie,high.eq,wax0,wax2,q0,q9,o8]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3,t5⟩|⟨q1,q5,y2,o3,t5⟩
    ·linarith only[p3,p5,r2,r1,uv,av,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q1]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
     ·linarith only[p3,h.q.he.2,p1,h.q.ha,r2,r1,k5,ut,hg,lm,high.w2,wax0,wax1,wax2,q0]
     ·rcases h.vCases with q3|⟨q3,y3,x9,w9,u0,w1⟩
      ·linarith only[p3,k9,p5,r2,r1,k5,ut,high.eq,q2,wax0,wax1,wax2,q5,q0,q3]
      ·linarith only[p3,p5,r2,r1,k5,ie,high.eq,q2,wax0,wax1,wax2,q0,q3,y3,w1]
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·linarith only[p3,p5,h.q.ha,r2,r1,k5,ut,lm,high.eq,q2,wax0,wax1,wax2,q5,q0]
     ·linarith only[h.q.he.2,p5,high.w2,y2,q0,q9]
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[p1,ay,ie,lm,high.eq,q5,q3]
      ·rcases step53 k (106) with q4|q4
       ·linarith only[p3,r2,r1,k5,ut,ya,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q4]
       ·linarith only[p3,k9,p5,r2,r1,k5,ut,hg,high.eq,wax0,wax1,wax2,q5,q0,q4]
     ·linarith only[ie,high.w2,q5,q0,q9]
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[p1,ay,ie,lm,high.eq,q5,q3]
      ·rcases step53 k (106) with q4|q4
       ·linarith only[p3,r2,r1,k5,ut,ya,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q3,q4]
       ·linarith only[p3,k9,p5,r2,r1,k5,ut,hg,high.eq,wax0,wax1,wax2,q5,q0,q4]
     ·linarith only[ie,high.w2,q5,q0,q9]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[p3,p4,k9,p5,r2,r1,un,ut,ie,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[p3,p4,k9,p5,r2,r1,un,ut,ie,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[p4,k9,p5,r2,r4,r1,un,ut,av,ie,lm,high.eq,q2,o0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[p4,k9,p5,r2,r4,r1,un,ut,av,ie,lm,high.eq,q2,o0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[p4,k9,p5,r2,r4,r1,un,ut,av,ie,lm,high.eq,q2,o0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPrice73fix73F128r4x0
section ProofsBranchF128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
namespace _F782_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iR:=a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 5618007 v3)) (m 6667555 (s v4 v5))) (m (-12284962) v6)) (m (-2095471) (s v7 v5))) (m 2143674 v8)
def iS:=a (a (a (a (a (a (m 67103848 (s v0 v1)) (m 28548717 v1)) (m (-37845610) v2)) (m 5713127 v3)) (m 24868432 (s v4 v5))) (m (-10310571) v6)) (m (-11425853) (s v7 v5))
def iT:=m 4 (a (s v3 v4) v7)
def iU:=s (s (m 3 v4) (m 2 v16)) v6
def iV:=a (a v3 v14) (m 2 v6)
def iW:=a (s (s v7 v4) v14) (m 2 v6)
def iX:=s (s v4 v16) v6
def iY:=a (a v0 v5) (m 2 v2)
def iZ:=a (a v2 v7) (m 2 v4)
def j0:=s v4 v6
def j1:=a (a iS (m (-6233022) (s (a (s v14 v15) (m 2 v9)) (m 2 v5)))) (m 1256697 v8)
def j2:=m 5000000000 v9
def j3:=a (s (s v7 (m 2 v4)) v14) (m 3 v6)
def j4:=m 2 v13
def j5:=s v14 v15
def j6:=a (a (s (m 2 v2) v4) z1) v3
def j7:=a (s (s v2 v0) v4) (m 2 v1)
def j8:=a (s (m 4 v2) (m 3 v0)) v1
def j9:=s (a (m 3 v6) v2) (m 2 v0)
def ja:=s (a (m 3 v3) v1) (m 2 v0)
def jb:=m 4 (a (k 21) z1)
def jc:=m 3 v13
def jd:=m 2 (n (k 24))
def je:=s (s v1 v6) v2
def jf:=m 20 v10
def jg:=s (m 2 v3) v7
def jh:=s (a (a (s (m 2 v4) v7) z1) v6) v14
def bP:=T (a (a (a (a iR j2) jf) (m 332640 v11)) (m 119090 v12)) z0
def e:=L z0 v8
def f:=L z0 v0
def N:=L z0 v2
def c:=L v1 v0
def b:=L z0 v10
def g:=L z0 v5
def d:=L (m 2 v5) v9
def g4:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def ey:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eK:=L (m 2 v2) (a v3 v0)
def f7:=E (a (s v3 v4) v7) z0
def x:=L z0 v11
def eM:=L z0 v12
def r:=L (n v13) v11
def bd:=L z0 v6
def eh:=L z0 v4
def i:=L (k 128) v13
def eO:=L v13 iT
def eP:=L (m (-9) iT) v12
def d8:=L z0 v1
def gC:=L (a (a v3 v0) v1) z1
def gI:=L z0 (a (a v2 v4) v0)
def gM:=L (s (a v2 v4) v3) (m 2 (n z1))
def o:=L v6 z1
def j:=L j8 jg
def h0:=L v5 (a v3 v0)
def bv:=L iT (n v13)
def cf:=L (m 11 iT) v12
def er:=L (m 2 (a (n z1) z1)) (s (a v3 v7) v6)
def t:=L v2 z0
def dL:=L (k 2) v9
def w:=L z0 v9
def hT:=L v14 (a z1 j5)
def i3:=L v3 (s v14 (m 2 v7))
def f0:=L j5 (m 2 z0)
def dM:=L v7 z0
def f1:=L (a z0 z1) v7
def iq:=L (a (s v14 (m 2 v7)) z1) v3
def ir:=L (a v4 (m 2 v7)) (m 2 v14)
def cx:=L z0 v7
def bw:=E v2 z1
def it:=L (k 4) jg
def bx:=L v5 z0
def f2:=E v6 z0
def g0:=L z0 (a (a v3 v7) v0)
def g1:=L v7 (n z1)
def iu:=L v0 (a v1 v3)
def iv:=E v0 z1
def iw:=E v2 z0
def ix:=L (s (a v1 v3) v2) (m 2 z0)
def iy:=L (m 2 (a z0 z1)) (s (a v3 v7) v6)
def b2:=T (a (a (a (a (a (a iR (m 16400447 v6)) j2) (m (-4903215) v15)) jf) (m 332640 v11)) (m 119090 v12)) z0
def I:=L (a v2 v5) z1
def b9:=L (a v2 (m 3 v5)) v14
def cg:=L v13 v15
def y:=L (a v0 v2) v6
def es:=L (s (m 11 iT) (m 15 v13)) v12
def iz:=L (s (m 2 v15) v0) v4
def g2:=L (a v14 (m 2 v15)) (a v3 (m 2 v7))
def b0:=T (a (a (a (a (a (a iR (m 16400447 v6)) j2) (m (-4903215) v14)) jf) (m 332640 v11)) (m 119090 v12)) z0
def bR:=L v13 v14
def iA:=L (s (a (m 2 v14) v4) v0) (a (m 2 v3) (m 2 v7))
def et:=L (s v14 v13) v8
def iB:=L v14 v4
def f3:=L (a v13 v6) v4
def iC:=L z0 iT
def dN:=L (m (-15) v13) v12
def A:=E v3 (s v4 v7)
def iD:=L v16 v13
def eu:=L (m (-10) v13) v12
def ev:=L (m 4 (s (s (a v14 (m 2 v15)) v7) v4)) v16
def iE:=L v15 v13
def bk:=L (s (m 4 v14) (m 2 (a v4 v0))) v15
def iF:=L v16 j4
def bz:=L j4 v11
def dd:=L (m (-2) v13) v12
def iG:=L v15 j4
def g3:=L (s v16 v13) v11
def iH:=L v16 jc
def b3:=L (m 6 v13) v12
def cy:=L (s v15 v13) v11
def cQ:=L v15 jc
def iI:=L j0 (m 2 (k 31))
def cR:=E v14 v13
def iJ:=L (m 2 (a (k 31) z1)) j0
def ew:=L v13 (m 16 (k 8))
def bS:=L (m 16 (a (k 8) z1)) v13
def iK:=L j0 (m 2 (k 35))
def iL:=L (m 2 (a (k 35) z1)) j0
def f4:=L v13 (m 16 (k 9))
def dO:=L (m 16 (a (k 9) z1)) v13
def iM:=L j0 (m 2 (k 39))
def iN:=L (m 2 (a (k 39) z1)) j0
def dP:=L v13 (m 16 (k 10))
def ez:=L (m 16 (a (k 10) z1)) v13
def iO:=L j0 (m 2 (k 43))
def iP:=L (m 2 (a (k 43) z1)) j0
def iQ:=L v13 (m 16 (k 11))
def cS:=L (m 16 (a (k 11) z1)) v13
def g5:=L j0 (m 2 (k 47))
def g6:=L (m 2 (a (k 47) z1)) j0
def g7:=L v13 (m 16 (k 12))
def g8:=L (m 16 (a (k 12) z1)) v13
def g9:=L j0 (m 2 (k 51))
def ga:=L (m 2 (a (k 51) z1)) j0
def f5:=L v13 (m 16 (k 13))
def gb:=L (m 16 (a (k 13) z1)) v13
def f6:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def co:=L (m 2 v2) v4
def d3:=L (m 4 v13) v11
def d4:=L (m 30 v13) v12
def bu:=L z0 v14
def f8:=L (s v15 v13) v8
def bQ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gc:=L j4 v15
def gd:=L (a (m (-6) v13) (m 5 v16)) v12
def f9:=L j4 v14
def eb:=L (a (m (-6) v13) (m 5 v15)) v12
def gf:=L v15 (s (m 4 v14) v13)
def gg:=L (k 128) v0
def gh:=L (m 2 v0) v1
def gi:=E v1 v0
def eL:=L (m 4 v14) v11
def gj:=E v8 v14
def gk:=E v14 jc
def ec:=L (m 4 v13) v8
def cp:=L (a v0 v2) z1
def fa:=L j8 (s (m 2 v3) v5)
def fb:=L (k 128) v6
def fc:=L v6 v8
def fd:=L (a v4 z1) v5
def fe:=E v5 (s (a (m 2 v8) v7) v4)
def gl:=E (m 4 (a (s v3 v4) v5)) (m 0 v6)
def gm:=E (m 4 (a (s v3 v4) v5)) (m 1 v6)
def cq:=L (a v6 v1) (a (a (s (s (a jg (m 3 v0)) (m 4 v2)) v1) v14) v0)
def ff:=L (a v4 z1) v7
def bi:=E v7 (s (a (m 2 v15) v14) v4)
def fg:=E iT j4
def fh:=L (m 0 v13) v12
def fi:=E iT jc
def fj:=L (m (-13) v13) v12
def fk:=E iT (m 4 v13)
def V:=E iT (m 5 v13)
def W:=L (m (-3) v13) v12
def dJ:=G (m 2 (s (m 3 v4) (m 2 v15))) (a (m 3 (s v14 v0)) v6)
def b4:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def d5:=E v15 v13
def B:=E iT (m 6 v13)
def D:=L (m (-12) v13) v12
def ed:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def cr:=L (k 2) j9
def ee:=L v3 z1
def ef:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gn:=L (s j6 v5) ja
def fl:=E v1 z1
def eg:=E v5 z1
def fm:=L jh z0
def fo:=L j9 z1
def fp:=L (m 5 v7) (a (a (s (a (m 4 v15) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fq:=L (m 7 v13) iT
def fr:=L (m (-9) v13) v12
def fs:=L (m 8 v13) iT
def go:=E v15 j4
def gp:=E v8 v15
def d6:=L (m (-6) v13) v12
def gq:=E v15 jc
def gr:=L (m 4 v13) v15
def ft:=T (a (a (a (a (a (a iS (m (-6233022) (s (a (s v13 v14) (m 2 v9)) (m 2 v5)))) (m 1256697 v8)) j2) jf) (m 791655 v11)) (m 69814 v12)) z0
def gs:=L (s v13 v14) (a (m 2 v4) (m 2 v0))
def d7:=L v6 v4
def gu:=L (s v13 v14) v13
def gv:=E v13 z1
def ei:=L (k 2) v4
def eN:=T (a (a (a (a j1 j2) jf) (m 791655 v11)) (m 69814 v12)) z0
def b1:=L j5 (a (m 2 v4) (m 2 v0))
def fu:=L (a (a v6 v0) v2) z1
def l:=L j5 v14
def cd:=E v14 z1
def h:=T (a (a (a (a (a (a j1 (m 50 v6)) j2) (m (-5260980) v16)) jf) (m 791655 v11)) (m 69814 v12)) z0
def bH:=L (s v16 v13) v8
def gw:=L v16 v4
def J:=L v13 v16
def fv:=L v6 (s (a (s (s (a jg (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fw:=L v7 v4
def gx:=L (s (m 2 v16) v0) v4
def gy:=L (a (m 2 v16) v14) (a v7 v4)
def fx:=L v17 v13
def ej:=L (m 4 (s (s (a v14 (m 2 v16)) v7) v4)) v17
def cM:=L (s (m 4 v16) (m 2 (a v4 v0))) v17
def fy:=L v17 j4
def dK:=L (s v17 v13) v11
def ek:=L v17 jc
def fz:=L v14 (a (a (m 2 v4) v0) z1)
def gz:=L v7 (k 42)
def z:=E v16 v13
def gA:=L (a (k 42) z1) v7
def bI:=L v1 z0
def eQ:=L j5 (m 2 z1)
def eR:=L (m 2 (a z1 z1)) j5
def fA:=L (a z0 z1) v1
def eS:=L j4 v16
def ce:=L (a (m (-6) v13) (m 5 v17)) v12
def gB:=L v17 (s (m 4 v16) v13)
def cN:=L (m 4 v16) v11
def d9:=L (m 4 v16) v17
def fB:=E v8 v16
def da:=E v16 jc
def q:=E v7 (s (a (m 2 v16) v14) v4)
def fC:=L iV (m 4 (k 21))
def gD:=L iU (m 2 (k 6))
def gE:=L (m 2 (a (k 6) z1)) iU
def fD:=L jb iV
def fE:=L (m 2 (a z0 z1)) j5
def gF:=L iU (m 2 (k 7))
def fF:=L (m 2 (a (k 7) z1)) iU
def gG:=L iV (m 4 (k 25))
def el:=L v14 z1
def gH:=L iW (m 4 (k 22))
def db:=E v3 (s (a (m 2 v6) v5) v1)
def gJ:=E v6 v4
def eT:=E (m 4 (a (s v0 v1) v3)) (m 5 v4)
def gK:=L (m 2 (a (k 7) z1)) (s (s (m 3 v1) (m 2 v6)) v2)
def fG:=L iY (m 4 (k 25))
def gL:=L (m 4 (a (k 22) z1)) (a (s (s v3 v1) v5) (m 2 v2))
def cO:=L (k 2) v14
def fH:=L v5 z1
def fI:=L j8 (s (m 2 v3) v6)
def fJ:=L v7 v9
def fK:=E v6 (s (a (m 2 v9) v8) v4)
def fL:=E (m 4 (a (s v3 v4) v6)) (m 5 v7)
def gN:=L (m 16 (a (k 8) z1)) v7
def gO:=L (a (a v3 v8) (m 2 v5)) (m 4 (k 25))
def fM:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def eU:=L iW (m 4 (k 21))
def dc:=L v2 z1
def eV:=L v4 v6
def fN:=L (k 4) (s (m 2 v0) v3)
def fO:=L jb (a (s (s v3 v1) v5) (m 2 v2))
def eW:=L v1 z1
def gP:=E v3 v2
def gQ:=L (m 2 (a (k 7) z1)) (s (s (m 3 v0) (m 2 v3)) v1)
def gR:=L (s (s v0 v3) v1) jd
def gS:=L v2 (m 16 (k 9))
def fP:=L iU (m 2 (k 8))
def gT:=L iW (m 4 (k 24))
def gU:=L (m 4 (a (k 24) z1)) iW
def fQ:=L (m 2 (a (k 8) z1)) iU
def fR:=L iX jd
def gV:=L (s (s v4 v9) v5) jd
def gW:=L je jd
def gX:=L v4 (m 16 (k 10))
def fS:=L iW (m 4 (k 26))
def em:=E v2 (s (a (m 2 v5) v4) v0)
def en:=E v5 v3
def gY:=L (m 2 (a (k 8) z1)) (s (s (m 3 v0) (m 2 v5)) v1)
def gZ:=L (m 4 (a (k 26) z1)) j7
def fT:=L v3 (m 16 (k 11))
def fU:=L (m 4 (a (k 25) z1)) iV
def fV:=L (m 2 (a (n (k 24)) z1)) iX
def bj:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cP:=L j9 jh
def h1:=L jb iW
def h2:=L iV (m 4 (k 27))
def eo:=E (m 4 (a (s v0 v1) v3)) (m 6 v4)
def h3:=L (m 4 (a (k 27) z1)) iY
def h4:=L v4 (m 16 (k 8))
def h5:=L iV (m 4 (k 30))
def h6:=L (m 4 (a (k 30) z1)) iV
def h7:=L v6 z0
def h8:=L (a z0 z1) v6
def h9:=L (k 128) v4
def fW:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def ep:=L (k 2) ja
def ha:=L v2 (k 85)
def hb:=L v0 z0
def hc:=L (k 2) v0
def hd:=L (k 128) v5
def he:=L v5 v7
def fX:=E v4 (s (a (m 2 v7) v6) v2)
def hf:=L (s j6 v6) ja
def hg:=L (a (s (s v4 v2) v6) (m 2 v3)) (m 4 (k 21))
def be:=G (m 2 (s (m 3 v4) (m 2 v16))) (a (m 3 (s v14 v0)) v6)
def hh:=L (a (k 85) z1) v0
def hi:=L v3 (m 16 (k 8))
def hj:=L jb j7
def hk:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v6 v0)) v3)
def hl:=E v7 v5
def hm:=L (s (s v2 v7) v3) (m 2 (n (k 25)))
def hn:=L v5 (m 16 (k 9))
def eX:=L v4 z1
def cs:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v7 v0)) v4)
def ct:=E v5 (s (a (m 2 v8) v7) v3)
def cu:=E v8 v6
def cv:=E (m 4 (a (s v2 v3) v5)) (m 6 v6)
def cw:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def ho:=L (m 16 (a (k 9) z1)) v6
def hp:=L v2 (k 133)
def hq:=L (a (k 133) z1) v3
def hr:=L iW (m 4 (k 29))
def fY:=L (a (s (s v2 (m 2 v0)) v4) (m 3 v1)) (m 2 z1)
def hs:=L (m 4 (a (k 29) z1)) j7
def eY:=L v5 (s (a (m 2 v3) v0) (m 4 v1))
def eZ:=L (a (s (s v5 (m 2 v3)) v7) (m 3 v4)) (m 2 z1)
def ht:=L (s (s v3 v8) v4) (m 2 (n (k 33)))
def hu:=L iZ (m 4 (k 41))
def hv:=L je (m 2 (n (k 33)))
def hw:=L (m 4 (a (k 41) z1)) iY
def hx:=L v4 (m 16 (k 12))
def hy:=L (m 16 (a (k 12) z1)) v6
def hz:=L v2 (k 173)
def hA:=L (a (k 173) z1) v3
def hB:=L (m 16 (a (k 13) z1)) v6
def hC:=L iZ (m 4 (k 47))
def hD:=L (m 4 (a (k 47) z1)) iV
def hE:=L v13 (m 16 (k 14))
def hF:=L (s (s v3 v8) v4) (m 2 (n (k 41)))
def hG:=L iZ (m 4 (k 51))
def hH:=L je (m 2 (n (k 41)))
def hI:=L (m 4 (a (k 51) z1)) iY
def hJ:=L v4 (m 16 (k 15))
def hK:=L (m 16 (a (k 15) z1)) v13
def hL:=L v7 (k 341)
def hM:=L (a (k 341) z1) v7
def hN:=L v13 (m 16 (k 16))
def hO:=L (s (s v0 v5) v1) (m 2 (n (k 46)))
def hP:=L v3 (m 16 (k 17))
def hQ:=L (s (s v3 v8) v4) (m 2 (n (k 49)))
def hR:=L iZ (m 4 (k 61))
def hS:=L je (m 2 (n (k 49)))
def hU:=L (m 4 (a (k 61) z1)) iY
def hV:=L v4 (m 16 (k 18))
def hW:=L (m 16 (a (k 18) z1)) v6
def hX:=L v2 (k 253)
def fZ:=L j3 (m 2 z1)
def hY:=L (a (k 253) z1) v3
def hZ:=L v13 (m 16 (k 19))
def i0:=L (m 16 (a (k 19) z1)) v6
def i1:=L iZ (m 4 (k 67))
def i2:=L (m 4 (a (k 67) z1)) iV
def i4:=L v13 (m 16 (k 20))
def i5:=L (m 16 (a (k 20) z1)) v13
def i6:=L (m 16 (a (k 17) z1)) v13
def i7:=L (m 2 (a (n (k 49)) z1)) iX
def i8:=L (m 16 (a (k 16) z1)) v13
def i9:=L (m 2 (a (n (k 46)) z1)) iX
def ia:=L (m 16 (a (k 14) z1)) v13
def ib:=L (m 2 (a (n (k 41)) z1)) iX
def ic:=L (m 2 (a (n (k 33)) z1)) iX
def ie:=L iU (m 2 z1)
def ig:=L (m 2 (a z1 z1)) iU
def ih:=E v4 (s (a (m 2 v6) v5) v2)
def ii:=L (m 2 (a z1 z1)) (a (s (s v4 (m 2 v2)) v5) (m 3 v3))
def ij:=L (m 2 (a (n (k 25)) z1)) iX
def ik:=L j3 (m 2 (n z1))
def il:=L (m 2 (a (n z1) z1)) j3
def im:=L (a v0 v1) v3
def io:=L (s j6 v5) z0
def ip:=E v16 j4
def M:Int:=240
def U:Int:=120
def b5:Int:=15080364
def b6:Int:=74796264
def b7:Int:=837768
def b8:Int:=9499860
def ba:Int:=462661572
def bb:Int:=24932088
def bc:Int:=59844548262
def bf:Int:=279256
def bg:Int:=3166620
def bh:Int:=5026788
def bl:=-1427065
def bm:Int:=15000000000
def bn:Int:=357270
def bo:Int:=3906140
def bp:Int:=39313847
def bq:Int:=57466717
def br:Int:=5859210
def bs:Int:=7713478
def bt:Int:=997920
def bA:=-17139381
def bB:=-5713127
def bC:Int:=154220524
def bD:Int:=19948182754
def bE:Int:=29925203736
def bF:Int:=418884
def bG:Int:=4749930
def bJ:Int:=190882156
def bK:Int:=20068585
def bL:Int:=37398132
def bM:Int:=6431022
def bN:Int:=92702968
def bO:Int:=93488008
def bT:Int:=1330560
def bU:Int:=139628
def bV:Int:=1583310
def bW:Int:=1995840
def bX:Int:=2513394
def bY:Int:=30000000000
def bZ:Int:=476360
def ca:Int:=62120580
def cb:Int:=714540
def cc:Int:=8574696
def ch:Int:=12862044
def ci:Int:=1429080
def cj:Int:=17139381
def ck:Int:=25724088
def cl:Int:=3991680
def cm:Int:=59972567496
def cn:Int:=80102
def cz:Int:=12466044
def cA:Int:=1396280
def cB:Int:=15833100
def cC:Int:=17138579
def cD:Int:=19950135824
def cE:Int:=20000000000
def cF:Int:=25133940
def cG:Int:=354514136
def cH:Int:=454147320
def cI:Int:=61863126
def cJ:Int:=6616424
def cK:Int:=7540182
def cL:Int:=9975067912
def cT:Int:=105206428
def cU:Int:=124660440
def cV:Int:=1427595
def cW:Int:=151382440
def cX:Int:=199481827540
def cY:Int:=214191405
def cZ:Int:=224388792
def d0:Int:=39896365508
def d1:Int:=68555920
def d2:Int:=99750679120
def de:=-229866868
def df:=-2854130
def dg:Int:=10570185
def dh:Int:=106054510
def di:Int:=10714865
def dj:Int:=14709645
def dk:Int:=15426956
def dl:Int:=167073326
def dm:Int:=16854021
def dn:Int:=17138980
def dp:Int:=18699066
def dq:Int:=1953070
def dr:Int:=21429730
def ds:Int:=2513304
def dt:Int:=268408650
def du:Int:=28499580
def dv:Int:=29995363426
def dw:Int:=30853912
def dx:Int:=33776185
def dy:Int:=34277960
def dz:Int:=45241092
def dA:Int:=53316615
def dB:Int:=59850407472
def dC:Int:=60000000000
def dD:Int:=65377307
def dE:Int:=72461145
def dF:Int:=74456985
def dG:Int:=78627694
def dH:Int:=85711726
def dI:Int:=9079678
def dQ:=-51418143
def dR:Int:=10053576
def dS:Int:=114194868
def dT:Int:=12197052
def dU:Int:=1387984716
def dV:Int:=17143784
def dW:Int:=17577630
def dX:Int:=179533644786
def dY:Int:=189210028
def dZ:Int:=197052826
def e0:Int:=206210420
def e1:Int:=2142973
def e2:Int:=32726396
def e3:Int:=34277158
def e4:Int:=49864176
def e5:Int:=5713127
def e6:Int:=6233022
def e7:Int:=6333240
def e8:Int:=66875443
def e9:Int:=77764768
def ea:Int:=9974091377
def eA:Int:=14962601868
def eB:Int:=188109300
def eC:Int:=205667760
def eD:Int:=278108904
def eE:Int:=30016793156
def eF:Int:=303900864
def eG:Int:=308441048
def eH:Int:=40033820064
def eI:Int:=4987533956
def eJ:Int:=572646468
@[reducible] def c0:List FQ.C:=[p [hb,hc] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gg,gh,gi] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [iu,iv,iw,ix] [1,-1,1,1],p [eW,gP,gQ,gR,gS] [2,1,1,3,1]]
@[reducible] def c3:List FQ.C:=[p [d8,gC,gI,gM] [1,1,1,1]]
@[reducible] def c4:List FQ.C:=[p [ee,f,ef,gn,fl,eg] [2,1,1,1,-3,1],p [eW,em,en,gY,gZ,fT] [4,3,2,2,3,2],p [dc,eo,fO,h3,h4] [16,1,4,4,6],p [eW,em,en,hh,hi,hj] [2,1,2,2,2,1],p [em,en,fY,hs,fT] [1,2,2,3,2],p [em,en,fY,hO,hP] [-1,1,1,3,1],p [im,ef,io,fl,eg] [1,1,1,-5,1]]
@[reducible] def c5:List FQ.C:=[p [N,db,gJ,eT,gK,fG,gL] [12,15,10,-2,10,8,7],p [dc,eV,db,eT,fG,eg,fN,fO] [2,10,-5,2,12,-30,10,13],p [dc,eV,db,eT,gW,gX,eg,fN] [10,2,-6,1,10,3,-6,2],p [ee,g,h9,eV,fW,ep,bI,ha] [7,6,8,8,2,3,3,12],p [dc,db,eo,hv,hw,hx] [16,-4,1,8,4,6],p [dc,db,eo,hH,hI,hJ] [16,-4,1,8,4,6],p [dc,db,eo,hS,hU,hV] [16,-4,1,8,4,6],p [ee,g,fW,ih,ef,ep,ii] [80,24,7,14,3,12,17]]
@[reducible] def c6:List FQ.C:=[p [f,hd,he,fX,ep,hf,bI,hg,o] [16,6,6,-3,2,6,8,9,12],p [ee,bd,hk,fX,ef,hl,ep,hm,hn] [80,24,7,-3,3,17,12,51,17]]
@[reducible] def c7:List FQ.C:=[p [N,cp,cx,d8,fa,fb,fc,fd,fe,gl] [14,6,1,2,2,2,2,5,-1,1],p [N,cp,cx,d8,fa,fb,fc,fd,fe,gm] [14,6,1,2,2,1,2,5,-1,1],p [eX,cs,ct,cu,cv,cw,bI,ho,hp] [14,4,12,8,-3,6,6,10,12],p [cx,cs,ct,eY,cu,cv,cw,eZ,ht,hu] [24,7,4,3,30,-5,12,13,50,20],p [eX,cs,ct,cu,cv,cw,bI,hy,hz] [14,4,12,8,-3,6,6,10,12],p [f,cx,cs,ct,cu,cv,cw,bI,hB,hC] [20,36,12,36,24,-9,28,28,30,36],p [cx,cs,ct,eY,cu,cv,cw,eZ,hF,hG] [24,7,4,3,30,-5,12,13,50,20],p [cx,cs,ct,eY,cu,cv,cw,eZ,hQ,hR] [24,7,4,3,30,-5,12,13,50,20],p [eX,cs,ct,cu,cv,cw,bI,hW,hX] [14,4,12,8,-3,6,6,10,12],p [f,cx,cs,ct,cu,cv,cw,bI,i0,i1] [20,36,12,36,24,-9,28,28,30,36]]
@[reducible] def c8:List FQ.C:=[p [fH,N,d8,fI,fJ,fK,fL,gN,gO,fM] [40,40,16,16,40,-20,7,5,4,24],p [fH,N,d8,fI,fJ,fK,fL,gV,fM] [7,5,2,2,5,-3,1,1,3]]
@[reducible] def c9:List FQ.C:=[p [bP,e,f,N,c,b,g,d,g4,ey,eK,f7,x,eM] [1,2143674,7962548,1199,15675775,20,10004572084,5000000000,4572084,7712878,600,-5617407,332640,119090]]
@[reducible] def c10:List FQ.C:=[p [bP,e,r,bd,f,eh,c,b,g,d,i,g4,ey,eO,eP] [4,cc,bT,2,31850192,2398,62703100,80,40018283540,cE,207,18285938,dw,1330767,bZ],p [bP,e,r,o,f,c,j,b,h0,i,bv,cf,er,t,dL] [12,ck,cl,79988960,108116152,175543724,12565576,M,54865008,291105,4282785,ci,67430584,244576796,dC],p [bP,e,r,f,c,j,b,w,d,i,bv,cf,er,t,dM] [4,cc,bT,62701704,62701900,1200,80,19990855832,9144168,97035,cV,bZ,49139848,98274900,30850312],p [bP,e,r,o,f,N,c,j,b,w,d,i,bv,cf,f1] [4,cc,bT,49139848,13561856,4796,38131976,24571124,80,19990855832,9144168,97035,cV,bZ,42859460],p [bP,e,r,f,c,b,w,i,bv,cf,cx,bw,it,bx,f2] [4,cc,bT,62704104,62703100,80,cE,97035,cV,bZ,42859460,98279700,24571124,18288336,49139848],p [bP,e,r,f,c,b,g,d,i,bv,g0,cf,er,g1,t] [4,cc,bT,62701704,62703100,80,39981711664,cE,97035,cV,2400,bZ,49139848,dw,98279700],p [bP,e,r,bd,f,c,b,w,i,bv,cf,g1,bw,bx,iy] [4,cc,bT,2400,62704104,62703100,80,cE,97035,cV,bZ,dw,98279700,18288336,49142248]]
@[reducible] def c11:List FQ.C:=[p [bP,e,r,o,f,c,j,b,w,d,i,bv,cf,t,iq,ir] [12,ck,cl,147419544,126404488,157255388,dw,M,cm,27432504,21720835,25712515,ci,171423452,171437840,85718920],p [b0,e,r,f,c,j,b,g,d,I,i,bR,y,bv,es,iA] [12,ck,cl,90071388,157255388,dw,M,120067172624,dC,122037632,112883895,112599260,49385820,25712515,ci,85718920],p [b0,r,f,c,j,b,g,d,I,et,i,y,iB,f3,iC,dN] [12,cl,228394736,157255388,dw,M,120014568196,dC,69433204,ck,1452460,101990248,33114492,52604428,1427065,ci],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,iJ,ew] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,iL,f4] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,iN,dP] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,iP,iQ] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,g6,g7] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,f,c,j,b,g,d,I,y,A,cR,bz,b3,ga,f5] [3,bM,dD,bp,bs,60,dv,bm,dI,dx,bl,dj,bt,bn,dr,dg],p [b0,e,bd,f,f6,c,j,b,g,d,i,A,co,cR,d3,d4] [30,64310220,123464550,316004026,3597,393145664,77127586,600,299862837480,150000000000,1350,-14270650,214293703,147096450,9979200,3572700],p [ft,e,f6,c,j,b,gs,d7,g,d,ey,f7,x,eM,t] [1,1256697,1138466,37498824,1056307,20,e6,3171308,ea,eI,7139263,953351,791655,69814,19341856],p [ft,e,f,c,b,w,gu,eK,x,eM,bw,gv,bx,f2,ei,dM] [1,1256697,22835590,38555131,20,eI,e6,e5,791655,69814,26419356,e6,976535,10310571,24868432,11425853]]
@[reducible] def c12:List FQ.C:=[p [bP,e,r,f,c,j,b,w,d,hT,i,bv,cf,er,t,i3,f0] [20,42873480,6652800,251807896,282659188,30856312,400,99954279160,45720840,61700624,485175,7137975,2381800,245699240,367973252,61700624,61700624],p [b2,e,r,f,c,j,b,g,d,I,b9,i,cg,y,es,iz,g2] [1,2143674,332640,10935338,11961486,3714289,20,10007883978,5000000000,2167895,3429389,2691763,4810753,4115485,119090,cV,3429389],p [b2,e,r,f,c,j,b,g,d,I,b9,i,cg,y,bv,es,g2] [4,cc,bT,47167580,46703868,15999232,80,eH,cE,677048,dV,7626343,14674708,16461940,cV,bZ,dV],p [b0,e,f,c,j,b,g,d,I,i,bR,y,A,x,iE,eu,bk] [3,bM,22517847,bp,bs,60,eE,bm,30509408,13862250,28149815,12346455,bl,bt,di,bn,di],p [b0,e,f,c,j,b,g,d,I,i,bR,y,A,iG,bz,dd,bk] [3,bM,22517847,bp,bs,60,eE,bm,30509408,8001385,28149815,12346455,bl,di,bt,bn,di],p [b0,e,o,c,j,b,g,d,i,bR,y,A,cy,cQ,b3,bk,iI] [6,ch,dl,dG,dk,U,cm,bY,dA,dt,dH,df,bW,dE,cb,dF,dh],p [b0,e,o,c,j,b,g,d,bR,y,A,cy,cQ,b3,bk,bS,iK] [6,ch,dl,dG,dk,U,cm,bY,dt,dH,df,bW,dE,cb,dF,dA,dh],p [b0,e,o,c,j,b,g,d,bR,y,A,cy,cQ,b3,bk,dO,iM] [6,ch,dl,dG,dk,U,cm,bY,dt,dH,df,bW,dE,cb,dF,dA,dh],p [b0,e,o,c,j,b,g,d,bR,y,A,cy,cQ,b3,bk,ez,iO] [6,ch,dl,dG,dk,U,cm,bY,dt,dH,df,bW,dE,cb,dF,dA,dh],p [b0,e,o,c,j,b,g,d,bR,y,A,cy,cQ,b3,bk,cS,g5] [6,ch,dl,dG,dk,U,cm,bY,dt,dH,df,bW,dE,cb,dF,dA,dh],p [b0,e,o,c,j,b,g,d,bR,y,A,cy,cQ,b3,bk,g8,g9] [6,ch,dl,dG,dk,U,cm,bY,dt,dH,df,bW,dE,cb,dF,dA,dh],p [b0,e,f,c,j,b,g,d,I,bR,y,A,cy,cQ,b3,bk,gb] [3,bM,22517847,bp,bs,60,eE,bm,30509408,28149815,12346455,bl,bt,9716945,bn,di,144680],p [b0,f,c,j,b,g,d,I,et,i,y,A,cy,f9,eb,bk,gf] [3,22517847,bp,bs,60,eE,bm,30509408,bM,4074947,12346455,bl,bt,2858457,bn,di,7930595],p [b0,bd,f,c,j,b,g,d,i,y,A,co,f9,eb,bk,eL,gj] [3,5204652,35170225,bp,bs,60,29986283748,bm,3573294,7141803,bl,17857030,2858457,bn,1786350,bt,-6431022],p [b0,bd,f,c,j,b,g,d,et,i,y,A,co,eb,bk,eL,gk] [3,5204652,35170225,bp,bs,60,29986283748,bm,bM,729,7141803,bl,17857030,bn,1786350,bt,-2858457],p [b0,bd,f,c,j,b,g,d,et,i,y,A,co,eb,bk,eL,ec] [3,5204652,35170225,bp,bs,60,29986283748,bm,3572565,5717643,7141803,bl,17857030,bn,1786350,bt,2858457],p [b2,e,N,j,b,g,d,b9,i,cg,y,cq,ff,bi,fg,x,fh] [12,ck,420390372,95628988,M,120101515752,dC,52126920,29734470,137895572,95625976,46240156,234678620,-98367076,54080551,cl,ci],p [b2,e,r,f,c,j,b,g,d,I,b9,i,cg,y,bi,fi,fj] [4,cc,bT,47167580,46703868,15999232,80,eH,cE,677048,dV,6641,14674708,16461940,-17143784,2381609,bZ],p [b2,e,f,c,j,b,g,d,I,b9,i,cg,y,bi,fk,x,dd] [4,cc,47167580,46703868,15999232,80,eH,cE,677048,dV,4195552,14674708,16461940,-17143784,2381609,bT,bZ],p [b2,e,r,f,c,j,b,g,d,I,b9,i,cg,y,bi,V,W] [4,cc,bT,47167580,46703868,15999232,80,eH,cE,677048,dV,7023,14674708,16461940,-17143784,2381609,bZ],p [b2,e,f,c,b,I,b9,i,y,dJ,bi,b4,d5,B,x,D,dL] [108,231516792,1417517748,1692983700,2160,369473064,41437336,48906,598999900,154527520,422145224,410910400,755727588,-151686189,35925120,12861720,540000000000],p [b2,e,bd,f,c,b,w,d,i,y,bi,b4,d5,B,x,D,ed] [12,ck,11703480,145798492,eB,M,cm,27432504,5434,25116764,12565576,67430584,83969732,-16854021,cl,ci,12565576],p [b2,e,f,bu,c,b,w,d,i,dJ,bi,d5,B,x,D,cr,t] [36,77172264,383122016,82297512,564327900,720,179917702488,82297512,16302,119994240,277685208,251909196,-50562063,11975040,4287240,89383900,973901200],p [b2,e,f,c,b,w,d,i,y,dJ,bi,d5,B,x,D,fm,fo] [12,ck,188291394,eB,M,cm,27432504,5434,264049678,67430584,147426744,83969732,-16854021,cl,ci,54865008,30789422],p [b2,e,r,f,c,b,g,d,i,y,dJ,bi,b4,fp,d5,fq,fr] [12,ck,cl,157501972,eB,M,119945134992,dC,17155015,61951396,5851740,17555220,58221926,3356918,83969732,dm,ci],p [b2,e,r,f,c,b,g,d,i,y,dJ,bi,b4,fp,d5,dN,fs] [12,ck,cl,157501972,eB,M,119945134992,dC,25434556,61951396,5851740,17555220,58221926,3356918,83969732,ci,dm],p [b2,r,bd,f,c,j,b,g,d,b9,i,y,bi,b4,go,gp,d6] [6,bW,8510864,64622115,77200629,dm,U,60021135216,bY,16189240,25359388,16182046,-16189240,11908045,-15821234,-12862044,cb],p [b2,r,bd,f,c,j,b,g,d,b9,f8,i,y,bi,b4,gq,d6] [6,bW,8510864,64622115,77200629,dm,U,60021135216,bY,16189240,ch,28318578,16182046,-16189240,11908045,-15821234,cb],p [b2,r,bd,f,c,j,b,g,d,b9,i,y,bi,b4,gr,ec,d6] [6,bW,8510864,64622115,77200629,dm,U,60021135216,bY,16189240,57001856,16182046,-16189240,11908045,2959190,ch,cb],p [eN,e,r,bd,eh,c,b,b1,g,d,i,fu,ey,eO,eP,t] [4,bh,bg,31538864,bo,bC,80,bb,d0,cD,33203,4225228,d1,3199823,bf,10045372],p [eN,e,r,f,c,b,w,l,i,eO,eP,bw,cd,bx,f2,ei,dM] [4,bh,bg,dS,bC,80,cD,bb,33203,3199823,bf,cW,bb,bo,41242284,122326236,d1],p [eN,e,r,f,c,j,b,b1,g,d,i,fu,eK,g0,bv,cf] [2,bX,bV,16555458,70367341,6742921,40,cz,bD,cL,3081976,20621142,14049197,8695991,4665286,bU]]
@[reducible] def c13:List FQ.C:=[p [b2,e,f,c,j,b,g,d,I,b9,i,cg,y,A,x,iD,eu,ev] [2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,2812581,7337354,8230970,4763218,665280,e1,238180,e1],p [b2,e,f,c,j,b,g,d,I,b9,i,cg,y,A,iF,bz,dd,ev] [2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,3905608,7337354,8230970,4763218,e1,665280,238180,e1],p [b2,e,f,c,j,b,g,d,I,b9,i,cg,y,A,g3,iH,b3,ev] [2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,3668075,7337354,8230970,4763218,665280,1477693,238180,e1],p [b2,f,bu,c,j,b,g,d,b9,f8,i,y,bQ,co,g3,gc,gd,ev] [6,67048059,2425944,77200629,dm,U,60032112144,bY,19848216,ch,36837024,24692910,5997655,5735860,bW,27991074,cb,5568540],p [h,r,o,f,c,j,b,b1,g,d,I,bH,i,gw,f3,bv,es] [12,b8,91503308,55880236,394105652,d1,M,b6,119869020164,dB,179923640,b5,2999331,48051396,32222944,7923131,b7],p [h,e,r,o,f,c,b,b1,g,d,I,i,J,fv,fw,dN,gx] [2,bX,bV,14907915,7359768,71397135,40,cz,20001021466,cL,52838712,1132704,4810434,e5,11425452,bU,7666197],p [h,e,r,o,f,c,b,g,d,I,l,i,J,fv,f3,fw,dN,gy] [2,bX,bV,7241718,39958053,71397135,40,20001021466,cL,52838712,cz,18398595,14410128,e5,7666197,23891496,bU,cz],p [h,e,o,c,j,b,fz,b1,g,d,l,A,z,bz,b3,t,gA,ew] [2,bX,20621042,58994747,18115515,40,4065684,8400360,bD,cL,4065684,24804776,10521960,bV,bU,3229160,bK,6517572],p [h,e,f,eh,c,b,b1,d7,g,d,i,A,z,d3,d4,t,dM] [1,1256697,16082673,7804994,38555131,20,e6,10310521,ea,eI,60,bB,5260980,791655,69814,37845610,dn],p [h,e,o,f,N,j,b,g,d,i,A,z,d3,d4,f1,bI,eQ] [2,bX,20621042,42463019,46635016,30581559,40,bD,cL,U,49736864,10521960,bV,bU,bq,46528703,cz],p [h,e,o,f,j,b,b1,g,d,i,bQ,z,d3,d4,t,bI,eR] [6,cK,cI,184855774,cj,U,bq,bc,bE,360,cC,31565880,bG,bF,89961820,cY,bK],p [h,e,o,c,j,b,b1,d7,g,d,i,A,z,d3,d4,t,fA] [3,3770091,10862978,112496472,dn,60,dp,bK,29922274131,eA,180,cC,15782940,2374965,209442,44980910,13970059],p [h,e,o,f,c,j,b,w,l,i,A,z,d3,d4,bw,cd,bx,ei] [3,3770091,30931563,51368191,98526413,dn,60,eA,dp,180,cC,15782940,2374965,209442,44980910,dp,2929605,bq],p [h,e,N,cp,j,b,g,d,l,i,J,y,cq,ff,q,fg,x,fh] [4,bh,343492508,77361600,48802748,80,d0,cD,bb,44152650,134238032,11466804,52708888,158338012,-77640976,45042691,bg,bf],p [h,e,r,o,f,N,c,j,b,g,d,l,i,J,cq,q,fi,fj] [20,cF,cB,101003992,dY,cJ,475014036,85675728,400,cX,d2,cU,119903067,cG,cT,de,e8,cA],p [h,e,o,f,N,c,j,b,g,d,l,i,J,cq,q,fk,x,dd] [20,cF,101003992,dY,cJ,475014036,85675728,400,cX,d2,cU,84219804,cG,cT,de,e8,cB,cA],p [h,e,r,N,bu,c,b,g,d,l,i,J,cq,q,V,W,fC,gD] [32,40214304,25332960,616058368,165654880,320205248,640,319170924064,159601086592,199456704,52851369,939511368,456779472,-774852092,170924979,2234048,47038964,220920728],p [h,e,r,bd,d8,c,j,b,g,d,l,i,J,y,V,W,fC,gE] [36,dz,du,91811920,707411628,1814932320,280464024,720,359067289572,179551222416,cZ,120579785,320202632,240585864,32716671,ds,cZ,254798956],p [h,e,r,o,f,c,j,b,g,d,I,q,z,V,W,fD,ew,f0] [24,30160728,18999720,707186240,410945528,788211304,137111840,480,239738040328,119700814944,359847280,de,-333470216,91743875,1675536,229866868,149275487,149592528],p [h,e,r,o,f,c,j,b,g,d,l,q,z,V,W,fD,ew,fE] [16,20107152,12666480,171584760,154014592,465499656,cW,320,159585462032,79800543296,179923640,-183231852,-282288024,53665765,1117024,3308212,2058353,80195288],p [h,e,r,o,f,N,c,b,g,d,l,J,cq,q,V,W,bS,gF] [4,bh,bg,8777368,20706860,35593576,60732516,80,d0,cD,bb,93749688,46744004,-71676092,17658875,bf,1450925,14279288],p [h,e,r,o,f,c,j,b,b9,l,J,q,V,W,fF,gG,t,dL] [63,79171911,49874265,399543253,803273597,1931325466,497647787,1260,20507235,392680386,821044876,-384199660,151595153,4398282,192043648,28987961,373175047,314214639228],p [h,e,r,f,c,j,b,g,d,l,J,q,V,W,fF,t,el,gH] [16,20107152,12666480,316520328,546752524,70129572,320,159585462032,79800543296,99728352,77078942,43328903,12212278,1117024,123956214,325011472,163563316,20506061],p [h,e,r,o,f,N,c,j,b,w,d,l,J,q,V,W,bS,cO] [20,cF,cB,e0,dY,cJ,580220464,bJ,400,99740913770,9765350,cU,cG,de,e8,cA,114981,cT],p [h,e,r,f,c,b,w,l,J,y,q,V,W,bS,bw,cd,bx,eU] [4,bh,bg,263834940,bC,80,cD,bb,e2,149640072,-26885158,bB,bf,57287643,1742368,bO,bo,95441078],p [h,e,r,f,c,j,b,g,d,b9,l,J,q,V,W,dO,fP,gT] [28,35187516,22166340,309623180,834673220,244870448,560,279515144420,139650950768,80195288,174524616,562391088,-443285132,82443335,1954792,122143697,88435868,188565228],p [h,e,r,o,f,N,c,b,g,d,l,J,cq,q,V,W,fP,gU] [8,dR,e7,23358436,41413720,71187152,121465032,160,79792731016,39900271648,e4,184597526,bO,-138999409,35317750,558512,25656726,4352775],p [h,e,r,o,f,c,j,b,b9,l,q,z,V,W,fQ,dP,t,dL] [108,135723276,85498740,817447684,1377040452,3310843656,853110492,2160,35155260,673166376,-708321636,-1440634600,272300817,7539912,296088584,28987961,639728652,538653667248],p [h,e,r,f,c,b,g,d,l,q,z,V,W,fR,fQ,dP,t,el] [4,bh,bg,dS,bC,80,d0,cD,bb,d1,42093640,bB,bf,33577952,74820036,17532393,cW,bO],p [h,e,r,o,N,c,j,b,w,d,l,q,z,V,W,fR,dP,cO] [2,bX,bV,67923549,38503648,48561545,28548717,40,ea,976535,cz,-51368191,-44911915,11417795,bU,47302507,14179254,38902147],p [h,e,r,o,f,c,j,b,g,d,l,J,q,V,W,ez,fS,t] [12,b5,b8,18519824,155608588,369173564,bO,M,119689096524,dB,b6,191667196,-127399478,29604623,b7,31630917,52603214,80195288],p [h,e,r,f,c,b,w,l,J,y,q,V,W,ez,fS,bw,cd,bx] [4,bh,bg,263834940,bC,80,cD,bb,e2,149640072,-26885158,bB,bf,57287643,95441078,1742368,bO,bo]]
@[reducible] def c14:List FQ.C:=[p [h,e,r,o,f,N,bu,c,b,g,d,J,cq,q,V,W,cS,f0] [20,cF,cB,15328264,dY,cJ,38984712,389338308,400,cX,d2,cG,bJ,de,e8,cA,114981,cU],p [h,e,r,o,f,N,c,j,b,g,d,l,J,q,V,W,cS,fE] [20,cF,cB,e0,dY,cJ,580220464,bJ,400,cX,d2,229866868,cG,de,e8,cA,114981,cT],p [h,e,r,o,f,c,j,b,g,d,l,J,q,V,W,fU,fV,t] [15,18850455,11874825,149673448,194510735,461466955,116860010,300,149611370655,74813009340,93495330,239583995,-125126247,44913508,1047210,31630917,68246201,100244110],p [h,e,r,o,f,c,b,w,l,q,z,V,W,fU,bw,cd,bx,f4] [8,dR,e7,464248480,228389736,eG,160,39900271648,e4,-53770316,-65452792,36294285,558512,bJ,302764880,186976016,7812280,124027409],p [h,e,r,f,c,b,w,l,J,y,q,V,W,fV,bw,cd,bx,dO] [4,bh,bg,263834940,bC,80,cD,bb,e2,149640072,d1,bB,bf,bJ,1742368,bO,bo,57287643],p [h,e,o,f,cp,c,b,I,l,i,q,b4,bj,z,B,x,D,dL] [12,b5,34144384,278512064,216391484,ba,M,11718420,b6,cn,-74796264,56509354,44790934,bN,bA,b8,b7,dB],p [h,e,f,c,b,w,d,l,i,q,z,B,x,D,ed,cP,t,eU] [12,b5,267912716,ba,M,bc,br,b6,50730246,-10539468,42052824,bA,b8,b7,102896068,37335944,416811376,75975216],p [h,e,N,bu,c,b,w,d,l,q,b4,z,B,x,D,cP,h1,h2] [2,bX,65444846,10353430,77110262,40,ea,976535,cz,8873733,32167814,28269426,-4990827,bV,bU,12464810,10691343,8537054],p [h,e,bd,f,N,c,b,w,d,l,q,b4,z,B,x,D,bS,h5] [8,dR,96679568,41413720,445139184,eG,160,d0,bo,e4,39717692,186976016,121523224,-33821721,e7,558512,74704958,89581868],p [h,e,f,c,b,w,d,l,q,z,B,x,D,ed,cP,t,h6,f4] [12,b5,65312140,ba,M,bc,br,b6,-10539468,42052824,1854423,b8,b7,1595780,138636232,315511088,75975216,63232578],p [h,e,f,c,b,w,d,l,q,b4,z,B,x,D,ed,t,dO,h7] [12,b5,241284316,ba,M,bc,br,b6,14785604,101300288,bN,bA,b8,b7,89581868,48946168,cn,213308120],p [h,e,bu,c,b,w,d,l,q,b4,z,B,x,D,cP,t,dO,h8] [12,b5,ca,ba,M,bc,br,b6,14785604,39179708,bN,bA,b8,b7,151702448,145726040,cn,179678644],p [h,e,o,f,c,b,w,l,i,q,b4,z,B,x,D,bw,cd,bx] [12,b5,123726252,151702448,ba,M,dB,b6,cn,14785604,bJ,bN,bA,b8,b7,-309381304,89581868,11718420],p [h,e,f,c,b,w,d,l,i,q,z,B,x,D,cr,t,cO,cP] [36,dz,398536996,dU,720,dX,dW,cZ,240306,44356812,eD,dQ,du,ds,258038060,1047833552,eF,eJ],p [h,e,f,c,b,w,d,i,be,q,z,B,x,D,cr,t,eU,eQ] [36,dz,623031764,dU,720,dX,dW,161551254,eC,375036858,116797956,dQ,du,ds,106140616,1468582576,241966422,cZ],p [h,e,f,c,b,w,d,l,i,q,bj,z,B,x,D,cr,t,eR] [108,135723276,241200208,4163954148,2160,538600934358,52732890,1012222500,720918,-1012222500,eJ,834326712,-154254429,85498740,7539912,10585556,4097911436,339056124],p [h,e,o,f,bu,c,b,w,d,l,q,z,B,x,D,t,hq,dP] [8,dR,82484168,228389736,bo,eG,160,d0,bo,e4,-53770316,-65452792,36294285,e7,558512,302764880,bJ,159015062],p [h,e,f,c,b,w,d,l,be,q,bj,z,B,x,D,t,ez,hr] [4,bh,20706860,bC,80,bD,dq,bb,23446076,41138092,4629956,28055624,bB,bg,bf,cW,2872066,4268048],p [h,e,o,f,bu,c,b,w,d,l,q,z,B,x,D,t,hA,f5] [8,dR,82484168,228389736,bo,eG,160,d0,bo,e4,-53770316,-65452792,36294285,e7,558512,302764880,bJ,159015062],p [h,e,o,f,c,b,w,d,l,be,bj,z,B,x,D,t,hD,hE] [66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,-61234113,52249230,4607724,2497810260,132129930,109667714],p [h,e,o,f,bu,c,b,w,d,l,J,q,B,x,D,t,hK,hL] [4,bh,41242084,dS,97394148,bC,80,bD,dq,bb,223608552,-122326236,bB,bg,bf,cW,254536242,bJ],p [h,e,o,f,c,b,w,d,l,be,q,z,B,x,D,t,hM,hN] [4,bh,8777368,16800720,bC,80,bD,dq,bb,32464716,72462060,36109176,bB,bg,bf,cW,bo,5181486],p [h,e,o,f,c,b,w,d,l,q,z,B,x,D,t,fZ,hY,hZ] [12,b5,112007832,342584604,ba,M,bc,br,b6,-78702404,-94273048,52976625,b8,b7,cH,bo,280464024,233639918],p [h,e,o,f,c,b,w,d,l,be,bj,z,B,x,D,t,i2,i4] [66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,-61234113,52249230,4607724,2497810260,132129930,109667714],p [h,e,o,f,c,b,w,d,l,be,q,z,B,x,D,t,fZ,i5] [12,b5,18519824,ca,ba,M,bc,br,b6,bO,201761620,bN,bA,b8,b7,cH,bo,cn],p [h,e,o,f,c,b,w,d,l,be,q,z,B,x,D,t,i6,i7] [12,b5,18519824,ca,ba,M,bc,br,b6,bO,eC,88796828,bA,b8,b7,cH,3986242,11718420],p [h,e,f,c,b,w,d,l,be,q,bj,z,B,x,D,t,i8,i9] [4,bh,20706860,bC,80,bD,dq,bb,23446076,45406140,4629956,28055624,bB,bg,bf,cW,2872066,8536096],p [h,e,o,f,c,b,w,d,l,be,q,z,B,x,D,t,ia,ib] [12,b5,18519824,ca,ba,M,bc,br,b6,bO,eC,88796828,bA,b8,b7,cH,3986242,11718420],p [h,e,f,c,b,w,d,l,J,q,B,x,D,cr,t,cS,ic,el] [4,bh,213954916,bC,80,bD,dq,bb,e2,d1,bB,bg,bf,49880024,201262464,63654086,bJ,bO],p [h,e,f,c,b,w,d,l,q,z,B,x,D,cr,t,cS,cO,cP] [36,dz,398536996,dU,720,dX,dW,cZ,44356812,eD,dQ,du,ds,258038060,1047833552,240306,eF,eJ],p [h,e,o,c,b,w,d,l,be,q,z,B,x,D,t,cS,cO,ie] [12,b5,47038964,ba,M,bc,br,b6,dS,eC,bN,bA,b8,b7,cH,cn,ca,37507580],p [h,e,f,c,b,w,d,l,be,q,bj,z,B,x,D,t,cS,ig] [12,b5,ca,ba,M,bc,br,b6,27657748,8176980,39498156,bN,bA,b8,b7,cH,cn,17072192]]
@[reducible] def c15:List FQ.C:=[p [h,e,f,c,b,w,d,l,J,q,B,x,D,cr,t,bS,ij,el] [4,bh,213954916,bC,80,bD,dq,bb,e2,d1,bB,bg,bf,49880024,201262464,63654086,bJ,bO],p [h,e,f,c,b,w,d,l,q,z,B,x,D,cr,t,bS,cO,cP] [36,dz,398536996,dU,720,dX,dW,cZ,44356812,eD,dQ,du,ds,258038060,1047833552,240306,eF,eJ],p [h,e,f,c,b,w,d,l,be,q,bj,z,B,x,D,t,bS,ik] [12,b5,ca,ba,M,bc,br,b6,70338228,127682324,13889868,bN,bA,b8,b7,cH,cn,8536096],p [h,e,o,c,b,w,d,l,be,q,z,B,x,D,t,bS,cO,il] [12,b5,122054124,ba,M,bc,br,b6,dS,243175340,bN,bA,b8,b7,cH,cn,ca,37507580],p [h,e,f,c,b,w,d,l,i,be,q,z,B,x,D,fm,fo,t] [36,dz,94636132,dU,720,dX,dW,cZ,240306,eF,652158540,eD,dQ,du,ds,35155260,10707544,1351734416],p [h,e,r,o,f,c,b,g,d,I,l,i,q,b4,bj,z,fq,fr] [12,b5,b8,34144384,ca,ba,M,119917206428,dB,228109904,b6,10232927,-74796264,56509354,44790934,bN,cj,b7],p [h,e,r,o,f,c,b,g,d,I,l,i,q,b4,bj,z,dN,fs] [12,b5,b8,34144384,ca,ba,M,119917206428,dB,228109904,b6,22345700,-74796264,56509354,44790934,bN,b7,cj],p [h,r,o,f,c,j,b,g,d,I,l,i,q,b4,bj,ip,fB,d6] [6,bG,39924700,48199671,cY,cj,U,59867193182,bE,22644920,bL,6524194,-37398132,33967804,10969213,-6893714,-7540182,bF],p [h,r,o,f,c,j,b,g,d,I,l,bH,i,q,b4,bj,da,d6] [6,bG,39924700,48199671,cY,cj,U,59867193182,bE,22644920,bL,cK,5877726,-37398132,33967804,10969213,-6893714,bF],p [h,r,o,f,c,j,b,g,d,I,l,bH,i,q,b4,bj,ec,d6] [6,bG,39924700,48199671,cY,cj,U,59867193182,bE,22644920,bL,646468,19665154,-37398132,33967804,10969213,6893714,bF]]
@[reducible] def c16:List FQ.C:=[p [h,e,o,f,N,bu,c,j,b,g,d,l,i,J,bQ,x,fx,eu,ej] [20,cF,e0,55459142,cJ,cT,713971350,57131270,400,cX,d2,cU,283084619,cG,133750886,cB,bq,cA,bq],p [h,e,o,cp,c,j,b,b1,g,d,I,i,J,A,x,fx,eu,cM] [6,cK,cI,dT,dZ,dy,U,bL,59922313030,bE,e9,24451035,48708460,e3,bG,bK,bF,bK],p [h,e,o,f,N,bu,c,j,b,g,d,l,i,J,bQ,fy,bz,dd,ej] [20,cF,e0,55459142,cJ,cT,713971350,57131270,400,cX,d2,cU,268454342,cG,133750886,bq,cB,cA,bq],p [h,e,o,cp,c,j,b,b1,g,d,I,i,J,A,fy,bz,dd,cM] [6,cK,cI,dT,dZ,dy,U,bL,59922313030,bE,e9,17233382,48708460,e3,bK,bG,bF,bK],p [h,e,o,f,N,bu,c,j,b,g,d,l,i,J,bQ,dK,ek,b3,ej] [20,cF,e0,55459142,cJ,cT,713971350,57131270,400,cX,d2,cU,222157865,cG,133750886,cB,41633617,cA,bq],p [h,e,o,c,b,fz,b1,g,d,l,i,J,A,dK,ek,b3,cM,t,gz] [2,bX,20621042,77110262,40,4065684,8400360,bD,cL,4065684,11597943,61940100,-11426254,bV,16532205,bU,18115515,75691220,dy],p [h,e,o,cp,c,j,b,b1,g,d,J,A,dK,ek,b3,cM,t,bS] [6,cK,cI,dT,dZ,dy,U,bL,bc,bE,48708460,e3,bG,15318655,bF,bK,e9,515869],p [h,e,o,cp,c,j,b,w,l,i,J,A,ek,bz,b3,cM,bw,cd,bx] [6,cK,cI,dT,dZ,dy,U,bE,bL,37914001,198300988,e3,bq,bG,bF,bq,e9,bL,br],p [h,o,f,c,j,b,b1,d7,g,d,l,bH,i,bQ,co,dK,eS,ce,ej] [2,13109822,12726313,71397135,e5,40,3340244,7511220,bD,cL,9125800,bX,15551596,8754793,8909770,bV,10243034,bU,2281450],p [h,o,c,j,b,b1,g,d,I,bH,i,y,A,dK,eS,ce,cM,gB] [6,74060178,dZ,dy,U,bL,59922313030,bE,e9,cK,5124223,dT,e3,bG,3351702,bF,bK,13224235],p [h,o,f,c,j,b,b1,g,d,I,i,bQ,co,eS,ce,cN,d9,fB] [6,cI,10801539,cY,cj,U,bL,59854235742,bE,9687480,4190100,cC,40137170,3351702,bF,bG,2094420,-7540182],p [h,f,eh,c,b,b1,d7,g,d,bH,i,A,ce,cM,cN,da,t,dM] [1,15384533,7106854,38555131,20,e6,10310521,ea,eI,1256697,270,bB,69814,349070,791655,-558617,37845610,dn],p [h,o,f,N,j,b,g,d,bH,i,bQ,ce,cN,d9,da,f1,bI,eQ] [2,20621042,42463019,46635016,e5,40,bD,cL,bX,540,24868432,bU,bV,698140,-1117234,bq,71397135,cz],p [h,o,f,j,b,b1,g,d,bH,i,bQ,ce,cN,d9,da,t,bI,eR] [6,cI,184855774,cj,U,bq,bc,bE,cK,1620,cC,bF,bG,2094420,-3351702,89961820,cY,bK],p [h,o,c,j,b,b1,d7,g,d,bH,i,A,ce,cN,d9,da,t,fA] [3,10862978,112496472,dn,60,dp,bK,29922274131,eA,3770091,810,cC,209442,2374965,1047210,-1675851,44980910,13970059],p [h,o,f,c,j,b,w,l,bH,i,A,ce,cN,d9,da,bw,cd,bx,ei] [3,30931563,51368191,98526413,dn,60,eA,dp,3770091,810,cC,209442,2374965,1047210,-1675851,44980910,dp,2929605,bq],p [h,o,f,c,j,b,b1,g,d,I,bH,i,bQ,co,ce,cN,d9,ec] [6,cI,10801539,cY,cj,U,bL,59854235742,bE,9687480,4188480,6705024,cC,40137170,bF,bG,2094420,3351702]]
end _F782_0
private theorem _k0:FQ.allOk 1 _F782_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F782_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F782_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F782_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F782_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F782_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F782_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F782_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F782_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 13 _F782_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _F782_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F782_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F782_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F782_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F782_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F782_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 18 _F782_0.c16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperF1280x66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have p0:=h.q.he.2;have p3:=h.q.hc;have p4:=h.q.hL;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.g13 _k9 0 p3 p5 h.q.hv.1 r2 r1 un ut ezr erz kz t0 l0 y0
  ·exact FQ.g14 _k10 0 p3 p4 h.q.he.1 p5 h.q.hr r2 r1 un ut hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
   ·exact _P fun z=>FQ.f5 _k3 0 h.q.hv.1 ez kwz q1
   ·rcases h.neg hz with q0|⟨q0,q9⟩
    ·rcases h.vCases with q3|⟨q3,y3,x9,w9,u0,w1⟩
     ·rcases h.zeros60 with ⟨q4,y6⟩|⟨q4,y6⟩|⟨q4,y6,o6,t4⟩|⟨q4,y6,o6,t4⟩|⟨q4,y6,o6,t4⟩|⟨q4,y6,o6,t4⟩|⟨q4,y6,o6,t4⟩
      ·exact FQ.g14 _k10 1 p3 p4 p0 p5 r2 r4 r1 uk hmin tf y0 q1 q3 q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·exact FQ.g16 _k12 0 p3 p4 p5 r2 r4 r1 k5 ut ay hmin tf y0 q1 q3 y6 q8
       ·rcases step53 w (0) with q6|q6
        ·exact FQ.g14 _k10 2 p3 p4 p5 r2 r4 r1 k5 ut hmin tf y0 q1 q3 q6
        ·exact FQ.g14 _k10 3 p3 p4 p0 p5 h.q.hv.1 r2 r4 r1 k5 ut hmin tf y0 q6
      ·exact FQ.g15 _k11 0 p3 p4 p0 p5 r2 r4 r1 k5 ut hmin tf y0 q3 y6 o6
      ·exact FQ.g15 _k11 0 p3 p4 p0 p5 r2 r4 r1 k5 ut hmin tf y0 q3 y6 o6
      ·exact FQ.g15 _k11 0 p3 p4 p0 p5 r2 r4 r1 k5 ut hmin tf y0 q3 y6 o6
      ·exact FQ.g15 _k11 0 p3 p4 p0 p5 r2 r4 r1 k5 ut hmin tf y0 q3 y6 o6
      ·exact FQ.g15 _k11 0 p3 p4 p0 p5 r2 r4 r1 k5 ut hmin tf y0 q3 y6 o6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      exact FQ.g14 _k10 4 p3 p4 p5 r2 r1 k5 hmin tf y0 q0 q3 w9 w1 ve
    ·rcases h.vCases with q3|⟨q3,y3,x9,w9,u0,w1⟩
     ·exact FQ.g14 _k10 5 p3 p4 p5 r2 r1 un ut hmin tf kwz y0 q1 q0 q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases splitMultiple53 hwke (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f4 _k2 0 q9 q3 ve q4
      ·exact FQ.g14 _k10 6 p3 p4 h.q.he.1 p5 r2 r1 k5 hmin tf y0 q0 q3 w1 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o2,y5⟩|⟨o2,y5⟩
  ·rcases hf with q1|q1
   ·rcases more (by omega) with q0|q0
    ·exact FQ.g16 _k12 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie y5 q1 q0
    ·exact FQ.g15 _k11 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o2 y5 q0
   ·rcases more (by omega) with q0|q0
    ·exact FQ.g16 _k12 2 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie o2 y5 q0
    ·exact FQ.g15 _k11 1 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o2 y5 q0
  ·exact FQ.g15 _k11 2 h.q.hL h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her o2 y5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.1;have p0:=h.q.he.2;have p3:=h.q.hc;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k13 0 p3 p5 r2 r4 r1 un ut uv av hmin hg ie hk hL wax0 wax1 q1
    ·exact FQ.g16 _k12 3 p3 p5 r2 r4 r1 un ut uv hmin hg ie hk hL wax0 wax1 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k13 1 p3 p5 r2 r4 r1 un ut uv av hmin hg ie hk wax0 wax1 wax3 q1
    ·exact FQ.g16 _k12 4 p3 p5 r2 r4 r1 un ut uv hmin hg ie hk wax0 wax1 wax3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k13 2 p3 p5 r2 r4 r1 un ut uv av hmin hg ie hk lmu wax0 wax3 q1
    ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
     ·exact FQ.g16 _k12 5 p3 p0 r2 r4 r1 un ut hmin hg ie hk lmu wax0 wax3 q1 q0
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·exact FQ.g15 _k11 3 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 q0 q3
      ·rcases splitGap53 h.q.hp (by decide) (35) with q4|q4
       ·exact FQ.g16 _k12 6 p3 p0 r2 r4 r1 un ut hg ie hk lmu wax0 wax3 q1 q3 q4
       ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
        ·exact FQ.g15 _k11 4 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 q4 q8
        ·rcases splitGap53 h.q.hp (by decide) (39) with q6|q6
         ·exact FQ.g16 _k12 7 p3 p0 r2 r4 r1 un ut hg ie hk lmu wax0 wax3 q1 q8 q6
         ·rcases splitMultiple53 h.hd (by decide) (10) with q7|q7
          ·exact FQ.g15 _k11 5 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 q6 q7
          ·rcases splitGap53 h.q.hp (by decide) (43) with y1|y1
           ·exact FQ.g16 _k12 8 p3 p0 r2 r4 r1 un ut hg ie hk lmu wax0 wax3 q1 q7 y1
           ·rcases splitMultiple53 h.hd (by decide) (11) with y8|y8
            ·exact FQ.g15 _k11 6 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 y1 y8
            ·rcases splitGap53 h.q.hp (by decide) (47) with y4|y4
             ·exact FQ.g16 _k12 9 p3 p0 r2 r4 r1 un ut hg ie hk lmu wax0 wax3 q1 y8 y4
             ·rcases splitMultiple53 h.hd (by decide) (12) with o4|o4
              ·exact FQ.g15 _k11 7 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 y4 o4
              ·rcases splitGap53 h.q.hp (by decide) (51) with t6|t6
               ·exact FQ.g16 _k12 10 p3 p0 r2 r4 r1 un ut hg ie hk lmu wax0 wax3 q1 o4 t6
               ·rcases splitMultiple53 h.hd (by decide) (13) with o5|o5
                ·exact FQ.g15 _k11 8 p3 p5 r2 r4 r1 un ut uv ie hk q2 wax1 wax3 t6 o5
                ·exact FQ.g16 _k12 11 p3 p5 r2 r4 r1 un ut uv hg ie hk lmu wax0 wax3 q1 o5
   ·exact FQ.g15 _k11 9 p3 k9 p5 h.q.hs r2 r4 r1 un ut hmin hk rv q2 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·exact FQ.g17 _k13 3 p5 h.q.ha r2 r4 r1 un ut av cm hmin ie hs rv lmu q2 y q1
   ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
    ·exact FQ.g16 _k12 12 p5 r2 r4 r1 un ut uv cm hmin ie hk lmu q2 y q1 q0
    ·rcases h.bucket hg with q3|⟨q3,y3⟩|⟨q3,y3⟩|⟨q3,y3⟩
     ·exact _P fun z=>FQ.f2 _k1 0 hmin q2 q3
     ·exact FQ.g16 _k12 13 k9 p5 r2 r4 r1 un ut hmin ie hk rv q2 y q1 q0 y3
     ·exact FQ.g16 _k12 14 k9 p5 r2 r4 r1 un ut cm hmin ie hk rv y q1 q0 q3
     ·exact FQ.g16 _k12 15 k9 p5 r2 r4 r1 un ut cm hmin ie hk rv y q1 q0 y3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have k9:=h.q.he.1;have p3:=h.q.hc;have p4:=h.q.hL;have p5:=h.q.hi;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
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
  rcases h.bucket hg with q2|⟨q2,o0⟩|⟨q2,o0⟩|⟨q2,o0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f9 _k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 r4 hmin hg hw high.eq wax0
   ·exact _P fun z=>FQ.f9 _k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 r4 hmin hg hw high.eq wax0
   ·exact FQ.g16 _k12 16 p3 h.q.hv.1 r4 r1 un ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g16 _k12 17 p3 p4 p5 r2 r4 r1 un ut uv av hmin hg ie high.eq wax0 wax1
   ·exact FQ.g16 _k12 18 p3 p5 r2 r4 r1 un ut uv av hmin hg ie high.eq wax0 wax1 wax3
   ·exact FQ.g16 _k12 19 p3 p4 p5 r2 r4 r1 un ut uv av hmin hg ie high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3,t5⟩|⟨q1,q5,y2,o3,t5⟩
    ·exact FQ.g16 _k12 20 p3 p5 r2 r1 uv av hmin ie lm high.eq high.w2 q2 wax0 wax1 wax2 q1
    ·exact FQ.g16 _k12 21 p3 k9 p5 r2 r1 k5 ut hmin ie high.eq high.w2 q2 wax0 wax1 wax2 q5
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·exact FQ.g16 _k12 22 p3 p5 h.q.ha r2 r1 k5 ut hmin lm high.eq q2 wax0 wax1 wax2 q5 q0
     ·exact _P fun z=>FQ.f6 _k4 0 h.q.he.2 p5 high.w2 y2 q0 q9
    ·exact FQ.g16 _k12 23 p3 p5 r2 r1 k5 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q5 y2
    ·exact FQ.g16 _k12 23 p3 p5 r2 r1 k5 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q5 y2
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact FQ.g16 _k12 24 p3 p4 p5 r2 r1 un ut hmin ie lm high.eq high.w2 high.w5 q2 wax0 y7
    ·exact FQ.g16 _k12 25 p3 p4 p5 r2 r1 un ut hmin ie lm high.eq high.w2 high.w5 q2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k12 26 p4 k9 p5 r2 r4 r1 un ut av hmin ie high.eq high.w2 q2 o0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k12 27 p4 k9 p5 r2 r4 r1 un ut av cm hmin ie high.eq high.w2 q2 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k12 28 p4 k9 p5 r2 r4 r1 un ut av hmin ie high.eq high.w2 q2 o0 y
theorem planF128gapx66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.vCases with q1|⟨q1,q5,y2,o3,t5,w3⟩
   ·exact FQ.g15 _k11 10 h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz t0 l0 y0 q1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    exact FQ.g15 _k11 11 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz l0 y0 q1 q5 w3 ve vr vw
  ·rcases h.vCases with q1|⟨q1,q5,y2,o3,t5,w3⟩
   ·exact FQ.g16 _k12 29 h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.oddLimit un ut hmin ez erz t0 y0 q1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    exact FQ.g16 _k12 30 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hmin t0 y0 q1 q5 w3 ve vr vw
  ·have tf:4*(k-r+w)≤ -H:=by omega
   exact FQ.g16 _k12 31 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut hmin ez kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o2,y5⟩|⟨o2,y5⟩
  ·exact FQ.g17 _k13 4 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hmin gr her o2 y5
  ·rcases hf with q1|q1
   ·exact FQ.g17 _k13 5 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv hmin hg ef hw y5 q1
   ·exact FQ.g17 _k13 6 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin hg ef her hw y5 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have p0:=h.q.he.2;have p1:=h.q.hv.1;have p2:=h.q.hv.2;have p3:=h.q.hc;have p5:=h.q.hi;have p9:=h.oddLimit;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·exact FQ.g18 _k16 0 p3 p0 p5 p1 h.q.ha r2 r4 r1 un ut ya hmin hg hs hL wax0 wax1 q1
    ·exact FQ.g18 _k16 1 p3 p0 p2 r2 r4 r1 p9 un ut uv hmin hg hk hL wax0 wax1 q1
   ·rcases nu with q1|q1
    ·exact FQ.g18 _k16 2 p3 p0 p5 p1 h.q.ha r2 r4 r1 un ut ya hmin hg hs wax0 wax1 wax3 q1
    ·exact FQ.g18 _k16 3 p3 p0 p2 r2 r4 r1 p9 un ut uv hmin hg hk wax0 wax1 wax3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g18 _k16 4 p3 p0 p5 p1 h.q.ha r2 r4 r1 un ut ya hmin hg hs lmu wax0 wax3 q1
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases step53 w (42) with q3|q3
      ·exact FQ.g18 _k16 5 p3 p0 r2 r1 h.limit p9 un ut ya hmin hg hk lmu wax0 wax3 q1 q0 q3
      ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
       ·exact FQ.g17 _k13 7 p3 p0 r2 r4 r1 h.limit p9 un ut ya hk q2 wax1 wax3 q0 q3 q4
       ·exact FQ.g18 _k16 6 p3 p0 p2 r2 r4 r1 p9 un ut hg hk lmu wax0 wax3 q1 q0 q4
     ·have vr:=hv q0
      exact FQ.g18 _k16 7 p3 p0 p2 r2 r4 r1 k5 ya hmin hg hk wax0 wax1 wax3 q1 q0 q9 o8
   ·rcases h.vCases with q1|⟨q1,q5,y2,o3,t5,w3⟩
    ·rcases step53 w (0) with q0|q0
     ·exact FQ.g17 _k13 8 p3 p5 h.q.hr r2 r1 p9 re un ut hmin hk q2 wax0 wax2 q1 q0
     ·rcases step53 b (0) with q3|q3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
       ·exact FQ.g17 _k13 9 p3 p0 p5 p1 r4 r1 un ut hmin hk q2 wax0 wax2 q0 q3 q4
       ·exact FQ.g17 _k13 10 p3 p0 p5 r4 r1 p9 un ut hmin hs q2 wax0 wax2 q1 q3 q4
      ·exact FQ.g17 _k13 11 p3 p0 r2 r4 r1 p9 re un ut hmin hk q2 wax0 wax2 q1 q3
    ·have vr:=hv q1
     exact FQ.g17 _k13 12 p3 p0 p5 r2 r4 r1 k5 ya hmin hk q2 wax0 wax2 q1 q5 w3 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·exact FQ.g18 _k16 8 p0 p5 r2 r4 r1 p9 re un ut ya cm hmin hs rv lmu q2 y q1
   ·rcases nearDiv53 nuq with q0|⟨q0,q9⟩
    ·exact FQ.g18 _k16 9 p0 r2 r4 r1 p9 un ut uv cm hmin ie hk lmu q2 y q1 q0
    ·rcases h.bucket hg with q3|⟨q3,y3⟩|⟨q3,y3⟩|⟨q3,y3⟩
     ·exact _P fun z=>FQ.f2 _k1 0 hmin q2 q3
     ·exact FQ.g18 _k16 10 p0 p5 r2 r4 r1 p9 un ut uv hmin hs rv q2 y q0 q9 y3
     ·rcases h.vCases with q4|⟨q4,y6,o6,t4,x8,w0⟩
      ·rcases step53 w (0) with q8|q8
       ·exact FQ.g18 _k16 11 p5 h.q.hr r2 r1 p9 re un ut cm hmin hk y q1 q0 q3 q4 q8
       ·rcases step53 b (0) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·exact FQ.g18 _k16 12 p0 p5 p1 r4 r1 un ut cm hmin hs y q0 q9 q3 q8 q6 q7
         ·exact FQ.g18 _k16 13 p0 p5 r4 r1 p9 un ut cm hmin hs y q0 q9 q3 q4 q6 q7
        ·exact FQ.g18 _k16 14 p0 r2 r4 r1 p9 re un ut cm hmin hk y q0 q9 q3 q4 q6
      ·have vr:=hv q4
       exact FQ.g18 _k16 15 p0 p5 r2 r4 r1 k5 ya cm hmin hk y q0 q9 q3 q4 y6 w0 vr
     ·exact FQ.g18 _k16 16 p0 p5 r2 r4 r1 p9 un ut uv cm hmin hs rv y q0 q9 y3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have p0:=h.q.he.2;have p1:=h.q.hv.1;have p2:=h.q.hv.2;have p3:=h.q.hc;have p4:=h.q.hL;have p5:=h.q.hi;have p7:=h.q.ha;have r1:=h.cz;have r2:=h.bi;have r4:=h.so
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
  rcases h.bucket hg with q2|⟨q2,o0⟩|⟨q2,o0⟩|⟨q2,o0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f9 _k7 0 p1 p2 p7 h.b0 r4 hmin hg hw high.eq wax0
   ·exact _P fun z=>FQ.f9 _k7 1 p1 p2 p7 h.b0 r4 hmin hg hw high.eq wax0
   ·exact FQ.g17 _k13 13 p3 p1 p2 r4 r1 un ut ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k13 14 p3 p4 p0 p5 p1 r2 r4 r1 un ut ya hmin hg la high.eq wax0 wax1
   ·exact FQ.g17 _k13 15 p3 p0 p5 p1 r2 r4 r1 un ut ya hmin hg la high.eq wax0 wax1 wax3
   ·rcases splitMultiple53 hkpe (by decide) (21) with q1|q1
    ·rcases splitMultiple53 htri (by decide) (6) with q0|q0
     ·exact FQ.g17 _k13 16 p3 p4 p1 p7 r2 r1 un ut ya hmin hg la high.eq wax0 wax2 q1 q0
     ·exact FQ.g17 _k13 17 p3 p4 h.q.he.1 h.b0 r2 r4 r1 un ut ya hmin hg ie wax0 wax2 q1 q0
    ·rcases splitMultiple53 h.hd (by decide) (8) with q0|q0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact FQ.g17 _k13 18 p3 p4 p0 p5 r2 r4 r1 un ut uv high.eq q2 wax0 wax2 q1 q0 q3
      ·exact FQ.g17 _k13 19 p3 p4 p0 p5 r2 r4 r1 un ut ya high.eq q2 wax0 wax2 q1 q0 q3
     ·rcases splitMultiple53 htri (by decide) (7) with q3|q3
      ·exact FQ.g17 _k13 20 p3 p4 p0 p5 p1 r2 r1 un ut ya hg la high.eq wax0 wax2 q0 q3
      ·rcases splitMultiple53 hkpe (by decide) (25) with q4|q4
       ·rcases h.vCases with q8|⟨q8,y9,t1,t8,u9,u4⟩
        ·rcases h.highCash64 high with ⟨q6,o1⟩|q6|⟨q6,o1,t3,t9⟩|⟨q6,o1,t3,t9⟩
         ·exact FQ.g17 _k13 21 p3 p4 p0 p5 r2 r4 r1 av ya hg high.eq wax0 wax2 q3 q4 q8 q6
         ·rcases splitMultiple53 hgap (by decide) (22) with q7|q7
          ·exact FQ.g17 _k13 22 p3 p4 p5 r2 r4 r1 un ut ya hg high.eq wax0 wax2 q3 q8 q6 q7
          ·exact _P fun z=>FQ.f7 _k5 0 h.q.he.1 high.eq q2 wax0 q3 q4 q7
         ·exact FQ.g17 _k13 23 p3 p4 p0 p5 p1 r2 r4 r1 k5 ut ya hg high.eq wax0 wax2 q0 o1
         ·exact _P fun z=>FQ.f10 _k8 0 p0 p1 h.b0 r4 hg high.eq wax0 q0 q4 t3
        ·rcases splitMultiple53 hgap (by decide) (21) with q6|q6
         ·exact FQ.g17 _k13 24 p3 p4 p5 r2 r1 k5 ya hg ie high.eq wax0 wax2 q0 q8 y9 u4 q6
         ·exact _P fun z=>FQ.f7 _k5 1 p0 hg high.eq wax0 q4 y9 t8 q6
       ·rcases splitMultiple53 hrp (by decide) (-24) with q8|q8
        ·rcases splitMultiple53 h.hd (by decide) (9) with q6|q6
         ·exact _P fun z=>FQ.f4 _k2 1 p0 q2 q3 q8 q6
         ·rcases splitMultiple53 htri (by decide) (8) with q7|q7
          ·rcases splitMultiple53 hgap (by decide) (24) with y1|y1
           ·exact FQ.g17 _k13 25 p3 p4 p5 r2 r4 r1 un ut av ya hg high.eq wax0 wax2 q6 q7 y1
           ·exact FQ.g17 _k13 26 p3 p4 p0 p5 p1 r2 r1 un ut ya hg la high.eq wax0 wax2 q7 y1
          ·rcases splitMultiple53 h.hd (by decide) (10) with y1|y1
           ·rcases h.vCases with y8|⟨y8,u5,k0,u6,k1,k2⟩
            ·rcases h.highCash64 high with ⟨y4,w4⟩|y4|⟨y4,w4,m0,u1⟩|⟨y4,w4,m0,u1⟩
             ·exact FQ.g17 _k13 27 p3 p4 p0 p5 r2 r4 r1 av ya high.eq q2 wax0 wax2 q7 y1 y8 y4
             ·exact FQ.g17 _k13 28 p3 p4 p5 r2 r1 un ut ya high.eq q2 wax0 wax2 q8 q7 y1 y8 y4
             ·exact FQ.g17 _k13 29 p3 p4 p0 p1 r2 r4 r1 k5 ut ya high.eq q2 wax0 wax2 q8 y1 w4
             ·exact _P fun z=>FQ.f10 _k8 1 p0 p1 h.b0 r4 hg high.eq wax0 q8 m0
            ·exact _P fun z=>FQ.f7 _k5 2 p0 hg high.eq wax0 q8 y1 u5 u6
           ·rcases splitMultiple53 hgap (by decide) (26) with y8|y8
            ·rcases h.vCases with y4|⟨y4,w4,m0,u1,k3,u7⟩
             ·exact FQ.g17 _k13 30 p3 p4 p0 p5 r2 r4 r1 un ut ya hg high.eq wax0 wax2 y1 y8 y4
             ·exact FQ.g17 _k13 31 p3 p4 p5 r2 r1 k5 ya hg ie high.eq wax0 wax2 y1 y8 y4 w4 u7
            ·rcases splitMultiple53 h.hd (by decide) (11) with y4|y4
             ·exact _P fun z=>FQ.f6 _k4 1 p0 high.eq q2 q7 y8 y4
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o4|o4
              ·exact FQ.g17 _k14 0 p3 p4 p0 p5 p1 p7 r2 r1 un ut hg la high.eq wax0 wax2 y4 o4
              ·exact FQ.g17 _k14 1 p3 p4 p0 p5 p1 r2 r4 r1 un ut ya hg high.eq wax0 wax2 y4 o4
        ·rcases h.vCases with q6|⟨q6,o1,t3,t9,k4,u2⟩
         ·exact FQ.g17 _k14 2 p3 p4 p0 p5 r2 r4 r1 un ut ya hg high.eq wax0 wax2 q4 q8 q6
         ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
          ·exact FQ.g17 _k14 3 p3 p4 p0 p5 r2 r1 k5 ya high.eq q2 wax0 wax2 q4 q6 o1 u2 q7
          ·exact FQ.g17 _k14 4 p3 p4 p5 r2 r1 k5 ya hg ie high.eq wax0 wax2 q8 q6 o1 u2 q7
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3⟩|⟨q1,q5,y2,o3,t5⟩|⟨q1,q5,y2,o3,t5⟩
    ·exact FQ.g17 _k14 5 p3 p0 p5 p2 r2 r1 uv ya hmin high.eq high.w2 high.w5 q2 wax0 wax1 wax2 q1
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q3|q3
      ·exact FQ.g17 _k14 6 p3 p5 r2 r1 k5 ut ya hmin high.eq q2 wax0 wax1 wax2 q5 y2 q0 q3
      ·rcases splitMultiple53 hkpe (by decide) (27) with q4|q4
       ·exact FQ.g17 _k14 7 p3 p1 p7 r2 r1 k5 ut ya high.eq high.w2 q2 wax0 wax1 wax2 y2 q3 q4
       ·rcases splitMultiple53 h.hd (by decide) (8) with q8|q8
        ·exact _P fun z=>FQ.f6 _k4 2 p0 wax0 q3 q4 q8
        ·rcases splitMultiple53 hkpe (by decide) (30) with q6|q6
         ·exact FQ.g17 _k14 8 p3 h.q.he.1 p5 p1 r2 r1 k5 ut ya high.eq high.w2 q2 wax0 wax1 wax2 q8 q6
         ·rcases splitMultiple53 h.hd (by decide) (9) with q7|q7
          ·exact FQ.g17 _k14 9 p3 p5 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q5 y2 q0 q6 q7
          ·rcases step53 e (0) with y1|y1
           ·exact FQ.g17 _k14 10 p3 p5 r2 r1 k5 ut ya high.eq high.w2 q2 wax0 wax1 wax2 q5 q0 q7 y1
           ·exact FQ.g17 _k14 11 p3 p7 r2 r1 k5 ut ya high.eq high.w2 q2 wax0 wax1 wax2 y2 q0 q7 y1
     ·exact FQ.g17 _k14 12 p3 p0 p5 r2 r1 k5 ya hmin high.eq high.w2 q2 wax0 wax1 wax2 q0 q9 o8
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·rcases step53 r (85) with q3|q3
      ·exact _P fun z=>FQ.f7 _k5 3 p0 p7 hmin hg lm q5 q0 q3
      ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
       ·rcases splitMultiple53 hgap (by decide) (21) with q8|q8
        ·rcases h.highCash64 high with ⟨q6,o1⟩|q6|⟨q6,o1,t3,t9⟩|⟨q6,o1,t3,t9⟩
         ·exact _P fun z=>FQ.f1 _k0 0 q1 q6
         ·exact _P fun z=>FQ.f8 _k6 0 p5 hmin hg high.eq q5 y2 q0 q8 q6
         ·exact FQ.g17 _k14 13 p3 p5 r2 r1 k5 ut ya hmin high.eq q2 wax0 wax1 wax2 q5 q0 o1 t3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
          ·exact FQ.g17 _k14 14 p3 p5 r2 r1 k5 ut hmin lm high.eq q2 wax0 wax1 wax2 q5 q0 q8 q7
          ·exact FQ.g17 _k14 15 p3 p5 r2 r1 k5 ut ya hmin high.eq high.w5 q2 wax0 wax1 wax2 q5 q0 q7
        ·exact _P fun z=>FQ.f6 _k4 3 p0 high.eq q2 q3 q4 q8
       ·rcases splitMultiple53 hrp (by decide) (-25) with q8|q8
        ·rcases splitMultiple53 h.hd (by decide) (9) with q6|q6
         ·exact _P fun z=>FQ.f8 _k6 1 p0 p7 lm high.eq high.w2 q2 q5 q8 q6
         ·rcases splitMultiple53 hgre (by decide) (1) with q7|q7
          ·rcases step53 k (133) with y1|y1
           ·exact _P fun z=>FQ.f9 _k7 2 p0 lm high.eq q2 wax0 q5 q0 q6 y1
           ·rcases splitMultiple53 h.hd (by decide) (10) with y8|y8
            ·exact FQ.g17 _k14 16 p3 p0 p5 p7 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q0 y1 y8
            ·rcases splitMultiple53 hgap (by decide) (29) with y4|y4
             ·exact FQ.g17 _k14 17 p3 p5 r2 r1 k5 ut ya lm high.eq high.w5 q2 wax0 wax1 wax2 q0 y8 y4
             ·rcases splitMultiple53 h.hd (by decide) (11) with o4|o4
              ·exact _P fun z=>FQ.f6 _k4 4 high.eq q2 q7 y4 o4
              ·rcases splitMultiple53 hrp (by decide) (-33) with t6|t6
               ·rcases splitMultiple53 hkpe (by decide) (41) with o5|o5
                ·exact _P fun z=>FQ.f9 _k7 3 p7 lm high.eq high.w2 q2 wax0 q5 q7 t6 o5
                ·rcases splitMultiple53 h.hd (by decide) (12) with t7|t7
                 ·exact _P fun z=>FQ.f7 _k5 4 p0 high.eq wax0 t6 o5 t7
                 ·rcases step53 k (173) with m1|m1
                  ·exact _P fun z=>FQ.f9 _k7 4 p0 lm high.eq q2 wax0 q5 q0 t7 m1
                  ·rcases splitMultiple53 h.hd (by decide) (13) with m2|m2
                   ·exact FQ.g17 _k14 18 p3 p0 p5 p7 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q0 m1 m2
                   ·rcases splitMultiple53 hkpe (by decide) (47) with m3|m3
                    ·exact _P fun z=>FQ.f9 _k7 5 p5 p7 lm high.eq q2 wax0 q5 q0 m2 m3
                    ·rcases splitMultiple53 h.hd (by decide) (14) with m4|m4
                     ·exact FQ.g17 _k14 19 p3 p0 p5 r2 r1 k5 ut ya lm high.w5 q2 wax0 wax1 wax2 q0 m3 m4
                     ·rcases splitMultiple53 hrp (by decide) (-41) with w6|w6
                      ·rcases splitMultiple53 hkpe (by decide) (51) with m5|m5
                       ·exact _P fun z=>FQ.f9 _k7 6 p7 lm high.eq high.w2 q2 wax0 q5 q7 w6 m5
                       ·rcases splitMultiple53 h.hd (by decide) (15) with m6|m6
                        ·exact _P fun z=>FQ.f7 _k5 5 p0 high.eq wax0 w6 m5 m6
                        ·rcases step53 w (341) with m7|m7
                         ·exact FQ.g17 _k14 20 p3 p0 p5 p7 r2 r1 k5 ut ya hg high.eq wax0 wax1 wax2 q0 m6 m7
                         ·rcases splitMultiple53 h.hd (by decide) (16) with m8|m8
                          ·exact FQ.g17 _k14 21 p3 p0 p5 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 m7 m8
                          ·rcases splitMultiple53 hrp (by decide) (-46) with m9|m9
                           ·rcases splitMultiple53 h.hd (by decide) (17) with x1|x1
                            ·exact _P fun z=>FQ.f6 _k4 5 high.eq q2 q7 m9 x1
                            ·rcases splitMultiple53 hrp (by decide) (-49) with w7|w7
                             ·rcases splitMultiple53 hkpe (by decide) (61) with x2|x2
                              ·exact _P fun z=>FQ.f9 _k7 7 p7 lm high.eq high.w2 q2 wax0 q5 q7 w7 x2
                              ·rcases splitMultiple53 h.hd (by decide) (18) with x3|x3
                               ·exact _P fun z=>FQ.f7 _k5 6 p0 high.eq wax0 w7 x2 x3
                               ·rcases step53 k (253) with x4|x4
                                ·exact _P fun z=>FQ.f9 _k7 8 p0 lm high.eq q2 wax0 q5 q0 x3 x4
                                ·rcases splitMultiple53 h.hd (by decide) (19) with x5|x5
                                 ·exact FQ.g17 _k14 22 p3 p0 p5 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q0 q7 x4 x5
                                 ·rcases splitMultiple53 hkpe (by decide) (67) with x6|x6
                                  ·exact _P fun z=>FQ.f9 _k7 9 p5 p7 lm high.eq q2 wax0 q5 q0 x5 x6
                                  ·rcases splitMultiple53 h.hd (by decide) (20) with x7|x7
                                   ·exact FQ.g17 _k14 23 p3 p0 p5 r2 r1 k5 ut ya lm high.w5 q2 wax0 wax1 wax2 q0 x6 x7
                                   ·exact FQ.g17 _k14 24 p3 p0 p5 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 q7 x7
                             ·exact FQ.g17 _k14 25 p3 p0 p5 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 x1 w7
                           ·exact FQ.g17 _k14 26 p3 p5 r2 r1 k5 ut ya lm high.eq high.w5 q2 wax0 wax1 wax2 q0 m8 m9
                      ·exact FQ.g17 _k14 27 p3 p0 p5 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 m4 w6
               ·rcases h.highCash64 high with ⟨o5,w8⟩|o5|⟨o5,w8,u3,u8⟩|⟨o5,w8,u3,u8⟩
                ·exact _P fun z=>FQ.f1 _k0 0 q1 o5
                ·exact FQ.g17 _k14 28 p3 p5 r2 r1 k5 ut ya hg high.eq wax0 wax1 wax2 q5 q0 o4 t6 o5
                ·exact FQ.g17 _k14 29 p3 p5 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q5 q0 o4 w8 u3
                ·rcases splitMultiple53 htri (by decide) (1) with t7|t7
                 ·exact FQ.g17 _k14 30 p3 p0 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 o4 w8 t7
                 ·exact FQ.g17 _k14 31 p3 p5 r2 r1 k5 ut ya lm high.eq high.w5 q2 wax0 wax1 wax2 q0 o4 t7
          ·exact _P fun z=>FQ.f7 _k5 7 p0 p7 lm high.eq high.w2 q5 q7
        ·rcases h.highCash64 high with ⟨q6,o1⟩|q6|⟨q6,o1,t3,t9⟩|⟨q6,o1,t3,t9⟩
         ·exact _P fun z=>FQ.f1 _k0 0 q1 q6
         ·exact FQ.g17 _k15 0 p3 p5 r2 r1 k5 ut ya hg high.eq wax0 wax1 wax2 q5 q0 q4 q8 q6
         ·exact FQ.g17 _k15 1 p3 p5 r2 r1 k5 ut ya high.eq q2 wax0 wax1 wax2 q5 q0 q4 o1 t3
         ·rcases splitMultiple53 hgre (by decide) (-1) with q7|q7
          ·exact FQ.g17 _k15 2 p3 p5 r2 r1 k5 ut ya lm high.eq high.w5 q2 wax0 wax1 wax2 q0 q4 q7
          ·exact FQ.g17 _k15 3 p3 p0 r2 r1 k5 ut ya lm high.eq q2 wax0 wax1 wax2 q0 q4 o1 q7
     ·exact _P fun z=>FQ.f6 _k4 0 p0 p5 high.w2 y2 q0 q9
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·exact FQ.g17 _k15 4 p3 p5 r2 r1 k5 ut ya hmin lm high.eq q2 wax0 wax1 wax2 q5 y2 q0
     ·exact _P fun z=>FQ.f6 _k4 6 ie high.w2 q5 q0 q9
    ·rcases h.vCases with q0|⟨q0,q9,o7,o9,t2,o8⟩
     ·exact FQ.g17 _k15 4 p3 p5 r2 r1 k5 ut ya hmin lm high.eq q2 wax0 wax1 wax2 q5 y2 q0
     ·exact _P fun z=>FQ.f6 _k4 6 ie high.w2 q5 q0 q9
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact FQ.g17 _k15 5 p3 p4 p0 p5 r2 r1 un ut uv ya hmin high.eq high.w2 high.w5 q2 wax0 y7
    ·exact FQ.g17 _k15 6 p3 p4 p0 p5 r2 r1 un ut uv ya hmin high.eq high.w2 high.w5 q2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 7 p4 p0 p5 r2 r4 r1 un ut uv ya hmin high.eq high.w2 high.w5 q2 o0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 8 p4 p0 p5 r2 r4 r1 un ut uv ya cm hmin high.eq high.w2 high.w5 q2 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 9 p4 p0 p5 r2 r4 r1 un ut uv ya cm hmin high.eq high.w2 high.w5 o0 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchF128Cert0x66
