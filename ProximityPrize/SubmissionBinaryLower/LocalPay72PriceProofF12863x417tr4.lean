import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofF12863x417tr4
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
theorem pay72PriceProofF12863x417tr4 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨40000003000,40000003000,-39999997000,-5380379045,40000000200,-34619620755,-5380379245,0,40000000000,120,2671229928,3999714577,-16267958749,10,1226883065,3786808896,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k1:=h.pay.floor;have k3:=h.q.he.1;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have p0:=h.q.hr;have p2:=h.q.hX;have p4:=h.limit;have p5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[k7,h.q.hi,p0,p5,h.pay.pos,h.pay.pole.1,re,un,ezr,erz,t0,l0,x0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[k3,k5,k6,h.b0,h.so,hmin,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[k7,k8,p2,k3,k5,k6,p0,p5,k1,av,hmin,ezr,erz,t0,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩
    ·linarith only[k7,k8,p2,k3,k5,k6,p5,um,hmin,ezr,erz,az,t0,q3,q6]
    ·linarith only[k7,k8,p2,k5,k6,p5,p4,ut,hmin,ez,ezr,t0,q3,q1,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p5,re,ut,hmin,erz,t0,q1,q9,q2]
     ·rcases splitMultiple53 hwke (by decide) (426) with q0|q0
      ·linarith only[k7,k8,p2,k3,k5,p5,p4,ut,hmin,ez,erz,t0,q1,q2,q0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q5|q5
       ·linarith only[k7,k8,p2,k3,k5,p5,k1,ut,ez,hz.hw,t0,q1,q2,q0,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with q7|q7
        ·linarith only[k7,k8,p2,k3,k6,p5,p4,ut,ay,erz,hz.hw,t0,q1,q2,q5,q7]
        ·rcases step53 a (690) with j0|j0
         ·linarith only[k7,k8,p2,k3,k5,k6,p5,h.oddLimit,ut,erz,t0,q1,q2,q5,q7,j0]
         ·rcases splitMultiple53 hwke (by decide) (430) with j4|j4
          ·linarith only[k7,k8,p2,k5,p5,p4,ut,ez,erz,t0,q1,q2,q5,j0,j4]
          ·rcases splitGap53 h.q.hp (by decide) (172) with j5|j5
           ·linarith only[k7,k8,p2,k5,p5,p4,ut,ez,erz,t0,q1,q2,j0,j4,j5]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (346) with j8|j8
            ·linarith only[k7,k8,p2,k3,k5,k6,p5,k1,ut,ay,erz,t0,q1,q2,j5,j8]
            ·rcases splitMultiple53 hwke (by decide) (432) with j9|j9
             ·linarith only[k7,k8,p2,k3,k5,k6,p5,k1,ut,ya,erz,t0,q1,j5,j8,j9]
             ·linarith only[k7,k8,p2,k3,k5,k6,p5,p4,k1,ut,erz,t0,q1,q2,j9]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p5,p4,ut,hmin,t0,q1,q2,j2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p5,ut,hmin,az,hz.hw,t0,q1,f1,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p5,p4,ut,hmin,hz.hw,t0,q1,q2]
     ·linarith only[k7,k8,p2,k3,k5,p0,p5,p4,ut,hmin,ez,erz,t0,q1,q2]
    ·linarith only[k7,k8,p2,k5,k6,p5,p4,h.pay.pole.1,un,hmin,ez,ezr,t0,q3,q9]
    ·linarith only[k7,k8,p2,k5,k6,p5,ut,hmin,ez,erz,az,t0,q1,f1,q9]
    ·linarith only[k7,k8,p2,k5,k6,p5,p4,ut,hmin,ez,ezr,t0,q3,q1,q9]
    ·linarith only[k7,k8,p2,k5,k6,p5,p4,ut,hmin,ez,ezr,t0,q3,q1,q9]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   linarith only[k7,k8,p2,h.q.he.2,h.q.hi,p5,h.pay.pos,ut,uv,uk,hmin,ez,kwz,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨g2,g0⟩|⟨g2,g0⟩
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,ie,her,g2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,av,cm,hmin,her,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k4:=h.q.he.2;have k7:=h.q.hc;have k9:=h.q.hi;have p5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p5,k2,b9,un,av,hmin,hg,hk,hs,lmu,xmu,wax0,q3]
    ·linarith only[k7,k4,k9,p5,k2,un,ut,uv,hmin,hg,hk,hs,lmu,xmu,wax0,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p5,k2,b9,un,av,hmin,hg,hk,hs,xmu,wax0,wax1,q3]
    ·linarith only[k7,k4,k9,p5,k2,un,ut,uv,hmin,hg,hk,hs,wax0,wax1,wax2,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p5,k2,b9,un,av,hmin,hg,hk,hs,lmu,xmu,wax0,q3]
    ·linarith only[k7,k4,k9,p5,k2,un,ut,uv,hmin,hg,hk,hs,lmu,xmu,wax0,q3]
   ·rcases h.vCases with q3|⟨q3,q8,f2,j6,y3,o6⟩
    ·linarith only[k7,k9,p5,k2,re,ut,ur,ue,hmin,hk,hs,q4,wax0,wax1,q3]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[k4,vr,q1]
     ·linarith only[k7,k9,p5,k2,b9,hmin,ie,hk,hs,q4,wax0,wax1,q3,o6,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k4,k9,p5,k2,ut,uv,ue,cm,hmin,hk,hs,hL,hX,rv,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p1:=h.q.ha;have p2:=h.q.hX;have p5:=h.cz;have p7:=h.b0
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
  rcases h.bucket hg with q4|⟨q4,g3⟩|⟨q4,g3⟩|⟨q4,g3⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[k7,p2,k4,k5,p1,p7,p5,k2,b9,av,hmin,hg,la,hw,high.eq,wax0,wax1]
   ·linarith only[k7,k8,p2,k4,k9,p1,p7,p5,k2,b9,un,av,hmin,hg,la,high.eq,wax0]
   ·linarith only[k7,k4,k9,p1,p7,p5,k2,b9,un,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hkpe (by decide) (333) with q3|q3
    ·linarith only[k7,k8,k4,k5,p1,p7,h.so,p5,k2,b9,av,hmin,hg,high.eq,wax0,wax1,q3]
    ·rcases splitMultiple53 htri (by decide) (102) with q1|q1
     ·linarith only[k7,k8,k4,k5,p1,p7,p5,k2,b9,av,hg,la,high.eq,wax0,wax1,q3,q1]
     ·linarith only[k7,k8,k4,k9,p1,p7,p5,k2,b9,un,av,hg,la,high.eq,wax0,wax1,q1]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.modT (by decide) (686) with q2|q2
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·linarith only[k7,p2,k6,p5,k1,av,hmin,ie,lm,high.eq,q4,wax0,wax1,q6,q2,q0]
       ·exfalso;linarith only[q3,y8]
      ·rcases splitMultiple53 h4 (by decide) (768) with q0|q0
       ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,q2,q0]
       ·rcases splitMultiple53 hgap (by decide) (342) with q5|q5
        ·rcases h.uCases with q7|⟨q7,o5,t3,t6,t4⟩
         ·linarith only[k7,p2,k6,p5,k1,ie,lm,high.eq,q4,wax0,wax1,q6,q2,q0,q5,q7]
         ·linarith only[k7,p2,k4,k5,k6,p5,k1,um,lm,high.eq,q4,wax0,wax1,q6,q2,t3]
        ·rcases splitMultiple53 hwke (by decide) (2224) with q7|q7
         ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,q5,q7]
         ·rcases splitMultiple53 hkpe (by decide) (428) with j0|j0
          ·exfalso;linarith only[k5,p1,ie,lm,high.eq,q4,wax0,q5,q7,j0]
          ·rcases splitMultiple53 hgap (by decide) (343) with j4|j4
           ·rcases h.uCases with j5|⟨j5,w7,t9,w8,w0⟩
            ·linarith only[k7,p2,k4,k6,p5,k1,lm,high.eq,high.w2,q4,wax0,wax1,q6,j0,j4,j5]
            ·linarith only[k7,p2,k4,k5,k6,p5,k1,um,lm,high.eq,q4,wax0,wax1,q6,q5,t9]
           ·rcases splitMultiple53 hkpe (by decide) (429) with j5|j5
            ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,j4,j5]
            ·rcases splitMultiple53 hgap (by decide) (344) with j8|j8
             ·rcases h.uCases with j9|⟨j9,w9,w1,m0,w3⟩
              ·linarith only[k7,p2,k4,k6,p5,k1,lm,high.eq,high.w2,q4,wax0,wax1,q6,j5,j8,j9]
              ·linarith only[k7,p2,k4,k5,k6,p5,k1,um,lm,high.eq,q4,wax0,wax1,q6,j4,w1]
             ·rcases splitMultiple53 hwke (by decide) (2237) with j9|j9
              ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,j8,j9]
              ·rcases splitMultiple53 h.hd (by decide) (129) with j7|j7
               ·exfalso;linarith only[high.eq,q4,wax0,j8,j9,j7]
               ·rcases splitMultiple53 hkpe (by decide) (433) with f7|f7
                ·exfalso;linarith only[h.q.he.1,k5,p1,ie,lm,high.eq,q4,wax0,j7,f7]
                ·rcases splitMultiple53 hgap (by decide) (347) with f3|f3
                 ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,q4,wax0,wax1,q6,f7,f3]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with f5|f5
                  ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,f3,f5]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with f4|f4
                    ·exfalso;linarith only[k4,k5,k6,p1,lm,q4,wax0,f0,f4]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with g5|g5
                     ·exfalso;linarith only[q4,wax0,f0,f4,g5]
                     ·rcases splitGap53 h.modT (by decide) (702) with f6|f6
                      ·linarith only[k7,p2,k6,p5,k1,av,ie,lm,high.eq,high.w2,q4,wax0,wax1,q6,g5,f6]
                      ·rcases splitMultiple53 h4 (by decide) (786) with f8|f8
                       ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,f6,f8]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with f9|f9
                        ·exfalso;linarith only[h.q.he.1,k5,p1,ie,lm,high.eq,q4,wax0,f8,f9]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with g1|g1
                         ·exfalso;linarith only[k4,hg,high.eq,wax0,f8,f9,g1]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with g9|g9
                          ·linarith only[k7,p2,k5,k6,p5,k1,av,ie,lm,high.eq,q4,wax0,wax1,q6,g1,g9]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with g7|g7
                           ·linarith only[k7,p2,k5,p1,p5,k1,av,ie,high.eq,high.w2,q4,wax0,wax1,f6,g9,g7]
                           ·rcases splitMultiple53 hgap (by decide) (351) with y2|y2
                            ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,q4,wax0,wax1,q6,g7,y2]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with y1|y1
                             ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,y2,y1]
                             ·rcases splitMultiple53 hgap (by decide) (352) with o0|o0
                              ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,q4,wax0,wax1,q6,y1,o0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with y9|y9
                               ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,o0,y9]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with o1|o1
                                ·exfalso;linarith only[high.eq,q4,wax0,o0,y9,o1]
                                ·rcases splitMultiple53 hgap (by decide) (355) with o2|o2
                                 ·linarith only[k7,p2,k5,k6,p5,k1,av,ie,lm,high.eq,q4,wax0,wax1,q6,o1,o2]
                                 ·linarith only[k7,p2,k4,k5,k6,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,q6,o2]
                   ·rcases h.uCases with f4|⟨f4,m1,w4,m2,w6⟩
                    ·linarith only[k7,p2,k4,k6,p5,k1,lm,high.eq,high.w2,q4,wax0,wax1,q6,f5,f0,f4]
                    ·linarith only[k7,p2,k4,k5,k6,p5,k1,um,lm,high.eq,q4,wax0,wax1,q6,f3,w4]
    ·rcases step53 p (6773) with q1|q1
     ·linarith only[k7,p2,k5,k6,p5,ut,hmin,high.eq,q4,wax0,wax1,q3,q8,f2,j6,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q2|q2
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·rcases step53 i (0) with q5|q5
        ·linarith only[k7,p2,p1,p5,ut,hmin,lm,high.eq,q4,wax0,wax1,q3,f2,j6,q0,q5]
        ·linarith only[k7,p2,k4,k5,p1,p5,ut,high.eq,high.w2,q4,wax0,wax1,q3,q1,q2,q5]
       ·linarith only[k7,p2,k4,k6,p5,b9,hmin,high.eq,high.w2,q4,wax0,wax1,j6,q0,j1,y4]
      ·rcases splitMultiple53 hkpe (by decide) (430) with q0|q0
       ·linarith only[k7,p2,k5,p1,p5,ut,ie,high.eq,high.w2,q4,wax0,wax1,q3,j6,q2,q0]
       ·linarith only[k7,p2,k4,k5,k6,p5,ut,high.eq,high.w2,q4,wax0,wax1,q3,f2,j6,q0]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases h.highCash64 high with ⟨q2,j2⟩|q2|⟨q2,j2,g8,j3⟩|⟨q2,j2,g8,j3⟩
      ·exfalso;linarith only[q3,q2]
      ·linarith only[k7,p2,k4,p5,ut,hmin,lm,high.eq,q4,wax0,wax1,q3,q8,j6,q1,q2]
      ·linarith only[k7,p2,k4,p5,ut,hmin,high.eq,q4,wax0,wax1,q3,q8,q1,j2,g8,j3]
      ·rcases step53 i (0) with q0|q0
       ·rcases splitMultiple53 hkpe (by decide) (582) with q5|q5
        ·rcases step53 p (2770) with q7|q7
         ·linarith only[k7,p2,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q5,q7]
         ·rcases step53 k (1768) with j0|j0
          ·rcases splitMultiple53 hkpe (by decide) (580) with j4|j4
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with j5|j5
            ·rcases splitMultiple53 hgap (by decide) (189) with j8|j8
             ·exfalso;linarith only[k9,ay,hmin,wax0,q8,q1,j0,j5,j8]
             ·rcases step53 p (2848) with j9|j9
              ·rcases splitMultiple53 hwke (by decide) (2370) with j7|j7
               ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,j8,j9,j7]
               ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q1,j3,q0,j0,j8,j9,j7]
              ·rcases step53 a (546) with j7|j7
               ·rcases splitMultiple53 htri (by decide) (454) with f7|f7
                ·rcases splitMultiple53 hgap (by decide) (190) with f3|f3
                 ·exfalso;linarith only[k9,hmin,hg,high.eq,q8,q1,f7,f3]
                 ·rcases step53 p (2874) with f5|f5
                  ·rcases splitMultiple53 hwke (by decide) (2369) with f0|f0
                   ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f3,f5,f0]
                   ·rcases splitMultiple53 hgre (by decide) (-452) with f4|f4
                    ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q8,q1,q0,j0,f3,f4]
                    ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f5,f0,f4]
                  ·rcases splitMultiple53 htri (by decide) (451) with f0|f0
                   ·rcases splitMultiple53 hrp (by decide) (-192) with f4|f4
                    ·rcases step53 p (2900) with g5|g5
                     ·rcases splitMultiple53 hwke (by decide) (2368) with f6|f6
                      ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f4,g5,f6]
                      ·rcases splitMultiple53 hgre (by decide) (-449) with f8|f8
                       ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q1,j3,q0,j0,f4,g5,f8]
                       ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,g5,f6,f8]
                     ·rcases step53 k (1766) with f6|f6
                      ·rcases splitMultiple53 hkpe (by decide) (575) with f8|f8
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (265) with f9|f9
                        ·rcases splitMultiple53 hkpe (by decide) (574) with g1|g1
                         ·rcases step53 p (2978) with g9|g9
                          ·linarith only[k7,p2,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,g1,g9]
                          ·rcases step53 a (528) with g7|g7
                           ·rcases splitMultiple53 htri (by decide) (439) with y2|y2
                            ·rcases splitMultiple53 hkpe (by decide) (573) with y1|y1
                             ·rcases step53 p (3004) with o0|o0
                              ·linarith only[k7,p2,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,y1,o0]
                              ·rcases splitMultiple53 htri (by decide) (436) with y9|y9
                               ·rcases splitMultiple53 hrp (by decide) (-197) with o1|o1
                                ·rcases step53 p (3030) with o2|o2
                                 ·rcases splitMultiple53 hwke (by decide) (2363) with o9|o9
                                  ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,o1,o2,o9]
                                  ·rcases splitMultiple53 hgre (by decide) (-434) with t1|t1
                                   ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q1,j3,q0,f6,o1,o2,t1]
                                   ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,o2,o9,t1]
                                 ·rcases step53 k (1764) with o9|o9
                                  ·linarith only[k7,p2,k4,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,o9]
                                  ·rcases splitMultiple53 hwke (by decide) (2363) with t1|t1
                                   ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,o9,t1]
                                   ·rcases splitGap53 h.q.hp (by decide) (827) with t7|t7
                                    ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,t1,t7]
                                    ·exfalso;linarith only[high.w5,q4,wax0,q8,q1,q0,f6,o1,t7]
                                ·exfalso;linarith only[k9,hmin,hg,q8,q1,y9,o1]
                               ·linarith only[k7,p2,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,y1,o0,y9]
                             ·exfalso;linarith only[k4,high.eq,high.w5,q0,f6,y2,y1]
                            ·linarith only[k7,p2,k4,k9,p5,ut,hmin,high.eq,q4,wax0,wax1,q3,q1,j3,g7,y2]
                           ·linarith only[k7,p2,k9,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,g1,g9,g7]
                         ·exfalso;linarith only[k4,ay,f6,f9,g1]
                        ·rcases step53 p (2952) with g1|g1
                         ·linarith only[k7,p2,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,f8,g1]
                         ·rcases step53 k (1765) with g9|g9
                          ·exfalso;linarith only[ya,hmin,high.eq,high.w5,q4,wax0,q8,q1,q0,f9,g9]
                          ·rcases splitMultiple53 h.hd (by decide) (128) with g7|g7
                           ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,q4,wax0,wax1,q3,q1,j3,f8,g9,g7]
                           ·exfalso;linarith only[ya,ie,high.eq,high.w5,q4,wax0,q8,q0,f6,f9,g7]
                       ·exfalso;linarith only[hmin,high.eq,high.w5,q4,wax0,q8,q1,q0,f6,f8]
                      ·rcases splitMultiple53 hwke (by decide) (2368) with f8|f8
                       ·rcases splitMultiple53 h4 (by decide) (768) with f9|f9
                        ·linarith only[k7,p2,k4,k9,p5,ut,hg,high.eq,wax0,wax1,q3,q1,j3,f6,f8,f9]
                        ·rcases splitMultiple53 hgre (by decide) (-440) with g1|g1
                         ·exfalso;linarith only[hg,high.eq,wax0,f8,f9,g1]
                         ·rcases splitMultiple53 hrp (by decide) (-196) with g9|g9
                          ·rcases splitMultiple53 htri (by decide) (438) with g7|g7
                           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (262) with y2|y2
                            ·rcases splitMultiple53 hgap (by decide) (196) with y1|y1
                             ·exfalso;linarith only[k9,ay,q8,q1,j0,f9,y2,y1]
                             ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,f6,y1]
                            ·rcases splitMultiple53 h.hd (by decide) (128) with y1|y1
                             ·exfalso;linarith only[wax0,f9,y1]
                             ·exfalso;linarith only[k4,ya,hg,high.eq,high.w5,wax0,q0,f8,y2,y1]
                           ·exfalso;linarith only[k4,q4,wax0,f8,g9,g7]
                          ·exfalso;linarith only[hg,high.eq,wax0,f9,g1,g9]
                       ·rcases splitGap53 h.q.hp (by decide) (832) with f9|f9
                        ·rcases splitMultiple53 h4 (by decide) (768) with g1|g1
                         ·exfalso;linarith only[f8,f9,g1]
                         ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j0,f8,g1]
                        ·exfalso;linarith only[high.w5,q4,wax0,q8,q1,q0,j0,f4,f9]
                    ·exfalso;linarith only[k9,hmin,hg,q8,q1,f0,f4]
                   ·rcases splitMultiple53 h.hd (by decide) (128) with f4|f4
                    ·linarith only[k7,p2,k4,k9,p5,ut,high.w5,q4,wax0,wax1,q3,q1,f5,f0,f4]
                    ·exfalso;linarith only[ie,high.w5,q4,wax0,q8,q0,j0,f0,f4]
                ·linarith only[k7,p2,k4,k9,p5,ut,hmin,high.eq,q4,wax0,wax1,q3,q1,j3,j7,f7]
               ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j0,j9,j7]
            ·rcases step53 p (2822) with j8|j8
             ·linarith only[k7,p2,p5,ut,hmin,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j4,j8]
             ·rcases step53 k (1767) with j9|j9
              ·exfalso;linarith only[ya,hmin,high.eq,high.w5,q4,wax0,q8,q1,q0,j5,j9]
              ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
               ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,q4,wax0,wax1,q3,q1,j3,j4,j9,j7]
               ·exfalso;linarith only[ya,ie,high.eq,high.w5,q4,wax0,q8,q0,j0,j5,j7]
           ·exfalso;linarith only[hmin,high.eq,high.w5,q4,wax0,q8,q1,q0,j0,j4]
          ·rcases splitMultiple53 hwke (by decide) (2373) with j4|j4
           ·rcases splitMultiple53 h4 (by decide) (768) with j5|j5
            ·linarith only[k7,p2,k4,k9,p5,ut,hg,high.eq,wax0,wax1,q3,q1,j3,j0,j4,j5]
            ·rcases splitMultiple53 hgre (by decide) (-455) with j8|j8
             ·exfalso;linarith only[hg,high.eq,wax0,j4,j5,j8]
             ·rcases splitMultiple53 hkpe (by decide) (579) with j9|j9
              ·rcases splitMultiple53 htri (by decide) (453) with j7|j7
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with f7|f7
                ·rcases splitMultiple53 hgap (by decide) (191) with f3|f3
                 ·linarith only[k7,p2,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q8,q1,j3,j5,f7,f3]
                 ·rcases splitMultiple53 htri (by decide) (450) with f5|f5
                  ·rcases splitMultiple53 h.hd (by decide) (128) with f0|f0
                   ·exfalso;linarith only[wax0,j5,f0]
                   ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j4,f0]
                  ·rcases splitMultiple53 hkpe (by decide) (578) with f0|f0
                   ·exfalso;linarith only[high.eq,q4,wax0,j4,f3,f5,f0]
                   ·exfalso;linarith only[k4,hg,high.eq,wax0,j4,f3,f0]
                ·rcases splitMultiple53 h.hd (by decide) (128) with f3|f3
                 ·exfalso;linarith only[wax0,j5,f3]
                 ·exfalso;linarith only[k4,ya,hg,high.eq,high.w5,wax0,q0,j4,f7,f3]
               ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j5,j9,j7]
              ·exfalso;linarith only[k4,hg,high.eq,wax0,j4,j8,j9]
           ·rcases splitMultiple53 hrp (by decide) (-188) with j5|j5
            ·rcases splitMultiple53 hkpe (by decide) (581) with j8|j8
             ·rcases splitMultiple53 htri (by decide) (459) with j9|j9
              ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
               ·exfalso;linarith only[k9,q4,wax0,q8,q1,j4,j9,j7]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (270) with f7|f7
                ·rcases splitMultiple53 htri (by decide) (450) with f3|f3
                 ·rcases splitMultiple53 hkpe (by decide) (580) with f5|f5
                  ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j7,f5]
                  ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,f3,f5]
                 ·linarith only[k7,p2,k4,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q1,j3,j7,f7,f3]
                ·linarith only[k7,p2,p5,ut,ya,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j8,j7,f7]
              ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j4,j8,j9]
             ·rcases splitMultiple53 htri (by decide) (462) with j9|j9
              ·rcases splitGap53 h.q.hp (by decide) (837) with j7|j7
               ·exfalso;linarith only[k4,hg,high.eq,wax0,j8,j9,j7]
               ·rcases step53 p (2840) with f7|f7
                ·rcases splitMultiple53 h.hd (by decide) (128) with f3|f3
                 ·exfalso;linarith only[q4,j5,j7,f3]
                 ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q8,q1,j3,q0,q5,f7,f3]
                ·rcases splitMultiple53 h.hd (by decide) (128) with f3|f3
                 ·exfalso;linarith only[q4,j5,j7,f3]
                 ·rcases step53 p (2910) with f5|f5
                  ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q5,f3,f5]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with f0|f0
                   ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j8,f5,f0]
                   ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q5,f0]
              ·exfalso;linarith only[k9,high.eq,q4,wax0,q8,q1,q5,j5,j9]
            ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q5,j4,j5]
        ·rcases splitMultiple53 hgre (by decide) (-465) with q7|q7
         ·rcases splitMultiple53 hkpe (by decide) (583) with j0|j0
          ·linarith only[k7,p2,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q7,j0]
          ·rcases splitMultiple53 htri (by decide) (466) with j4|j4
           ·rcases splitMultiple53 hgap (by decide) (187) with j5|j5
            ·exfalso;linarith only[k4,hg,high.eq,wax0,j0,j4,j5]
            ·rcases splitMultiple53 hwke (by decide) (2384) with j8|j8
             ·exfalso;linarith only[high.eq,q4,wax0,q7,j5,j8]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with j9|j9
              ·linarith only[k7,p2,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q8,q1,j3,q7,j8,j9]
              ·exfalso;linarith only[k4,ya,high.eq,high.w5,q0,j4,j9]
           ·rcases splitMultiple53 hkpe (by decide) (584) with j5|j5
            ·linarith only[k7,p2,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j4,j5]
            ·rcases splitMultiple53 hgap (by decide) (187) with j8|j8
             ·linarith only[k7,p2,k4,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,q0,j5,j8]
             ·rcases splitMultiple53 hkpe (by decide) (585) with j9|j9
              ·exfalso;linarith only[k9,high.eq,q4,wax0,q8,q1,j4,j8,j9]
              ·rcases splitMultiple53 hgre (by decide) (-467) with j7|j7
               ·rcases splitMultiple53 hwke (by decide) (2389) with f7|f7
                ·exfalso;linarith only[high.eq,q4,wax0,j8,j7,f7]
                ·rcases splitMultiple53 hkpe (by decide) (586) with f3|f3
                 ·exfalso;linarith only[k9,high.eq,q4,wax0,q8,q1,j7,f7,f3]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with f5|f5
                  ·linarith only[k7,p2,k4,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,q0,f3,f5]
                  ·rcases splitMultiple53 hrp (by decide) (-190) with f0|f0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with f4|f4
                    ·rcases splitMultiple53 hgre (by decide) (-470) with g5|g5
                     ·linarith only[k7,p2,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q8,q1,j3,f0,f4,g5]
                     ·rcases splitMultiple53 hgap (by decide) (190) with f6|f6
                      ·exfalso;linarith only[hg,high.eq,f5,g5,f6]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with f8|f8
                       ·linarith only[k7,p2,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q8,q1,j3,j7,f6,f8]
                       ·rcases step53 p (2842) with f9|f9
                        ·rcases splitMultiple53 hwke (by decide) (2409) with g1|g1
                         ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f6,f9,g1]
                         ·rcases splitMultiple53 htri (by decide) (468) with g9|g9
                          ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f9,g1,g9]
                          ·rcases splitMultiple53 hwke (by decide) (2411) with g7|g7
                           ·exfalso;linarith only[k4,high.eq,q4,wax0,f6,g9,g7]
                           ·rcases splitMultiple53 h.hd (by decide) (130) with y2|y2
                            ·exfalso;linarith only[high.eq,q4,wax0,f6,g7,y2]
                            ·exfalso;linarith only[k4,ay,high.eq,high.w5,q4,wax0,q1,j3,q0,f4,f9,y2]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with g1|g1
                         ·linarith only[k7,p2,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,j7,f9,g1]
                         ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,g5,g1]
                    ·rcases splitMultiple53 hwke (by decide) (2410) with g5|g5
                     ·exfalso;linarith only[k4,ya,high.eq,high.w5,q4,wax0,q0,f0,f4,g5]
                     ·rcases splitMultiple53 hgre (by decide) (-471) with f6|f6
                      ·rcases splitMultiple53 hwke (by decide) (2412) with f8|f8
                       ·exfalso;linarith only[high.eq,q4,wax0,f0,f6,f8]
                       ·rcases splitMultiple53 h.hd (by decide) (130) with f9|f9
                        ·exfalso;linarith only[q4,wax0,f0,f8,f9]
                        ·linarith only[k7,p2,k4,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,f9]
                      ·exfalso;linarith only[k4,ya,high.eq,high.w5,q0,f4,f6]
                   ·linarith only[k7,p2,p5,k1,ut,high.eq,high.w5,q4,wax0,wax1,q3,q8,q1,q0,f5,f0]
               ·rcases splitMultiple53 hgap (by decide) (188) with f7|f7
                ·exfalso;linarith only[k4,hg,high.eq,wax0,j9,j7,f7]
                ·rcases splitMultiple53 hwke (by decide) (2393) with f3|f3
                 ·exfalso;linarith only[k4,high.eq,q4,wax0,j4,f7,f3]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with f5|f5
                  ·exfalso;linarith only[high.eq,q4,wax0,j7,f3,f5]
                  ·rcases splitMultiple53 hkpe (by decide) (589) with f0|f0
                   ·exfalso;linarith only[high.eq,q4,wax0,j4,j7,f5,f0]
                   ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j7,f0]
         ·rcases splitGap53 h.q.hp (by decide) (838) with j0|j0
          ·exfalso;linarith only[k4,hg,high.eq,wax0,q5,q7,j0]
          ·rcases splitMultiple53 hgap (by decide) (187) with j4|j4
           ·exfalso;linarith only[q7,j0,j4]
           ·rcases splitMultiple53 hwke (by decide) (2379) with j5|j5
            ·exfalso;linarith only[high.eq,q4,wax0,j0,j4,j5]
            ·rcases splitMultiple53 hkpe (by decide) (583) with j8|j8
             ·rcases step53 p (2814) with j9|j9
              ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
               ·exfalso;linarith only[high.eq,q4,wax0,j4,j5,j7]
               ·exfalso;linarith only[high.eq,high.w5,q4,wax0,q8,q1,j3,q0,j8,j9,j7]
              ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
               ·exfalso;linarith only[high.eq,q4,wax0,j4,j5,j7]
               ·rcases step53 p (2884) with f7|f7
                ·linarith only[k7,p2,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j8,j7,f7]
                ·rcases splitMultiple53 h.hd (by decide) (129) with f3|f3
                 ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,q5,f7,f3]
                 ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,j8,f3]
             ·rcases step53 p (2788) with j9|j9
              ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,q7,j4,j9]
              ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
               ·exfalso;linarith only[high.eq,q4,wax0,j4,j5,j7]
               ·rcases splitMultiple53 hgap (by decide) (189) with f7|f7
                ·exfalso;linarith only[hg,high.eq,q7,j7,f7]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with f3|f3
                 ·rcases splitMultiple53 hgap (by decide) (190) with f5|f5
                  ·linarith only[k7,p2,k9,p5,ut,ay,high.eq,q4,wax0,wax1,q3,q8,q1,j3,j7,f3,f5]
                  ·rcases step53 p (2858) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2389) with f4|f4
                    ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f5,f0,f4]
                    ·rcases splitMultiple53 hgre (by decide) (-460) with g5|g5
                     ·rcases splitMultiple53 hwke (by decide) (2391) with f6|f6
                      ·exfalso;linarith only[high.eq,q4,wax0,f5,g5,f6]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with f8|f8
                       ·exfalso;linarith only[ay,high.eq,high.w5,q4,wax0,q8,q1,j3,f0,g5,f6,f8]
                       ·rcases splitMultiple53 h.hd (by decide) (129) with f9|f9
                        ·exfalso;linarith only[high.eq,q4,wax0,f5,f6,f9]
                        ·exfalso;linarith only[k4,ay,high.eq,high.w5,q4,wax0,q1,j3,q0,f3,f0,f9]
                     ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f0,f4,g5]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with f4|f4
                    ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j8,f0,f4]
                    ·linarith only[k7,p2,k4,p5,ut,ay,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,f3,f4]
                 ·rcases step53 p (2832) with f5|f5
                  ·rcases splitMultiple53 hwke (by decide) (2390) with f0|f0
                   ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f7,f5,f0]
                   ·rcases splitMultiple53 hgre (by decide) (-463) with f4|f4
                    ·rcases splitMultiple53 hwke (by decide) (2392) with g5|g5
                     ·exfalso;linarith only[high.eq,q4,wax0,f7,f4,g5]
                     ·rcases splitMultiple53 h.hd (by decide) (129) with f6|f6
                      ·exfalso;linarith only[high.eq,q4,wax0,f7,g5,f6]
                      ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,q7,f5,f6]
                    ·exfalso;linarith only[k4,high.eq,high.w5,q4,wax0,q1,j3,q0,f5,f0,f4]
                  ·rcases step53 k (1781) with f0|f0
                   ·exfalso;linarith only[ya,high.eq,high.w5,q4,wax0,q8,q1,q0,j7,f3,f0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with f4|f4
                    ·linarith only[k7,p2,k4,k9,p5,ut,high.eq,q4,wax0,wax1,q3,q1,j3,f7,f0,f4]
                    ·linarith only[k7,p2,k4,p5,ut,high.eq,high.w5,q4,wax0,wax1,q3,q1,j3,q0,q7,f4]
       ·exfalso;linarith only[k4,q8,q1,q0]
     ·exfalso;linarith only[k4,k9,high.w2,f2,q1,q6]
    ·linarith only[k7,p2,k5,k6,p5,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,q3,q8,j6]
    ·linarith only[k7,p2,k5,k6,p5,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,q3,q8,j6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
     ·linarith only[k7,k8,p2,k4,k5,k6,p5,k1,av,hmin,lm,high.eq,high.w2,q4,wax0,q8]
     ·linarith only[k7,k8,p2,k4,k5,k6,p5,ut,hmin,high.eq,high.w2,q4,wax0,q3,f2,j6]
     ·linarith only[k7,k8,p2,k4,p5,k1,ut,uv,hmin,ie,high.eq,high.w5,q4,wax0,q3,j6]
     ·linarith only[k7,k8,p2,k5,k6,p5,ut,hmin,ie,lm,high.eq,q4,wax0,q3,q8,j6]
     ·linarith only[k7,k8,p2,k4,k5,p5,ut,hmin,ie,lm,high.eq,q4,wax0,q3,q8,j6]
    ·linarith only[k7,k8,p2,k4,k5,k6,p1,p5,b9,k1,av,hmin,lm,high.eq,q4,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k4,k5,k6,p1,p5,k2,b9,k1,av,hmin,lm,high.w2,q4,g3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k4,k5,k6,p1,p5,k2,b9,k1,av,cm,hmin,lm,high.w2,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k4,k5,k6,p1,p5,k2,b9,k1,av,cm,hmin,lm,high.w2,g3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x417tr4
section ProofsLocalPay72PriceProofF12863x398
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
theorem pay72PriceProofF12863x398:Rules53 .f 1024 ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k3:=h.q.he.1;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p0:=h.q.hr;have p2:=h.q.hX;have p4:=h.limit;have p5:=h.cz;have p7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[k7,k9,p7,p5,k2,b9,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[k3,k5,k6,p7,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,h.pay.floor,av,ue,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,av,ezr,erz,t0,y0,q3,j2]
    ·linarith only[k7,k8,p2,k4,k9,p7,p5,p4,b9,un,ez,ezr,t0,y0,q3,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[k7,k8,p2,k9,k5,p7,p5,b9,un,ezr,erz,hz.hw,t0,y0,q9,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,p2,k5,p7,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,j2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,f1,q2]
     ·linarith only[k7,k8,p2,k5,p7,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,g6⟩|q5|q5|q5
       ·exfalso;linarith only[q1,q5]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[k7,k8,p2,k3,k9,p7,p5,b9,un,ezr,erz,hz.hw,t0,y0,q0,q5]
       ·linarith only[k7,k8,p2,k3,k6,p7,p5,p4,ut,ezr,erz,hz.hw,t0,y0,q1,q5]
       ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2,g6]
       ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,ut,erz,t0,y0,q1,f1,q9,q5]
       ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2,q5]
       ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q2,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,g6⟩|q5|q5|q5
       ·exfalso;linarith only[q1,q5]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[k7,k8,p2,k9,p0,p7,p5,ut,ezr,erz,t0,y0,q1,q2,j1,q5]
       ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q5]
       ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2,g6]
       ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,ut,erz,t0,y0,q1,f1,q9,q5]
       ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2,q5]
       ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,erz,hz.hw,t0,y0,q1,q2,q5]
      ·linarith only[k7,k8,p2,k9,p0,p7,p5,ut,av,erz,t0,y0,q1,q9,q2,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k9,k5,p7,p5,b9,un,ezr,erz,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p7,p5,ut,ezr,erz,t0,y0,q1,q2,j1]
      ·linarith only[k7,k8,p2,k5,p0,h.q.ha,p7,p5,re,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p7,p5,ut,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p7,p5,re,ut,erz,t0,y0,q1,q2,q0]
    ·linarith only[k7,k8,p2,k5,p0,p7,p5,ut,ez,ezr,erz,t0,y0,q1,f1,q9]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k9,k5,p0,p7,p5,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,p7,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,j1]
      ·linarith only[k7,k8,p2,k3,k9,k5,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p7,p5,ut,ezr,erz,t0,y0,q1,j2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,p0,p7,p5,p4,ut,ez,ezr,erz,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k9,k5,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k5,p0,p7,p5,p4,ut,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[k7,k8,p2,k3,k9,k5,p0,p7,p5,ut,erz,t0,y0,q1,q9,q2]
     ·linarith only[k7,k8,p2,k5,p0,p7,p5,p4,ut,ez,ezr,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k9,k5,p0,p7,p5,ut,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,p7,p5,b9,un,ez,ezr,erz,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,p2,k5,p7,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,p2,k3,k5,p7,p5,p4,b9,un,ez,ezr,erz,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p7,p5,ut,ezr,erz,t0,y0,q1,j2,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,p4,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q2]
     ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q3|⟨q3,q8,f2⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
    ·exfalso;linarith only[k5,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,ut,ez,kz,kwz,y0,q3,q2]
     ·rcases h.neg hz with q0|⟨q0,j1⟩
      ·rcases h.vCases with q5|⟨q5,g6,o3,o4,m3,m4⟩
       ·linarith only[k7,k8,p2,k4,k9,p7,h.so,p5,k2,ut,y0,q3,q1,q2,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[k7,k8,p2,k9,p7,p5,k2,b9,tf,y0,q0,q5,o4,m4,ve]
      ·linarith only[k7,k8,p2,k9,p7,p5,k2,ut,ez,y0,q3,q1,q2,q0,j1]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j2,g8,j3,t2⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·exfalso;linarith only[k5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·exfalso;linarith only[q3,q2,q5]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
        ·linarith only[k7,k8,p2,k4,p7,h.so,p5,k2,ez,kwz,y0,q8,q2,q5,q7]
        ·linarith only[k7,k8,p2,k4,k9,p7,h.so,p5,k2,y0,q8,q2,q0,q5,q7]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·exfalso;linarith only[k5,ez,kwz,tf,q0]
      ·rcases step53 T (15) with q5|q5
       ·rcases h.neg hz with q7|⟨q7,o5⟩
        ·rcases step53 T (10) with j0|j0
         ·linarith only[k7,k8,p2,k4,k9,p7,p5,uk,tf,y0,q8,q6,q2,g8,q0,j0]
         ·rcases splitGap53 h.modT (by decide) (2) with j4|j4
          ·exfalso;linarith only[um,j0,j4]
          ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,uk,y0,q8,q2,q0,q7,j4]
        ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j4|j4
          ·linarith only[k7,k8,p2,k4,k9,p7,p5,um,kwz,y0,q8,q6,g8,q7,j0,j4]
          ·linarith only[k7,k8,p2,k9,p7,p5,um,kwz,y0,q8,q6,g8,q0,q7,j0,j4]
         ·exfalso;linarith only[q2,q5,j0]
       ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
        ·exfalso;linarith only[um,q5,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
         ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,um,uk,kwz,y0,q8,q7,j0]
         ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,um,uk,y0,q8,q0,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k2:=h.pay.pos;have k3:=h.q.he.1;have k8:=h.q.hL;have k9:=h.q.hi;have p2:=h.q.hX;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨g2,g0⟩|⟨g2,g0⟩
  ·rcases h.fix with q3|⟨q3,q8,f2⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,ut,cm,hg,ie,g0,q3,q1,q2]
     ·linarith only[k8,p2,k9,p7,p8,p5,k2,ut,uv,cm,hg,ie,g2,g0,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,ut,cm,hg,ie,g2,g0,q3,q2]
     ·linarith only[k8,p2,k9,p7,p8,p5,k2,ut,uv,cm,hg,ie,g2,g0,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,av,cm,hg,g0,q3,q8,q2,q0]
      ·linarith only[k8,p2,k3,p7,p8,p5,k2,um,cm,hg,ie,g2,g0,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[k8,p2,k3,k9,h.q.hv.1,h.q.ha,p7,p8,p5,k2,av,cm,hg,g2,g0,q3,q0]
      ·linarith only[k8,p2,k3,p7,p8,p5,k2,um,cm,hg,ie,g2,g0,q3,q8,q0]
  ·linarith only[k8,p2,k9,p7,p8,p5,k2,um,ut,cm,hg,ie,gr,her,g2,g0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k3:=h.q.he.1;have k5:=h.q.hv.1;have k7:=h.q.hc;have k9:=h.q.hi;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,k5,h.q.ha,p7,p8,p5,k2,b9,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,k5,h.q.ha,p7,p8,p5,k2,b9,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,k5,h.q.ha,p7,p8,p5,k2,b9,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[k7,k3,k9,h.q.hs,p7,p8,p5,k2,b9,ur,hk,rv,q4,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[k9,k5,h.q.ha,h.q.hs,p7,p8,p5,k2,b9,av,cm,ie,hs,lmu,xmu,q4,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[k3,k9,p7,p8,p5,k2,ut,uv,cm,ie,hk,lmu,xmu,q4,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exfalso;linarith only[q4,q2]
     ·linarith only[k3,k9,h.q.hs,p7,p8,p5,k2,b9,ur,hk,rv,xmu,q4,y,q1,q6,j2]
     ·linarith only[k3,k9,h.q.hs,p7,p8,p5,k2,b9,ur,hk,rv,xmu,y,q1,q6,q2,j2]
     ·linarith only[k3,k9,p7,p8,p5,k2,b9,ur,cm,ie,hk,rv,xmu,y,q3,q1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k3:=h.q.he.1;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p1:=h.q.ha;have p2:=h.q.hX;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,g3⟩|⟨q4,g3⟩|⟨q4,g3⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,hw,high.eq,wax0]
   ·linarith only[k7,p2,k5,p1,p7,p8,p5,k2,b9,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[k7,k8,p2,k3,k9,k5,p1,p7,p8,p5,k2,b9,av,hg,high.eq,wax0,wax1]
   ·linarith only[k7,k3,k9,k5,p1,p7,p8,p5,k2,b9,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q3|q3
    ·rcases step53 r (716) with q1|q1
     ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,high.eq,wax0,q1]
     ·linarith only[k7,k8,k9,k5,p7,p5,k2,ut,av,hg,la,high.eq,wax0,wax1,wax2,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q6,f1,q9,o7⟩
     ·linarith only[k7,k8,k3,k9,p7,p8,p5,k2,b9,ie,q4,wax0,wax1,wax2,q3,q1]
     ·rcases step53 r (718) with q2|q2
      ·exfalso;linarith only[k5,p7,p8,hg,ie,high.eq,wax0,q3,f1,q2]
      ·linarith only[k7,k8,k3,k9,p7,p8,p5,k2,uv,q4,wax0,wax1,wax2,q1,q6,q2]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (341) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (343) with q0|q0
       ·rcases step53 r (682) with q5|q5
        ·exfalso;linarith only[k5,k6,p1,hg,ie,lm,q5]
        ·rcases h.vCases with q7|⟨q7,o5,t3,t6,t4,m5⟩
         ·rcases h.uCases with j0|⟨j0,m6,t8,m7,m8⟩
          ·rcases splitGap53 h.modT (by decide) (342) with j4|j4
           ·rcases step53 p (1346) with j5|j5
            ·linarith only[k7,p2,p7,p5,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q5,q7,j0,j4,j5]
            ·linarith only[k7,p2,k9,p7,p5,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q5,q7,j0,j5]
           ·rcases step53 k (853) with j5|j5
            ·linarith only[k7,p2,p7,p5,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q5,q7,j0,j5]
            ·linarith only[k7,p2,k9,p1,p7,p5,q4,wax0,wax1,wax2,q6,q2,q0,q5,q7,j0,j5]
          ·exfalso;linarith only[k4,k5,k6,hg,lm,q2,t8]
         ·exfalso;linarith only[q3,t4]
       ·rcases step53 r (682) with q5|q5
        ·exfalso;linarith only[k5,k6,p1,hg,ie,lm,q5]
        ·rcases h.vCases with q7|⟨q7,o5,t3,t6,t4,m5⟩
         ·rcases h.uCases with j0|⟨j0,m6,t8,m7,m8⟩
          ·rcases step53 p (1310) with j4|j4
           ·rcases step53 i (0) with j5|j5
            ·exfalso;linarith only[k1,high.eq,high.w5,q4,wax0,q2,q5,j4,j5]
            ·rcases step53 T (1379) with j8|j8
             ·linarith only[k7,p2,k5,p7,p5,ie,lm,high.eq,q4,wax0,wax1,wax2,q6,q5,j0,j5,j8]
             ·rcases step53 k (852) with j9|j9
              ·exfalso;linarith only[k5,k6,ie,lm,high.eq,q4,wax0,j9]
              ·linarith only[k7,p2,p7,p5,k1,ie,high.eq,q4,wax0,wax1,wax2,q6,q5,q7,j0,j5,j9]
           ·rcases step53 i (0) with j5|j5
            ·linarith only[k7,p2,p7,p5,k1,lm,high.eq,q4,wax0,wax1,wax2,q2,q0,q5,q7,j0,j5]
            ·linarith only[k7,p2,p7,p5,ie,lm,high.eq,q4,wax0,wax1,wax2,q0,q5,q7,j0,j4,j5]
          ·exfalso;linarith only[k4,k5,k6,hg,lm,q2,t8]
         ·exfalso;linarith only[un,q0,t4]
      ·rcases h.uCases with q0|⟨q0,j1,y6,y5,y8⟩
       ·rcases step53 p (1328) with q5|q5
        ·rcases step53 T (1364) with q7|q7
         ·rcases step53 k (853) with j0|j0
          ·exfalso;linarith only[k5,un,ie,lm,high.eq,high.w5,q4,wax0,q6,q5,q7,j0]
          ·linarith only[k7,p2,p7,p5,k1,ie,high.eq,high.w5,q4,wax0,wax1,wax2,q6,q0,q5,q7,j0]
         ·rcases step53 k (853) with j0|j0
          ·linarith only[k7,p2,k5,p7,p5,k1,ie,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,j0]
          ·linarith only[k7,p2,k5,p7,p5,k1,ie,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q5,j0]
        ·rcases step53 k (853) with q7|q7
         ·linarith only[k7,p2,k5,p7,p5,ie,high.eq,high.w5,q4,wax0,wax1,wax2,q6,q2,q0,q5,q7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
          ·linarith only[k7,p2,k3,k9,p7,p5,k1,ay,ie,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,j0]
          ·rcases step53 T (1371) with j4|j4
           ·linarith only[k7,p2,k3,k9,p7,p5,ie,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q7,j4]
           ·linarith only[k7,p2,k3,k9,p7,p5,k1,ie,high.eq,q4,wax0,wax1,wax2,q2,q0,q7,j4]
       ·rcases step53 k (853) with q5|q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·exfalso;linarith only[k5,ay,ie,lm,high.eq,q4,wax0,q2,q5,q7]
         ·rcases step53 r (684) with j0|j0
          ·exfalso;linarith only[k5,ya,hg,ie,lm,q2,q7,j0]
          ·linarith only[k7,p2,k5,p7,p5,k1,um,ie,high.eq,high.w5,q4,wax0,wax1,wax2,q6,q5,j0]
        ·rcases step53 r (684) with q7|q7
         ·exfalso;linarith only[hg,high.eq,wax0,y6,q5,q7]
         ·rcases splitGap53 h.q.hp (by decide) (342) with j0|j0
          ·linarith only[k7,p2,k9,p7,p5,k1,uv,high.eq,q4,wax0,wax1,wax2,q6,q0,q5,q7,j0]
          ·linarith only[k7,p2,k3,k9,p7,p5,k1,uv,high.eq,q4,wax0,wax1,wax2,q6,q0,q5,j0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
     ·rcases step53 r (682) with q2|q2
      ·exfalso;linarith only[k5,k6,p1,hg,lm,high.eq,q8,q2]
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·linarith only[k7,p2,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,f2,j6,q1,q2,q0]
       ·exfalso;linarith only[k4,k6,hg,high.eq,high.w2,q1,q0,j1]
     ·rcases h.vCases with q2|⟨q2,j2,g8,j3,t2,t5⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,y6,y5⟩|⟨q0,j1,y6,y5⟩
       ·exfalso;linarith only[q3,q0]
       ·linarith only[k7,p2,k3,k9,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,j6,q1,q2,q0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·exfalso;linarith only[ay,j1,q5]
        ·rcases step53 p (3389) with q7|q7
         ·linarith only[k7,p2,p7,p5,ut,ie,high.eq,q4,wax0,wax1,wax2,q3,q8,q1,q2,y5,q7]
         ·linarith only[k7,p2,k3,k9,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,q2,j1,q7]
       ·linarith only[k7,p2,k9,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,q1,q2,y6,y5]
      ·linarith only[k7,p2,k9,p7,p5,b9,ie,high.eq,q4,wax0,wax1,wax2,j6,q1,q2,j2,t5]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases step53 k (853) with q2|q2
      ·exfalso;linarith only[k4,lm,high.eq,q4,wax0,q8,q1,q2]
      ·linarith only[k7,p2,k9,p1,p7,p5,ut,hg,high.eq,wax0,wax1,wax2,q3,f2,j6,q1,q2]
     ·exfalso;linarith only[k4,k9,high.w2,f2,q1,q6]
    ·linarith only[k7,p2,k3,k5,p7,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
    ·linarith only[k7,p2,k3,k5,p7,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[k7,k8,p2,k3,p1,p7,p5,b9,k1,av,ie,lm,high.eq,high.w2,q4,wax0,y7]
    ·linarith only[k7,k8,p2,k3,p1,p7,p5,b9,k1,av,ie,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,k5,p7,p8,p5,k2,b9,av,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,k5,p7,p8,p5,k2,b9,av,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,p7,p8,p5,k2,b9,av,lm,la,high.eq,high.w2,q4,g3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x398
section ProofsLocalPay72PriceProofF12863x399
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
theorem pay72PriceProofF12863x399:Rules53 .f 1024 ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k3:=h.q.he.1;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p0:=h.q.hr;have p2:=h.q.hX;have p4:=h.limit;have p5:=h.cz;have p7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[k7,k9,p7,p5,k2,b9,un,ue,ezr,erz,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[k3,k5,k6,p7,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases splitGap53 h.modT (by decide) (514) with q2|q2
     ·rcases step53 w (0) with q0|q0
      ·linarith only[k7,k8,p2,p0,p7,p5,k1,re,av,ur,ezr,erz,t0,y0,q6,q0]
      ·linarith only[k7,k8,p2,k3,k5,p7,p5,av,ezr,erz,az,t0,y0,q6,q2,q0]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,k1,av,ezr,erz,t0,y0,q2]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p7,p5,av,ezr,erz,az,t0,y0,q3,j2]
    ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ez,t0,y0,q3,q1,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[k7,k8,p2,k3,p0,p7,p5,b9,un,ezr,hz.hw,t0,y0,f1,q9,q2]
     ·linarith only[k7,k8,p2,k3,k5,p7,p5,p4,k1,ut,ez,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,ezr,t0,y0,q1,q2,j2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,f1,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,b9,un,ez,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,p7,p5,p4,ut,ez,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,ut,ez,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,b9,un,ez,ezr,t0,y0,q9,j2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,b9,un,ez,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,b9,un,ez,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
    ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,ut,ez,erz,t0,y0,q1,f1,q9]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,b9,un,ezr,erz,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p7,p5,p4,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,ut,ez,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q2,j2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,p7,p5,p4,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,b9,un,ezr,erz,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p7,p5,p4,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,j1]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,ut,ez,ezr,hz.hw,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,p0,p7,p5,p4,ut,ez,ezr,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q9,j2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,p7,p5,p4,ut,ez,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p7,p5,p4,ut,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p7,p5,b9,un,ezr,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k3,k5,p7,p5,p4,ut,ez,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,p2,k6,p0,p7,p5,p4,ut,ez,erz,t0,y0,q1,q0,j1]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,ut,erz,t0,y0,q1,q9,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,p2,k3,k5,k6,p0,p7,p5,p4,ut,erz,t0,y0,q1,q0]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with q3|⟨q3,q8,f2⟩
   ·rcases h.neg hz with q1|⟨q1,q6⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·exfalso;linarith only[k5,ez,kwz,tf,q2]
     ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[k7,k8,p2,k4,p7,h.so,p5,k2,ut,ez,kwz,y0,q3,q0,q5]
       ·linarith only[k7,k8,p2,k4,k9,p7,h.so,p5,k2,ut,y0,q3,q2,q0,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[k7,k8,p2,k9,p7,p5,k2,b9,tf,y0,q1,q0,y5,y4,ve]
    ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
     ·exfalso;linarith only[k4,k5,tf,q6,q2]
     ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[k7,k8,p2,k4,p7,p5,k2,ut,ez,kwz,y0,q3,q1,q0,q5]
       ·linarith only[k7,k8,p2,k9,p7,p5,k2,ut,kwz,y0,q3,q1,q2,q0,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       rcases splitGap53 h.q.hp (by decide) (128) with q5|q5
       ·exfalso;linarith only[tf,q6,q0,ve,q5]
       ·linarith only[k7,k8,p2,k9,p7,p5,k2,b9,kz,y0,q6,q0,y4,ve,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j2,g8,j3,t2⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·exfalso;linarith only[k5,ez,kwz,tf,q0]
      ·linarith only[k7,k8,p2,k4,k9,p7,h.so,p5,k2,kwz,y0,q3,q8,q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
      ·exfalso;linarith only[k5,ez,kwz,tf,q0]
      ·rcases step53 T (10) with q5|q5
       ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,uk,tf,y0,q8,q6,q2,g8,q5]
       ·rcases h.neg hz with q7|⟨q7,o5⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j0|j0
         ·exfalso;linarith only[um,q5,j0]
         ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,um,uk,y0,q8,q0,q7,j0]
        ·linarith only[k7,k8,p2,k4,k9,p7,p5,k2,um,kwz,y0,q8,q6,g8,q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨g2,g0⟩|⟨g2,g0⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,g0,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,g2,g0,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,ef,gr,her,hw,g0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k4:=h.q.he.2;have k6:=h.q.hv.2;have k7:=h.q.hc;have k9:=h.q.hi;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[k7,k4,k9,k6,p7,p8,p5,k2,b9,uv,hg,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k4,k9,k6,p7,p8,p5,k2,b9,uv,hg,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k4,k9,k6,p7,p8,p5,k2,b9,uv,hg,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q8,f2,j6,y3,o6⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·rcases step53 w (0) with q2|q2
      ·linarith only[k7,k9,h.q.hr,p7,p5,k2,re,ut,hk,q4,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[k7,k4,p7,p8,p5,k2,re,ut,hs,q4,wax0,wax1,wax2,q3,q1,q2]
     ·rcases h.uCases with q2|⟨q2,j2,g8,j3,t2⟩
      ·linarith only[k7,k4,p7,p8,p5,k2,re,ue,hs,q4,wax0,wax1,wax2,q3,q1,q2]
      ·linarith only[k7,k4,k6,p7,p5,k2,uk,ur,hk,q4,wax0,wax1,wax2,q3,q6,q2,g8]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[k4,vr,q1]
     ·linarith only[k7,k4,k9,p7,p8,p5,k2,b9,hs,q4,wax0,wax1,wax2,q3,o6,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,cm,hs,hX,lmu,xmu,q4,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[k4,k9,k6,p7,p8,p5,k2,b9,uv,cm,hs,lmu,xmu,q4,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exfalso;linarith only[q4,q2]
     ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
      ·rcases h.cash67 with q5|⟨q5,g6⟩
       ·rcases step53 w (0) with q7|q7
        ·linarith only[k9,h.q.hr,p7,p5,k2,re,ut,hk,xmu,q4,y,q1,q6,j2,q0,q5,q7]
        ·linarith only[k4,p7,p8,p5,k2,re,ut,hs,xmu,q4,y,q1,q6,j2,q0,q5,q7]
       ·rcases h.uCases with q7|⟨q7,o5,t3,t6,t4⟩
        ·linarith only[k4,p7,p8,p5,k2,re,ue,hs,xmu,q4,y,q1,q6,j2,q0,q5,q7]
        ·linarith only[k4,k6,p7,p5,k2,uk,ur,hk,xmu,q4,y,q1,q6,j2,q0,g6,q7,t3]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[k4,vr,q5]
       ·linarith only[k4,k9,p7,p8,p5,k2,b9,hs,xmu,q4,y,q1,q6,j2,q0,y4,q5]
     ·linarith only[k4,k9,p7,p8,p5,k2,ut,uv,ue,hs,rv,xmu,y,q1,q6,q2,j2]
     ·linarith only[k4,k9,p7,p8,p5,k2,ut,uv,ue,hs,rv,xmu,y,q1,q6,q2,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p1:=h.q.ha;have p2:=h.q.hX;have p5:=h.cz;have p7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,g3⟩|⟨q4,g3⟩|⟨q4,g3⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hg,hw,high.eq,wax0]
   ·linarith only[k7,p2,k4,k6,p7,p5,k2,b9,un,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[k7,k8,p2,k4,k9,k6,p7,p5,k2,b9,un,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[k7,k4,k9,k6,p7,p5,k2,b9,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q3|q3
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with q2|q2
      ·exfalso;linarith only[k4,k5,k6,p1,p7,h.so,hg,high.eq,wax0,q2]
      ·linarith only[k7,k8,k4,k9,p7,p5,k2,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
     ·exfalso;linarith only[k4,hg,high.eq,wax0,q3,q6,q9]
    ·linarith only[k7,k8,k4,k9,k6,p7,h.so,p5,k2,b9,uv,q4,wax0,wax1,wax2,q3]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·exfalso;linarith only[k4,k5,k6,p1,hg,lm,q2]
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·rcases h.uCases with q5|⟨q5,g6,o3,o4,m3⟩
        ·rcases step53 T (1379) with q7|q7
         ·rcases step53 p (1295) with j0|j0
          ·rcases step53 k (852) with j4|j4
           ·exfalso;linarith only[k5,k6,ie,lm,high.eq,q4,wax0,j4]
           ·linarith only[k7,p2,k4,p7,p5,k1,high.eq,q4,wax0,wax1,wax2,q6,q0,q5,q7,j0,j4]
          ·rcases splitGap53 h.modT (by decide) (344) with j4|j4
           ·rcases step53 a (0) with j5|j5
            ·rcases splitGap53 h.modT (by decide) (343) with j8|j8
             ·linarith only[k7,p2,p1,p7,p5,k1,ie,lm,high.eq,q4,wax0,wax1,wax2,q6,q0,q5,j8]
             ·linarith only[k7,p2,p7,p5,k1,ie,lm,high.eq,q4,wax0,wax1,wax2,q2,q0,q5,j5,j8]
            ·rcases step53 i (0) with j8|j8
             ·linarith only[k7,p2,k4,p7,p5,k1,lm,high.eq,q4,wax0,wax1,wax2,q6,q0,q5,j5,j8]
             ·linarith only[k7,p2,p7,p5,ie,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q5,j4,j8]
           ·exfalso;linarith only[un,q7,j4]
         ·rcases step53 k (852) with j0|j0
          ·exfalso;linarith only[k5,k6,ie,lm,high.eq,q4,wax0,j0]
          ·linarith only[k7,p2,k4,p7,p5,k1,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q5,q7,j0]
        ·rcases splitGap53 h.q.hp (by decide) (341) with q7|q7
         ·exfalso;linarith only[k4,k5,k6,hg,lm,o3,q7]
         ·linarith only[k7,p2,k6,p7,p5,k1,um,ie,high.eq,high.w5,q4,wax0,wax1,wax2,q6,q0,q7]
       ·exfalso;linarith only[q3,y8]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·exfalso;linarith only[k4,k5,k6,p1,hg,lm,q1]
     ·rcases step53 p (3358) with q2|q2
      ·linarith only[k7,p2,k4,k5,k6,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,j6,q2]
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·rcases step53 a (0) with q5|q5
        ·linarith only[k7,p2,p7,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,j6,q1,q0,q5]
        ·linarith only[k7,p2,k4,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,f2,j6,q2,q0,q5]
       ·linarith only[k7,p2,k4,k6,p7,p5,b9,high.eq,high.w2,q4,wax0,wax1,wax2,j6,q0,j1,y4]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases h.highCash64 high with ⟨q2,j2⟩|q2|⟨q2,j2,g8,j3⟩|⟨q2,j2,g8,j3⟩
      ·exfalso;linarith only[q3,q2]
      ·rcases step53 i (0) with q0|q0
       ·linarith only[k7,p2,k4,p7,p5,ut,lm,high.eq,q4,wax0,wax1,wax2,q3,j6,q1,q2,q0]
       ·exfalso;linarith only[k4,q8,q1,q0]
      ·linarith only[k7,p2,k4,p7,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,q1,j2,g8,j3]
      ·linarith only[k7,p2,k4,p7,p5,ut,lm,high.eq,high.w5,q4,wax0,wax1,wax2,q3,q8,q1,j3]
     ·exfalso;linarith only[k4,k9,high.w2,f2,q1,q6]
    ·linarith only[k7,p2,k5,k6,p7,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
    ·linarith only[k7,p2,k4,k5,p7,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
     ·linarith only[k7,k8,p2,k4,k5,k6,p7,p5,k1,av,lm,high.eq,high.w2,q4,wax0,y7,q8]
     ·linarith only[k7,k8,p2,k4,k6,p1,p7,p5,ut,high.eq,high.w2,q4,wax0,y7,q3,q8,j6]
     ·linarith only[k7,k8,p2,k4,p7,p5,ut,ie,lm,high.eq,high.w2,high.w5,q4,wax0,y7,q3,j6]
     ·linarith only[k7,k8,p2,k5,k6,p7,p5,ut,ie,lm,high.eq,q4,wax0,y7,q3,q8,j6]
     ·linarith only[k7,k8,p2,k4,k5,p7,p5,ut,ie,lm,high.eq,q4,wax0,y7,q3,q8,j6]
    ·linarith only[k7,k8,p2,k4,k5,k6,p7,p5,k1,ut,av,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q3|⟨q3,q8⟩|q3
   ·linarith only[k8,p2,k4,k9,k6,p7,p5,k2,b9,un,av,la,high.eq,q4,g3,y,q3]
   ·linarith only[p2,k4,k9,k6,p7,p5,k2,b9,un,av,la,high.eq,q4,g3,y,q3,q8]
   ·linarith only[k8,p2,k4,k5,k6,p7,p5,k1,ut,av,lm,high.eq,high.w2,q4,g3,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k4,k9,p7,p5,k2,b9,un,av,lm,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k4,k9,p7,p5,k2,b9,un,av,lm,la,high.eq,high.w2,q4,g3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x399
section ProofsLocalPay72PriceProofF12863x411tr11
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
theorem pay72PriceProofF12863x411tr11 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k3:=h.q.he.1;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p0:=h.q.hr;have p4:=h.limit;have p5:=h.cz;have p7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[k7,k9,h.q.hK,p7,p5,h.pay.pos,b9,h.oddLimit,un,ue,yn,ezr,t0,l0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[k3,k5,k6,p7,h.so,hmin,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[k7,k8,p7,p5,h.pay.floor,re,un,ur,hmin,ezr,erz,az,hz.hw,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩
    ·rcases h.cash67 with q2|⟨q2,j2⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[k7,k8,k5,p7,p5,un,hmin,ez,ezr,erz,az,hz.hw,t0,y0,q3,j2]
    ·linarith only[k7,k8,k5,p0,p7,p5,p4,b9,ut,hmin,ez,ezr,t0,y0,q3,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[k7,k8,k3,k9,k5,p7,p5,re,ut,hmin,erz,t0,y0,q1,q9,q2]
     ·linarith only[k7,k8,k3,k5,k6,p0,p7,p5,p4,ut,hmin,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q2,j2]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,ut,hmin,ezr,erz,t0,y0,q1,f1,q2]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,ut,hmin,ezr,erz,t0,y0,q1,q2]
     ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ez,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,k9,p7,p5,re,ut,hmin,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,k3,k6,p7,p5,p4,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,p7,p5,b9,un,hmin,ezr,erz,hz.hw,t0,y0,f1,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ez,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,b9,re,un,ue,hmin,ezr,hz.hw,t0,y0,j2,q0]
      ·linarith only[k7,k8,k3,k6,p7,p5,p4,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,p7,p5,b9,un,hmin,ezr,erz,hz.hw,t0,y0,f1,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k9,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,re,ut,ue,hmin,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,k3,k6,p7,p5,p4,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,p7,p5,b9,un,hmin,ezr,erz,hz.hw,t0,y0,f1,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q2]
    ·linarith only[k7,k8,k5,p0,p7,p5,ut,hmin,ez,ezr,erz,t0,y0,q1,f1,q9]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,re,ut,ue,hmin,erz,hz.hw,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,b9,un,hmin,ezr,erz,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k5,p7,p5,b9,un,hmin,ez,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,b9,un,hmin,ez,ezr,erz,t0,y0,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,b9,un,hmin,ez,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,re,ut,ue,hmin,ezr,erz,t0,y0,q1,j2,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,b9,re,un,ue,hmin,ezr,hz.hw,t0,y0,q2,q0]
      ·linarith only[k7,k8,k3,k5,p7,p5,p4,ut,hmin,ez,ezr,erz,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,k9,p7,p5,b9,un,hmin,ezr,erz,hz.hw,t0,y0,q2,q0]
      ·linarith only[k7,k8,k3,k6,p7,p5,p4,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,b9,re,un,ue,hmin,ezr,hz.hw,t0,y0,j2,q0]
      ·linarith only[k7,k8,k3,p7,p5,p4,ut,hmin,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q1,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,k3,p7,p5,re,ut,ue,hmin,ezr,erz,t0,y0,q1,q2,q0]
      ·linarith only[k7,k8,k3,k6,p7,p5,p4,ut,hmin,ezr,erz,hz.hw,t0,y0,q1,q0]
      ·linarith only[k7,k8,k3,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0,j1]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,b9,un,hmin,ezr,hz.hw,t0,y0,q9,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q0]
     ·linarith only[k7,k8,k3,k6,p0,p7,p5,p4,b9,un,hmin,ezr,hz.hw,t0,y0,q2]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   linarith only[k7,k8,h.q.he.2,k9,p7,p5,h.pay.pos,ut,uv,uk,hmin,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k4:=h.q.he.2;have k8:=h.q.hL;have k9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨g2,g0⟩|⟨g2,g0⟩
  ·rcases hf with q3|q3
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,k8,k4,k9,h.q.ha,h.b0,h.so,h.cz,k2,b9,un,av,hmin,hg,g2,g0,q1]
    ·linarith only[h.q.hc,k8,k4,k9,h.q.hv.2,h.b0,h.so,h.cz,k2,b9,uv,hmin,hg,g2,g0,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,k8,k4,k9,h.q.ha,h.b0,h.so,h.cz,k2,b9,un,av,hmin,hg,g2,g0,q1]
    ·linarith only[h.q.hc,k8,k4,k9,h.q.hv.2,h.b0,h.so,h.cz,k2,b9,uv,hmin,hg,g2,g0,q1]
  ·linarith only[k8,k4,k9,h.b0,h.so,h.cz,k2,b9,uv,cm,hmin,ie,gr,her,g2,g0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k4:=h.q.he.2;have k7:=h.q.hc;have k9:=h.q.hi;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hmin,hg,hs,lmu,wax0,wax1,q3]
    ·linarith only[k7,k4,k9,p7,p5,k2,b9,un,uv,hmin,hg,hk,hs,lmu,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hmin,hg,hs,wax0,wax1,wax3,q3]
    ·linarith only[k7,k4,k9,p7,p5,k2,b9,un,uv,hmin,hg,hk,hs,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k4,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hmin,hg,hs,lmu,wax0,wax3,q3]
    ·linarith only[k7,k4,k9,p7,p5,k2,b9,un,uv,hmin,hg,hk,hs,lmu,wax0,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q8,f2,j6,y3,o6⟩
    ·linarith only[k7,k9,p7,p8,p5,k2,b9,h.oddLimit,ur,ue,yn,hmin,hk,q4,wax0,wax2,q3]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[k4,vr,q1]
     ·linarith only[k7,k9,p7,p8,p5,k2,b9,hmin,ie,hk,q4,wax0,wax2,q3,o6,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[k4,k9,p7,p8,p5,k2,un,ut,av,ue,cm,hmin,hs,rv,lmu,q4,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[k4,k9,p7,p5,k2,b9,un,uv,cm,hmin,hk,hs,lmu,q4,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exfalso;linarith only[hmin,q4,q2]
     ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
      ·linarith only[k9,h.q.hK,p7,p5,k2,b9,ur,ue,hmin,hk,q4,y,q3,q1,q6,j2,q0]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[k4,vr,q5]
       ·linarith only[k9,p7,p8,p5,k2,b9,hmin,ie,hk,q4,y,q1,q6,j2,q0,y4,q5]
     ·linarith only[k4,p7,p8,p5,k2,h.pay.floor,ut,uv,av,ue,hmin,hk,rv,y,q1,q6,q2,j2]
     ·linarith only[k4,p7,p8,p5,k2,h.pay.floor,ut,uv,av,ue,cm,hmin,hk,rv,y,q1,q6,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p1:=h.q.ha;have p5:=h.cz;have p7:=h.b0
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
  rcases h.bucket hg with q4|⟨q4,g3⟩|⟨q4,g3⟩|⟨q4,g3⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k5,k6,p1,p7,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[k7,k4,k5,p7,p5,k2,b9,un,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-718) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (922) with q1|q1
     ·linarith only[k7,k8,k9,p7,h.so,p5,k2,b9,un,uv,hg,ie,high.eq,wax0,wax1,q3,q1]
     ·rcases splitMultiple53 h4 (by decide) (384) with q2|q2
      ·linarith only[k7,k8,k9,p7,h.so,p5,k2,b9,un,uv,ie,q4,wax0,wax1,q1,q2]
      ·rcases splitMultiple53 hgap (by decide) (102) with q0|q0
       ·linarith only[k7,k8,k9,k6,p7,h.so,p5,k2,b9,uv,hg,ie,high.eq,wax0,wax1,q2,q0]
       ·linarith only[k7,k8,k4,k9,p7,p5,k2,b9,un,uv,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[k7,k8,k4,k9,p7,p5,k2,b9,un,av,hmin,hg,la,high.eq,wax0,wax1,q3]
   ·linarith only[k7,k4,k9,p7,p5,k2,b9,un,uv,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·linarith only[k7,k8,k4,k9,p7,h.so,p5,k2,b9,un,av,hmin,hg,la,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.modT (by decide) (686) with q2|q2
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·rcases step53 i (0) with q5|q5
        ·linarith only[k7,k4,p1,p7,p5,k1,av,hmin,lm,high.eq,q4,wax0,wax1,wax2,q6,q0,q5]
        ·linarith only[k7,k4,p1,p7,p5,av,hmin,lm,high.eq,q4,wax0,wax1,wax2,q6,q2,q0,q5]
       ·exfalso;linarith only[q3,y8]
      ·rcases splitMultiple53 h4 (by decide) (768) with q0|q0
       ·linarith only[k7,k4,k5,k6,p7,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q2,q0]
       ·rcases splitMultiple53 hgap (by decide) (342) with q5|q5
        ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q2,q0,q5]
        ·rcases splitMultiple53 hwke (by decide) (2224) with q7|q7
         ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,q5,q7]
         ·rcases splitMultiple53 hkpe (by decide) (428) with j0|j0
          ·exfalso;linarith only[k5,p1,ie,lm,high.eq,q4,wax0,q5,q7,j0]
          ·rcases splitMultiple53 hgap (by decide) (343) with j4|j4
           ·rcases h.vCases with j5|⟨j5,w7,t9,w8,w0,x5⟩
            ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,j0,j4,j5]
            ·exfalso;linarith only[un,q2,w0]
           ·rcases splitMultiple53 hkpe (by decide) (429) with j5|j5
            ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,j4,j5]
            ·rcases splitMultiple53 hgap (by decide) (344) with j8|j8
             ·rcases h.vCases with j9|⟨j9,w9,w1,m0,w3,x6⟩
              ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,j5,j8,j9]
              ·exfalso;linarith only[un,q2,w3]
             ·rcases splitMultiple53 hwke (by decide) (2237) with j9|j9
              ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,j8,j9]
              ·rcases splitMultiple53 h.hd (by decide) (129) with j7|j7
               ·exfalso;linarith only[high.eq,q4,wax0,j8,j9,j7]
               ·rcases splitMultiple53 hkpe (by decide) (433) with f7|f7
                ·exfalso;linarith only[h.q.he.1,k5,p1,ie,lm,high.eq,q4,wax0,j7,f7]
                ·rcases splitMultiple53 hgap (by decide) (347) with f3|f3
                 ·rcases h.vCases with f5|⟨f5,x7,x8,x9,m9,u0⟩
                  ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,j7,f3,f5]
                  ·exfalso;linarith only[un,q2,m9]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with f5|f5
                  ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,f3,f5]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with f4|f4
                    ·exfalso;linarith only[k4,k5,k6,p1,lm,q4,wax0,f0,f4]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with g5|g5
                     ·exfalso;linarith only[q4,wax0,f0,f4,g5]
                     ·rcases splitGap53 h.modT (by decide) (702) with f6|f6
                      ·rcases h.vCases with f8|⟨f8,u1,u2,u3,x1,u4⟩
                       ·linarith only[k7,k4,p1,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,g5,f6,f8]
                       ·exfalso;linarith only[un,q2,x1]
                      ·rcases splitMultiple53 h4 (by decide) (786) with f8|f8
                       ·linarith only[k7,k4,k5,p7,p5,k1,av,ie,lm,high.eq,high.w2,q4,wax0,wax1,wax2,f6,f8]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with f9|f9
                        ·exfalso;linarith only[h.q.he.1,k5,p1,ie,lm,high.eq,q4,wax0,f8,f9]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with g1|g1
                         ·exfalso;linarith only[k4,hg,high.eq,wax0,f8,f9,g1]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with g9|g9
                          ·rcases h.vCases with g7|⟨g7,u5,u6,u7,x2,u8⟩
                           ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,g1,g9,g7]
                           ·exfalso;linarith only[un,f6,x2]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with g7|g7
                           ·linarith only[k7,k5,p7,p5,k1,un,av,ie,high.eq,high.w2,q4,wax0,wax1,wax2,f6,g9,g7]
                           ·rcases splitMultiple53 hgap (by decide) (351) with y2|y2
                            ·rcases h.vCases with y1|⟨y1,u9,b1,b2,x3,b3⟩
                             ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,g7,y2,y1]
                             ·exfalso;linarith only[un,f6,x3]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with y1|y1
                             ·exfalso;linarith only[k5,k6,p1,ie,lm,high.eq,q4,wax0,y2,y1]
                             ·rcases splitMultiple53 hgap (by decide) (352) with o0|o0
                              ·rcases h.vCases with y9|⟨y9,b4,b5,b6,x4,b7⟩
                               ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,y1,o0,y9]
                               ·exfalso;linarith only[un,f6,x4]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with y9|y9
                               ·exfalso;linarith only[k4,k5,k6,p1,lm,high.eq,q4,wax0,o0,y9]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with o1|o1
                                ·exfalso;linarith only[high.eq,q4,wax0,o0,y9,o1]
                                ·rcases splitMultiple53 hgap (by decide) (355) with o2|o2
                                 ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q6,o1,o2]
                                 ·linarith only[k7,k4,k5,p7,p5,k1,av,ie,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q6,o2]
                   ·rcases h.vCases with f4|⟨f4,m1,w4,m2,w6,b8⟩
                    ·linarith only[k7,k4,k6,p7,p5,k1,av,lm,high.eq,q4,wax0,wax1,wax2,q6,f5,f0,f4]
                    ·exfalso;linarith only[un,q2,w6]
    ·rcases step53 p (6773) with q1|q1
     ·linarith only[k7,k5,k6,p7,p5,ut,hmin,ie,high.eq,q4,wax0,wax1,wax2,q3,f2,j6,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q2|q2
      ·rcases h.vCases with q0|⟨q0,j1,y6,y5,y8,y4⟩
       ·rcases step53 i (0) with q5|q5
        ·linarith only[k7,p1,p7,p5,ut,hmin,lm,high.eq,q4,wax0,wax1,wax2,q3,f2,j6,q0,q5]
        ·linarith only[k7,k4,p1,p7,p5,ut,lm,high.eq,q4,wax0,wax1,wax2,q3,q1,q2,q0,q5]
       ·linarith only[k7,k4,k6,p7,p5,b9,hmin,high.eq,high.w2,q4,wax0,wax1,wax2,j6,q0,j1,y4]
      ·rcases splitMultiple53 hkpe (by decide) (430) with q0|q0
       ·linarith only[k7,k5,p1,p7,p5,ut,high.eq,high.w2,q4,wax0,wax1,wax2,q3,q8,j6,q2,q0]
       ·linarith only[k7,k5,k6,p1,p7,p5,ut,high.eq,high.w2,q4,wax0,wax1,wax2,q3,f2,j6,q0]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·linarith only[k7,k4,p1,p7,p5,ut,hmin,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6,q1]
     ·exfalso;linarith only[k4,k9,high.w2,f2,q1,q6]
    ·linarith only[k7,k5,k6,p7,p5,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
    ·linarith only[k7,k5,k6,p7,p5,ut,hmin,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[k7,k8,k4,k5,p7,p5,k1,ut,av,hmin,ie,lm,high.eq,high.w2,q4,wax0,y7]
    ·linarith only[k7,k8,k4,k5,p7,p5,k1,ut,av,hmin,ie,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,k4,k9,p7,p5,k2,b9,un,av,hmin,lm,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,k4,k9,p7,p5,k2,b9,un,av,cm,hmin,lm,la,high.eq,high.w2,q4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,k4,k9,p7,p5,k2,b9,un,av,hmin,lm,la,high.eq,high.w2,q4,g3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x411tr11
section ProofsLocalPay72PriceProofF12863x215tr0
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
theorem pay72PriceProofF12863x215tr0:Rules53 .f 128 ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k3:=h.q.he.1;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p0:=h.q.hr;have p2:=h.q.hX;have p4:=h.limit;have p5:=h.cz;have p6:=h.bi;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[k7,k9,h.q.hs,p6,p5,k2,b9,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with q3|⟨q3,q8,f2⟩
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩|⟨q1,q6,f1,q9⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[k7,k8,p2,k9,p6,p5,p4,un,uv,rb,ez,ezr,t0,y0,q3,q6]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q3,q2]
     ·exfalso;linarith only[q6,q2]
     ·linarith only[k7,k8,p2,k9,k5,p6,p5,b9,un,ezr,erz,hz.hw,t0,y0,q9,q2]
     ·linarith only[k7,k8,p2,k3,k5,p0,p6,p5,p4,ut,ez,erz,t0,y0,q3,q2]
     ·linarith only[k7,k8,p2,k5,p0,p6,p5,p4,b9,ut,ezr,erz,t0,y0,q2,j2]
     ·linarith only[k7,k8,p2,k3,p0,p6,p5,ut,ez,ezr,erz,t0,y0,q3,f1,q2]
     ·linarith only[k7,k8,p2,k5,p6,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q2]
     ·linarith only[k7,k8,p2,k5,p0,p6,p5,p4,ut,ez,ezr,erz,t0,y0,q3,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q3,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q6,q0]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,g6⟩|q5|q5|q5
       ·exfalso;linarith only[q3,q5]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[k7,k8,p2,k3,k9,p0,p6,p5,ut,erz,hz.hw,t0,y0,q3,q0,q5]
       ·linarith only[k7,k8,p2,k3,k6,p0,p6,p5,p4,ut,erz,hz.hw,t0,y0,q3,q5]
       ·linarith only[k7,k8,p2,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q5,g6]
       ·linarith only[k7,k8,p2,k3,p0,p6,p5,ut,ezr,erz,t0,y0,q3,f1,q9,q5]
       ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q5]
       ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,g6⟩|q5|q5|q5
       ·exfalso;linarith only[q3,q5]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[k7,k8,p2,k9,p0,p6,p5,ut,ezr,erz,t0,y0,q3,q2,j1,q5]
       ·linarith only[k7,k8,p2,k3,k6,p0,p6,p5,p4,ut,erz,hz.hw,t0,y0,q3,q5]
       ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,g6]
       ·linarith only[k7,k8,p2,k3,p0,p6,p5,ut,ezr,erz,t0,y0,q3,f1,q9,q5]
       ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q5]
       ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q5]
      ·linarith only[k7,k8,p2,p0,p6,p5,ut,av,ezr,erz,t0,y0,q3,q9,q2,q0]
      ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q0]
      ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2,q0]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k9,k5,p6,p5,b9,un,ezr,erz,t0,y0,q9,q2,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p6,p5,ut,ezr,erz,t0,y0,q3,q2,j1]
      ·linarith only[k7,k8,p2,p0,h.q.ha,p6,p5,re,ut,ezr,erz,t0,y0,q3,q9,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p6,p5,ut,ezr,erz,t0,y0,q3,q2,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p6,p5,ut,ezr,erz,t0,y0,q3,q2,q0]
    ·linarith only[k7,k8,p2,k5,p0,p6,p5,b9,un,ez,ezr,erz,t0,y0,f1,q9]
    ·rcases h.vCases with q2|⟨q2,j2,g8,j3,t2,t5⟩
     ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
      ·exfalso;linarith only[k3,k5,k6,p7,p8,az,hz.hw,t0,q0]
      ·exfalso;linarith only[q3,q0]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,g6⟩|q5|q5|q5
       ·exfalso;linarith only[q3,q5]
       ·exfalso;linarith only[q6,q5]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,o5⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q6,q7]
        ·linarith only[k7,k8,p2,k3,k9,k5,p0,p6,p5,ut,erz,t0,y0,q3,q5,q7]
        ·linarith only[k7,k8,p2,k3,k5,k6,p0,p6,p5,p4,ut,erz,t0,y0,q3,q7]
        ·linarith only[k7,k8,p2,k3,k6,p6,p5,p4,re,ut,erz,t0,y0,q3,q2,o5]
        ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ue,erz,t0,y0,q3,q9,q2,q7]
        ·linarith only[k7,k8,p2,k3,k6,p6,p5,p4,re,ut,erz,t0,y0,q3,q2,q7]
        ·linarith only[k7,k8,p2,k6,p0,p6,p5,p4,re,ut,erz,t0,y0,q3,q2,q7]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,o5⟩|q7|q7|q7
        ·exfalso;linarith only[q3,q7]
        ·exfalso;linarith only[q6,q7]
        ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ue,erz,t0,y0,q3,q2,g6,q7]
        ·linarith only[k7,k8,p2,k3,k5,k6,p6,p5,p4,re,ut,erz,t0,y0,q3,q7]
        ·linarith only[k7,k8,p2,p0,p6,p5,p4,re,ut,ez,erz,t0,y0,q3,q2,o5]
        ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ue,erz,t0,y0,q3,q9,q2,q7]
        ·linarith only[k7,k8,p2,p0,p6,p5,p4,re,ut,ez,erz,t0,y0,q3,q2,q7]
        ·linarith only[k7,k8,p2,p0,p6,p5,p4,re,ut,ez,erz,t0,y0,q3,q2,q7]
       ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ue,erz,t0,y0,q3,q9,q2,q5]
       ·linarith only[k7,k8,p2,p0,p6,p5,p4,re,ut,ez,erz,t0,y0,q3,q2,q5]
       ·linarith only[k7,k8,p2,p0,p6,p5,p4,re,ut,ez,erz,t0,y0,q3,q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[k7,k8,p2,k9,p6,p5,b9,rb,t0,y0,q9,q2,j2,t5,ve,vr]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j2⟩|q2|q2|q2
     ·exfalso;linarith only[q3,q2]
     ·exfalso;linarith only[q6,q2]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k3,k9,k5,p0,p6,p5,ut,erz,t0,y0,q3,q2,q0]
      ·linarith only[k7,k8,p2,k3,p6,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,p2,k5,p0,p6,p5,p4,b9,ut,ezr,erz,t0,y0,q0,j1]
      ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ez,ezr,erz,t0,y0,q3,q9,q0]
      ·linarith only[k7,k8,p2,k5,p6,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q0]
      ·linarith only[k7,k8,p2,k5,p6,p5,p4,b9,un,ez,ezr,erz,hz.hw,t0,y0,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q6,q0]
      ·linarith only[k7,k8,p2,k9,k5,p0,p6,p5,ut,ezr,erz,t0,y0,q3,j2,q0]
      ·linarith only[k7,k8,p2,k3,k6,p0,p6,p5,p4,ut,erz,hz.hw,t0,y0,q3,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,j1]
      ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ez,ezr,erz,t0,y0,q3,q9,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q0]
      ·linarith only[k7,k8,p2,k5,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q0]
     ·linarith only[k7,k8,p2,p0,p6,p5,re,ut,ez,ezr,erz,t0,y0,q3,q9,q2]
     ·linarith only[k7,k8,p2,k5,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2]
     ·linarith only[k7,k8,p2,k5,k6,p0,p6,p5,p4,ut,ezr,erz,t0,y0,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[k7,k8,p2,k3,k9,k5,p0,h.q.ha,p6,p5,k1,ur,erz,t0,y0,q6]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q3|⟨q3,q8,f2,j6,y3,o6⟩
   ·rcases h.fix with q1|⟨q1,q6,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exfalso;linarith only[k5,ez,kwz,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
      ·linarith only[k7,k8,p2,k4,h.q.hK,p6,p5,k2,ut,ez,kwz,y0,q3,q1,q0]
      ·rcases h.zeros60 with ⟨q5,g6⟩|⟨q5,g6⟩|⟨q5,g6,o3,o4⟩|⟨q5,g6,o3,o4⟩|⟨q5,g6,o3,o4⟩|⟨q5,g6,o3,o4⟩|⟨q5,g6,o3,o4⟩
       ·exfalso;linarith only[q1,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 w (0) with j0|j0
         ·linarith only[k7,k8,p2,k9,h.q.hK,p6,p5,k2,ut,y0,q3,q1,q2,q0,j0]
         ·linarith only[k7,k8,p2,h.q.hK,p8,p5,k2,ut,ay,ez,y0,q3,q1,q2,g6,q7,j0]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[k7,k8,p2,k9,p6,p5,k2,ut,kwz,y0,q3,q1,q2,q0,j0]
         ·linarith only[k7,k8,p2,k4,k5,p7,p8,p5,k2,ut,ez,tf,y0,q1,j0]
       ·linarith only[k7,k8,p2,k4,k9,p7,p8,p5,k1,ut,tf,y0,q3,q1,g6,o3]
       ·linarith only[k7,k8,p2,k4,k9,p7,p8,p5,ut,tf,y0,q3,q1,g6,o3,o4]
       ·linarith only[k7,k8,p2,k4,k9,p7,p8,p5,k1,ut,tf,y0,q3,q1,g6,o3]
       ·linarith only[k7,k8,p2,k4,k9,p7,p8,p5,ut,tf,y0,q3,q1,g6,o3,o4]
       ·linarith only[k7,k8,p2,k4,k9,p7,p8,p5,ut,tf,y0,q3,q1,g6,o3,o4]
    ·rcases h.uCases with q2|⟨q2,j2,g8,j3,t2⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
      ·exfalso;linarith only[k5,ez,kwz,tf,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·exfalso;linarith only[q1,q2,q5]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
        ·linarith only[k7,k8,p2,k4,p7,p8,p5,k2,ez,kwz,y0,q3,q2,q5,q7]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[k7,k8,p2,k9,h.q.hK,p6,p5,k2,y0,q3,q2,q0,q5,q7,j0]
         ·linarith only[k7,k8,p2,k4,k5,p7,p8,p5,k2,ez,tf,y0,q2,q5,j0]
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q1,q0]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
       ·exfalso;linarith only[k5,ez,kwz,tf,q5]
       ·rcases step53 T (15) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j4|j4
          ·linarith only[k7,k8,p2,k4,k9,p6,p5,uk,kwz,y0,q3,q2,g8,j1,j0,j4]
          ·rcases step53 T (10) with j5|j5
           ·linarith only[k7,k8,p2,k4,k9,p6,p5,uk,y0,q3,q2,g8,j1,q5,j4,j5]
           ·linarith only[k7,k8,p2,k4,k9,p6,p5,k2,um,uk,y0,q3,q5,j4,j5]
         ·exfalso;linarith only[q2,q7,j0]
        ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
         ·exfalso;linarith only[um,q7,j0]
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j4|j4
          ·linarith only[k7,k8,p2,k4,p6,p5,k2,um,uk,ez,kwz,y0,q3,j0,j4]
          ·linarith only[k7,k8,p2,k4,k9,p6,p5,k2,um,uk,y0,q3,q5,j0,j4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q6⟩
    ·linarith only[k7,k8,p2,k9,p6,p5,k2,b9,tf,y0,q3,j6,o6,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (16) with q2|q2
     ·exfalso;linarith only[tf,q3,ve,q6,q2]
     ·linarith only[k7,k8,p2,k9,p6,p5,k2,b9,kz,y0,q3,o6,ve,q6,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k2:=h.pay.pos;have k3:=h.q.he.1;have k8:=h.q.hL;have k9:=h.q.hi;have p2:=h.q.hX;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨g2,g0⟩|⟨g2,g0⟩
  ·rcases h.fix with q3|⟨q3,q8,f2⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[k8,p2,k3,k9,p7,p8,p5,k2,h.pay.pole.1,un,av,cm,hg,ie,g0,q1,q2]
     ·linarith only[k8,p2,k9,p7,p8,p5,k2,ut,uv,cm,hg,ie,g2,g0,q3,q2]
    ·rcases more (by omega) with q2|q2
     ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,h.pay.pole.1,un,av,cm,hg,g2,g0,q2]
     ·linarith only[k8,p2,k9,p7,p8,p5,k2,ut,uv,cm,hg,ie,g2,g0,q3,q2]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q0|q0
      ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,av,cm,hg,g0,q3,q8,q2,q0]
      ·linarith only[k8,p2,k3,p7,p8,p5,k2,um,cm,hg,ie,g2,g0,q3,q8,q0]
     ·rcases more (by omega) with q0|q0
      ·linarith only[k8,p2,k3,k9,h.q.ha,p7,p8,p5,k2,av,cm,hg,g2,g0,q3,q8,q0]
      ·linarith only[k8,p2,k3,p7,p8,p5,k2,um,cm,hg,ie,g2,g0,q3,q8,q0]
  ·linarith only[k8,p2,k3,k9,p7,p8,p5,k2,ut,uv,cm,hg,ie,gr,g2,g0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k2:=h.pay.pos;have k3:=h.q.he.1;have k7:=h.q.hc;have k9:=h.q.hi;have p5:=h.cz;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[k7,k3,k9,h.q.ha,p7,p8,p5,k2,b9,un,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[k7,k3,k9,p7,p8,p5,k2,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[k7,k3,k9,p8,p5,k2,ut,uk,ur,ie,hk,rv,q4,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[k3,k9,h.q.ha,p7,p8,p5,k2,b9,av,ur,cm,ie,hs,lmu,xmu,q4,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·linarith only[k9,p7,p8,p5,k2,um,ut,uv,cm,ie,hk,lmu,xmu,q4,y,q3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exfalso;linarith only[q4,q2]
     ·linarith only[k3,k9,p8,p5,k2,ut,uk,ur,ie,hk,rv,xmu,q4,y,q1,q6,j2]
     ·linarith only[k3,k9,p8,p5,k2,ut,uk,ur,ie,hk,rv,xmu,y,q1,q6,q2,j2]
     ·linarith only[k3,k9,p8,p5,k2,ut,uk,ur,cm,ie,hk,rv,xmu,y,q3,q1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.pay.pole.1;have k1:=h.pay.floor;have k2:=h.pay.pos;have k3:=h.q.he.1;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k6:=h.q.hv.2;have k7:=h.q.hc;have k8:=h.q.hL;have k9:=h.q.hi;have p1:=h.q.ha;have p2:=h.q.hX;have p5:=h.cz;have p6:=h.bi;have p7:=h.b0;have p8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,g3⟩|⟨q4,g3⟩|⟨q4,g3⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,hw,high.eq,wax0]
   ·linarith only[k7,p2,k5,p7,p8,p5,k2,b9,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
    ·rcases step53 k (69) with q1|q1
     ·exfalso;linarith only[k5,k6,p1,p7,p8,hg,high.eq,wax0,q1]
     ·rcases step53 i (0) with q2|q2
      ·exfalso;linarith only[k4,k5,p1,p7,hg,la,high.eq,wax0,q3,q2]
      ·linarith only[k7,k8,p2,k6,p1,p6,p5,k2,ut,av,hg,ie,high.eq,wax0,wax1,q1,q2]
    ·rcases h.uCases with q1|⟨q1,q6,f1,q9,o7⟩
     ·rcases h.highCash64 high with ⟨q2,j2⟩|q2|⟨q2,j2,g8,j3⟩|⟨q2,j2,g8,j3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·exfalso;linarith only[q1,q2,q0]
       ·linarith only[k7,k8,p2,k3,k9,p7,p8,p5,k2,ie,q4,wax0,wax1,q3,q1,q0]
      ·linarith only[k7,k8,p2,k3,k9,p6,p5,k2,b9,ie,high.eq,q4,wax0,wax1,q3,q1,q2]
      ·linarith only[k7,k8,p2,k3,k9,p7,p8,p5,k2,b9,hg,ie,high.eq,wax0,wax1,q1,j2]
      ·exfalso;linarith only[k4,k5,k6,p7,p8,hg,hw,high.eq,wax0,g8]
     ·linarith only[k7,k8,p2,k3,k9,p7,p8,p5,k2,um,uv,hg,high.eq,wax0,wax1,q6,f1]
   ·linarith only[k7,k3,k9,p7,p8,p5,k2,b9,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q3|q3
    ·linarith only[k7,k8,k5,p1,p7,p8,p5,k2,b9,av,hg,ie,high.eq,wax0,wax1,wax2,q3]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases h.uCases with q2|⟨q2,j2,g8,j3,t2⟩
      ·rcases step53 a (0) with q0|q0
       ·linarith only[k7,k8,k3,k9,p6,p5,k2,b9,high.eq,q4,wax0,wax1,wax2,q3,q1,q2,q0]
       ·rcases step53 k (83) with q5|q5
        ·linarith only[k7,k8,k5,p7,p8,p5,k2,b9,ie,q4,wax0,wax1,wax2,q3,q2,q5]
        ·linarith only[k7,k8,k3,k9,p6,p5,k2,b9,hg,high.eq,wax0,wax1,wax2,q1,q2,q0,q5]
      ·linarith only[k7,k8,k3,k9,p7,p8,p5,k2,um,hg,high.eq,wax0,wax1,wax2,q1,j2,g8]
     ·linarith only[k7,k8,k9,p7,p8,p5,k2,b9,hg,ie,high.eq,wax0,wax1,wax2,q1,q6,o8]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6⟩|⟨q3,q8,f2,j6,y3⟩|⟨q3,q8,f2,j6,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[k7,p2,k3,k9,p6,p5,k1,av,ie,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q2|q2
      ·exfalso;linarith only[k4,k5,k6,high.eq,q4,wax0,q8,j6,q1,q2]
      ·linarith only[k7,p2,k5,p1,p6,p5,ut,hg,lm,high.w2,wax0,wax1,wax2,q3,f2,q1,q2]
     ·rcases h.vCases with q2|⟨q2,j2,g8,j3,t2,t5⟩
      ·rcases step53 p (399) with q0|q0
       ·linarith only[k7,p2,p6,p5,ut,ie,high.eq,q4,wax0,wax1,wax2,q3,q8,j6,q1,q2,q0]
       ·linarith only[k7,p2,k3,k9,p6,p5,ut,high.eq,q4,wax0,wax1,wax2,q3,q8,q1,q2,q0]
      ·linarith only[k7,p2,k9,p6,p5,b9,ie,high.eq,q4,wax0,wax1,wax2,j6,q1,q2,j2,t5]
    ·rcases h.vCases with q1|⟨q1,q6,f1,q9,o7,o8⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·exfalso;linarith only[k4,p1,hg,lm,q8,q1,q2]
      ·linarith only[k7,p2,k9,p6,p5,ut,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6,q1,q2]
     ·exfalso;linarith only[k4,k9,high.w2,f2,q1,q6]
    ·linarith only[k7,p2,k3,k5,p6,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
    ·linarith only[k7,p2,k3,k5,p6,p5,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[k7,k8,p2,k3,k9,p6,p5,k1,ut,av,ie,lm,high.eq,high.w2,q4,wax0,y7]
    ·linarith only[k7,k8,p2,k3,k9,p6,p5,k1,ut,av,ie,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,p7,p8,p5,k2,b9,av,lm,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,p7,p8,p5,k2,b9,av,lm,la,high.eq,high.w2,q4,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,p2,k3,k9,p7,p8,p5,k2,b9,av,lm,la,high.eq,high.w2,q4,g3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x215tr0
