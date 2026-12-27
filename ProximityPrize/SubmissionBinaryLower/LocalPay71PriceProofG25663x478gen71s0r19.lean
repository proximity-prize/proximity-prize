import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofG25663x478gen71s0r19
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
theorem pay71PriceProofG25663x478gen71s0r19 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j1,o0,t3⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,un,ut,ue,erz,q5,j1,t3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,q5,j1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q5,j1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,q5,j1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k5:=h.q.hi;have k7:=h.q.ha;have p1:=h.cz;have p3:=h.b0;have p4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,o0⟩|⟨q5,j1,o0⟩|⟨q5,j1⟩
  ·rcases hf with q1|q1
   ·linarith only[k3,k4,k0,k5,h.bi,p4,p1,un,ut,uv,uk,hmin,hg,j1,q1]
   ·linarith only[k3,k4,k0,k5,k1,k7,p3,p4,p1,ut,av,hmin,hg,q5,j1,q1]
  ·rcases hf with q1|q1
   ·linarith only[k3,k4,k0,k5,p3,p4,p1,un,ut,uv,hmin,hg,q5,j1,q1]
   ·rcases h.far1 hg more q5 with q2|q2
    ·rcases splitMultiple53 hwke (by decide) (172) with q3|q3
     ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hmin,hg,q5,j1,q1,q3]
     ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
      ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,q3,q6]
      ·rcases step53 k (122) with q4|q4
       ·rcases step53 i (0) with j0|j0
        ·exfalso;linarith only[k1,k7,p3,p4,hg,q5,q1,q6,q4,j0]
        ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,q6,j0]
       ·rcases splitMultiple53 h.hd (by decide) (17) with j0|j0
        ·rcases h.vCases with q9|⟨q9,t1,o9,t8,t9,m5⟩
         ·linarith only[k4,k0,k5,k7,h.bi,p1,ut,av,cm,hg,q5,j1,q1,q4,j0,q9]
         ·linarith only[k4,k0,k5,p3,p4,p1,b5,cm,hg,q5,j1,q1,q6,q9,t1,m5]
        ·rcases step53 k (129) with q9|q9
         ·rcases step53 i (0) with q8|q8
          ·exfalso;linarith only[k1,k7,p3,p4,hg,q5,q1,j0,q9,q8]
          ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,j0,q8]
         ·rcases splitMultiple53 h.hd (by decide) (18) with q8|q8
          ·rcases h.vCases with j3|⟨j3,w0,w1,w6,t5,w7⟩
           ·linarith only[k4,k0,k5,k7,h.bi,p1,ut,av,cm,hg,q5,j1,q1,q9,q8,j3]
           ·linarith only[k4,k0,k5,p3,p4,p1,b5,cm,hg,q5,j1,q1,j0,j3,w0,w7]
          ·rcases splitGap53 h.q.hp (by decide) (166) with j3|j3
           ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,q8,j3]
           ·rcases splitMultiple53 h.hd (by decide) (19) with j4|j4
            ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,j3,j4]
            ·rcases splitMultiple53 hwke (by decide) (215) with j8|j8
             ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,j4,j8]
             ·rcases splitMultiple53 h.hd (by decide) (20) with f2|f2
              ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,j8,f2]
              ·rcases splitGap53 h.q.hp (by decide) (184) with j9|j9
               ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,f2,j9]
               ·rcases splitMultiple53 h.hd (by decide) (21) with g1|g1
                ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,j9,g1]
                ·rcases step53 k (158) with f5|f5
                 ·rcases step53 i (0) with f0|f0
                  ·exfalso;linarith only[k1,k7,p3,p4,hg,q5,q1,g1,f5,f0]
                  ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,g1,f0]
                 ·rcases splitMultiple53 h.hd (by decide) (22) with f0|f0
                  ·linarith only[k4,k0,k5,p3,p4,p1,un,ut,av,cm,hg,q5,j1,q1,f5,f0]
                  ·rcases step53 k (165) with j7|j7
                   ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,f0,j7]
                   ·rcases splitMultiple53 h.hd (by decide) (23) with f1|f1
                    ·rcases h.vCases with f6|⟨f6,m6,x9,u0,u1,m7⟩
                     ·linarith only[k4,k0,k5,k7,h.bi,p1,ut,av,cm,hg,q5,j1,q1,j7,f1,f6]
                     ·linarith only[k4,k0,k5,p3,p4,p1,b5,cm,hg,q5,j1,q1,f0,f6,m6,m7]
                    ·rcases splitGap53 h.q.hp (by decide) (210) with f6|f6
                     ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,f1,f6]
                     ·rcases splitMultiple53 h.hd (by decide) (24) with f4|f4
                      ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,f6,f4]
                      ·rcases splitMultiple53 hwke (by decide) (269) with f8|f8
                       ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,f4,f8]
                       ·rcases splitMultiple53 h.hd (by decide) (25) with f7|f7
                        ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,f8,f7]
                        ·rcases splitGap53 h.q.hp (by decide) (228) with g8|g8
                         ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,f7,g8]
                         ·rcases splitMultiple53 h.hd (by decide) (26) with g2|g2
                          ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,g8,g2]
                          ·rcases step53 k (194) with g5|g5
                           ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,g2,g5]
                           ·rcases splitMultiple53 h.hd (by decide) (27) with g9|g9
                            ·linarith only[k4,k0,k5,p3,p4,p1,un,ut,av,cm,hg,q5,j1,q1,g5,g9]
                            ·rcases step53 k (201) with g6|g6
                             ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,g9,g6]
                             ·rcases splitMultiple53 h.hd (by decide) (28) with g7|g7
                              ·linarith only[k4,k0,k5,p3,p4,p1,un,ut,av,cm,hg,q5,j1,q1,g6,g7]
                              ·rcases splitGap53 h.q.hp (by decide) (254) with y0|y0
                               ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,g7,y0]
                               ·rcases splitMultiple53 h.hd (by decide) (29) with y1|y1
                                ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,y0,y1]
                                ·rcases splitMultiple53 hwke (by decide) (323) with y2|y2
                                 ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hg,q5,q1,y1,y2]
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with y4|y4
                                  ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,y2,y4]
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with y5|y5
                                   ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,y4,y5]
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with y8|y8
                                    ·linarith only[k4,k0,k5,k7,p3,p4,p1,un,ut,av,cm,q5,j1,q1,y5,y8]
                                    ·rcases step53 k (230) with y9|y9
                                     ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,y8,y9]
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with o2|o2
                                      ·linarith only[k4,k0,k5,p3,p4,p1,un,ut,av,cm,hg,q5,j1,q1,y9,o2]
                                      ·linarith only[k3,k4,k0,k5,k1,k7,p3,p4,p1,ut,av,hg,q5,j1,q1,o2]
    ·linarith only[k4,k0,k5,k1,k7,p3,p4,p1,ut,av,cm,hmin,q5,j1,q1,q2]
  ·rcases id hp with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[hmin,q5,q1]
   ·linarith only[k0,k5,p3,p4,p1,un,ut,uv,cm,hmin,gr,her,q5,o0,j2]
   ·linarith only[k4,k0,k5,h.bi,p1,un,ut,uv,cm,hmin,gr,her,hw,o0,q1]
  ·linarith only[k4,k0,k5,h.bi,p1,un,ut,uv,cm,hmin,gr,her,hw,q5,o0]
  ·linarith only[k4,k0,k5,k2,h.bi,p1,ut,uv,cm,hmin,gr,her,hw,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k0:=h.q.he.2;have k1:=h.q.hv.1;have k3:=h.q.hc;have k5:=h.q.hi;have p1:=h.cz;have p3:=h.b0;have p4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q0|q0
  ·specialize eqn q0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k5,k1,h.q.ha,p3,p4,p1,ut,av,hmin,hg,hk,lmu,wax0,wax1,q1]
    ·linarith only[k3,k0,k5,p3,p4,p1,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k5,k1,h.q.ha,p3,p4,p1,ut,av,hmin,hg,hk,wax0,wax1,wax3,q1]
    ·linarith only[k3,k0,k5,h.q.hv.2,p3,p4,p1,ut,uv,hmin,hg,hk,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k5,k1,h.q.ha,p3,p4,p1,ut,av,hmin,hg,hk,lmu,wax0,wax3,q1]
    ·linarith only[k3,k0,k5,p3,p4,p1,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,q1]
   ·linarith only[k3,k5,p3,p4,p1,un,ut,ue,hmin,ie,hk,rv,q0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[k0,k5,k1,h.q.ha,p3,p4,p1,ut,av,cm,hmin,hk,hL,lmu,q0,y,q1]
   ·linarith only[k0,k5,p3,p4,p1,ut,uv,ue,cm,hmin,hk,rv,lmu,q0,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k5:=h.q.hi;have k7:=h.q.ha;have p1:=h.cz;have p2:=h.bi;have p3:=h.b0;have p4:=h.so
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
  rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
  ·specialize one q0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k1,k2,k7,p3,p4,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k1,k2,k7,p3,p4,hmin,hg,hw,high.eq,wax0]
   ·linarith only[k3,k0,k1,p3,p4,p1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q1|⟨q1,j2,g0,f9,o3⟩
    ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,b5,hmin,hg,la,high.eq,wax0,wax1,q1]
    ·linarith only[k3,k4,k0,k5,k1,p3,p4,p1,um,hmin,hg,high.eq,wax0,wax1,j2,g0]
   ·linarith only[k3,k0,k5,k1,p3,p4,p1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q1|⟨q1,j2,g0,f9,o3⟩
    ·rcases splitMultiple53 htri (by decide) (11) with q2|q2
     ·exfalso;linarith only[k0,k1,k2,k7,p3,p4,hmin,hg,high.eq,wax0,q2]
     ·rcases step53 i (0) with q3|q3
      ·rcases splitMultiple53 hgap (by decide) (38) with q6|q6
       ·linarith only[k3,k4,k0,k5,p3,p4,p1,b5,hmin,hg,ie,high.eq,wax0,wax2,q1,q6]
       ·rcases splitMultiple53 h.hd (by decide) (16) with q4|q4
        ·exfalso;linarith only[k0,k1,k7,p3,hg,la,high.eq,wax0,q3,q6,q4]
        ·linarith only[k3,k4,k0,k1,p3,p4,p1,b5,hg,la,high.eq,wax0,wax2,q1,q3,q4]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
       ·linarith only[k3,k4,k0,k2,p3,p4,p1,b5,q0,wax0,wax2,q1,q2,q3,q6]
       ·rcases splitMultiple53 hkpe (by decide) (44) with q4|q4
        ·exfalso;linarith only[k1,k7,p3,p4,hg,ie,high.eq,wax0,q3,q6,q4]
        ·rcases splitMultiple53 h.hd (by decide) (17) with j0|j0
         ·linarith only[k3,k4,k0,k2,p3,p4,p1,b5,high.eq,q0,wax0,wax2,q1,q3,q4,j0]
         ·linarith only[k3,k4,k0,k1,k7,p3,p4,p1,b5,hg,high.eq,wax0,wax2,q1,q3,j0]
    ·linarith only[k3,k4,k0,k5,k1,p3,p4,p1,um,hmin,hg,high.eq,wax0,wax2,j2,g0]
   ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
    ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·linarith only[k3,k0,k5,p2,p1,av,hmin,lm,high.w5,q0,wax0,wax1,wax2,q1,q2,q3]
      ·rcases h.cash67 with q6|⟨q6,y3⟩
       ·exfalso;linarith only[q1,q6]
       ·rcases splitMultiple53 hgre (by decide) (1) with q4|q4
        ·rcases step53 e (0) with j0|j0
         ·linarith only[k3,k5,p2,p1,av,hmin,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q2,q3,j0]
         ·rcases h.uCases with q9|⟨q9,t1,o9,t8,t9⟩
          ·rcases step53 p (1682) with q8|q8
           ·rcases step53 w (341) with j3|j3
            ·linarith only[k3,k0,k5,p2,p1,yn,ya,hmin,hg,high.eq,wax0,wax1,wax2,q2,y3,q9,q8,j3]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j4|j4
             ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q9,j3,j4]
             ·rcases splitMultiple53 hrp (by decide) (-46) with j8|j8
              ·rcases splitMultiple53 h.hd (by decide) (17) with f2|f2
               ·exfalso;linarith only[high.eq,q0,q4,j8,f2]
               ·rcases splitMultiple53 hrp (by decide) (-49) with j9|j9
                ·rcases splitMultiple53 hkpe (by decide) (61) with g1|g1
                 ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,j9,g1]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with f5|f5
                  ·exfalso;linarith only[k0,high.eq,wax0,j9,g1,f5]
                  ·rcases step53 k (253) with f0|f0
                   ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,q8,f5,f0]
                   ·rcases splitMultiple53 h.hd (by decide) (19) with j7|j7
                    ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,q8,f0,j7]
                    ·rcases splitMultiple53 hkpe (by decide) (67) with f1|f1
                     ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,j7,f1]
                     ·rcases splitMultiple53 h.hd (by decide) (20) with f6|f6
                      ·linarith only[k3,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,q8,f1,f6]
                      ·rcases splitMultiple53 hrp (by decide) (-57) with f4|f4
                       ·rcases splitMultiple53 hkpe (by decide) (71) with f8|f8
                        ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f4,f8]
                        ·rcases splitMultiple53 h.hd (by decide) (21) with f7|f7
                         ·exfalso;linarith only[k0,high.eq,wax0,f4,f8,f7]
                         ·rcases step53 k (293) with g8|g8
                          ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,q8,f7,g8]
                          ·rcases splitMultiple53 h.hd (by decide) (22) with g2|g2
                           ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,q8,g8,g2]
                           ·rcases splitMultiple53 hkpe (by decide) (77) with g5|g5
                            ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g2,g5]
                            ·rcases splitMultiple53 h.hd (by decide) (23) with g9|g9
                             ·linarith only[k3,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,q8,g5,g9]
                             ·rcases splitMultiple53 hgap (by decide) (64) with g6|g6
                              ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,q8,g9,g6]
                              ·rcases splitMultiple53 hkpe (by decide) (81) with g7|g7
                               ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g6,g7]
                               ·rcases splitMultiple53 h.hd (by decide) (24) with y0|y0
                                ·exfalso;linarith only[k0,wax0,g6,g7,y0]
                                ·rcases step53 w (533) with y1|y1
                                 ·linarith only[k3,k0,k5,k7,p2,p1,hg,high.eq,wax0,wax1,wax2,q2,y3,q9,q8,y0,y1]
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with y2|y2
                                  ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,q8,y1,y2]
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with y4|y4
                                   ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y2,y4]
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with y5|y5
                                    ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,q8,y4,y5]
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with y8|y8
                                     ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y5,y8]
                                     ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,q8,y8]
                       ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,q8,f6,f4]
                ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,q8,f2,j9]
              ·linarith only[k3,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,j0,q9,q8,j4,j8]
           ·rcases step53 w (341) with j3|j3
            ·linarith only[k3,k0,k5,k7,p2,p1,hmin,hg,high.eq,wax0,wax1,wax2,q2,q3,q9,j3]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j4|j4
             ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q9,j3,j4]
             ·rcases splitMultiple53 hrp (by decide) (-46) with j8|j8
              ·rcases splitMultiple53 h.hd (by decide) (17) with f2|f2
               ·exfalso;linarith only[high.eq,q0,q4,j8,f2]
               ·rcases splitMultiple53 hrp (by decide) (-49) with j9|j9
                ·rcases splitMultiple53 hkpe (by decide) (61) with g1|g1
                 ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,j9,g1]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with f5|f5
                  ·exfalso;linarith only[k0,high.eq,wax0,j9,g1,f5]
                  ·rcases step53 p (2002) with f0|f0
                   ·rcases step53 k (253) with j7|j7
                    ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q4,j0,q9,f5,j7]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with f1|f1
                     ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,f0,j7,f1]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with f6|f6
                      ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f1,f6]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with f4|f4
                       ·linarith only[k3,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,f0,f6,f4]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with f8|f8
                        ·rcases splitMultiple53 hkpe (by decide) (71) with f7|f7
                         ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f8,f7]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with g8|g8
                          ·exfalso;linarith only[k0,high.eq,wax0,f8,f7,g8]
                          ·rcases step53 k (293) with g2|g2
                           ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,f0,g8,g2]
                           ·rcases splitMultiple53 h.hd (by decide) (22) with g5|g5
                            ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,f0,g2,g5]
                            ·rcases splitMultiple53 hkpe (by decide) (77) with g9|g9
                             ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g5,g9]
                             ·rcases splitMultiple53 h.hd (by decide) (23) with g6|g6
                              ·linarith only[k3,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,f0,g9,g6]
                              ·rcases splitMultiple53 hgap (by decide) (64) with g7|g7
                               ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,f0,g6,g7]
                               ·rcases splitMultiple53 hkpe (by decide) (81) with y0|y0
                                ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g7,y0]
                                ·rcases splitMultiple53 h.hd (by decide) (24) with y1|y1
                                 ·exfalso;linarith only[k0,wax0,g7,y0,y1]
                                 ·rcases step53 w (533) with y2|y2
                                  ·linarith only[k3,k0,k5,k7,p2,p1,hg,high.eq,wax0,wax1,wax2,q2,y3,q9,f0,y1,y2]
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with y4|y4
                                   ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,f0,y2,y4]
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with y5|y5
                                    ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y4,y5]
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with y8|y8
                                     ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,f0,y5,y8]
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with y9|y9
                                      ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y8,y9]
                                      ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,f0,y9]
                        ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,f0,f4,f8]
                   ·rcases step53 k (253) with j7|j7
                    ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q4,j0,q9,f5,j7]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with f1|f1
                     ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,q3,q9,j7,f1]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with f6|f6
                      ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f1,f6]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with f4|f4
                       ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,q3,q9,f6,f4]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with f8|f8
                        ·rcases splitMultiple53 hkpe (by decide) (71) with f7|f7
                         ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f8,f7]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with g8|g8
                          ·exfalso;linarith only[k0,high.eq,wax0,f8,f7,g8]
                          ·rcases step53 p (2322) with g2|g2
                           ·rcases step53 k (293) with g5|g5
                            ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q4,j0,q9,g8,g5]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with g9|g9
                             ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,g2,g5,g9]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with g6|g6
                              ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g9,g6]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with g7|g7
                               ·linarith only[k3,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,g2,g6,g7]
                               ·rcases splitMultiple53 hgap (by decide) (64) with y0|y0
                                ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,j0,q9,g2,g7,y0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with y1|y1
                                 ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y0,y1]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with y2|y2
                                  ·exfalso;linarith only[k0,wax0,y0,y1,y2]
                                  ·rcases step53 w (533) with y4|y4
                                   ·linarith only[k3,k0,k5,k7,p2,p1,hg,high.eq,wax0,wax1,wax2,q2,y3,q9,g2,y2,y4]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with y5|y5
                                    ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q9,g2,y4,y5]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with y8|y8
                                     ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y5,y8]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with y9|y9
                                      ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,y3,q9,g2,y8,y9]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with o2|o2
                                       ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y9,o2]
                                       ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,y3,q4,j0,q9,g2,o2]
                           ·rcases step53 k (293) with g5|g5
                            ·linarith only[k3,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q4,j0,q9,g8,g5]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with g9|g9
                             ·linarith only[k3,k0,k5,k7,p2,p1,high.eq,q0,wax0,wax1,wax2,q2,q3,q9,g5,g9]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with g6|g6
                              ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g9,g6]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with g7|g7
                               ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,q3,q9,g6,g7]
                               ·rcases splitMultiple53 hgap (by decide) (64) with y0|y0
                                ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,j0,q9,g7,y0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with y1|y1
                                 ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y0,y1]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with y2|y2
                                  ·exfalso;linarith only[k0,wax0,y0,y1,y2]
                                  ·rcases step53 w (533) with y4|y4
                                   ·linarith only[k3,k0,k5,k7,p2,p1,hg,high.eq,wax0,wax1,wax2,q2,q3,q9,y2,y4]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with y5|y5
                                    ·linarith only[k3,k0,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q9,y4,y5]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with y8|y8
                                     ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y5,y8]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with y9|y9
                                      ·linarith only[k3,k0,k5,p2,p1,lm,high.w5,q0,wax0,wax1,wax2,q2,q3,q9,y8,y9]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with o2|o2
                                       ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,y9,o2]
                                       ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,q4,j0,q9,o2]
                        ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,j0,q9,f4,f8]
                ·linarith only[k3,k5,p2,p1,lm,high.eq,q0,wax0,wax1,wax2,q2,q3,j0,q9,f2,j9]
              ·linarith only[k3,k5,p2,p1,high.w5,q0,wax0,wax1,wax2,q2,q3,j0,q9,j4,j8]
          ·linarith only[k3,k5,p2,p1,um,hmin,high.eq,high.w5,q0,wax0,wax1,wax2,q2,q3,j0,o9]
        ·linarith only[k3,k0,k1,k7,p2,p1,av,hmin,high.eq,high.w2,q0,wax0,wax1,wax2,q3,q4]
     ·exfalso;linarith only[q1,o4]
    ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
     ·rcases step53 e (0) with q3|q3
      ·linarith only[k3,k5,k1,p2,p1,ut,hmin,high.eq,high.w2,q0,wax0,wax1,wax2,q1,j2,q3]
      ·linarith only[k3,k5,k7,p2,p1,ut,hmin,high.eq,q0,wax0,wax1,wax2,q1,g0,q2,q3]
     ·linarith only[k3,k0,k5,p2,p1,b5,hmin,high.eq,high.w2,q0,wax0,wax1,wax2,q2,q7,o6]
    ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q3|q3
      ·rcases step53 p (828) with q6|q6
       ·rcases step53 k (213) with q4|q4
        ·exfalso;linarith only[k0,hmin,lm,high.eq,q0,wax0,j2,q2,q4]
        ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
         ·linarith only[k3,k0,k5,p2,p1,ut,high.eq,q0,wax0,wax1,wax2,q1,f9,q2,q6,q4,j0]
         ·linarith only[k3,k0,p2,p1,ut,high.eq,high.w5,q0,wax0,wax1,wax2,q1,j2,f9,q2,q6,j0]
       ·rcases step53 e (0) with q4|q4
        ·exfalso;linarith only[k5,j2,q2,q4]
        ·rcases step53 w (341) with j0|j0
         ·linarith only[k3,k0,k5,k7,p2,p1,ut,hmin,hg,high.eq,wax0,wax1,wax2,q1,q2,j0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with q9|q9
          ·linarith only[k3,k0,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,j0,q9]
          ·rcases splitMultiple53 hrp (by decide) (-46) with q8|q8
           ·rcases splitMultiple53 h.hd (by decide) (17) with j3|j3
            ·exfalso;linarith only[high.eq,q0,q3,q8,j3]
            ·rcases splitMultiple53 hrp (by decide) (-49) with j4|j4
             ·rcases splitMultiple53 hkpe (by decide) (61) with j8|j8
              ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,j4,j8]
              ·rcases splitMultiple53 h.hd (by decide) (18) with f2|f2
               ·exfalso;linarith only[k0,high.eq,wax0,j4,j8,f2]
               ·rcases step53 k (253) with j9|j9
                ·exfalso;linarith only[k0,lm,high.eq,q0,wax0,j2,q2,f2,j9]
                ·rcases splitMultiple53 h.hd (by decide) (19) with g1|g1
                 ·linarith only[k3,k0,k5,k7,p2,p1,ut,high.eq,q0,wax0,wax1,wax2,q1,q2,j9,g1]
                 ·rcases splitMultiple53 hkpe (by decide) (67) with f5|f5
                  ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,g1,f5]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with f0|f0
                   ·linarith only[k3,k0,k5,p2,p1,ut,lm,high.w5,q0,wax0,wax1,wax2,q1,q2,f5,f0]
                   ·rcases splitMultiple53 hrp (by decide) (-57) with j7|j7
                    ·rcases splitMultiple53 hkpe (by decide) (71) with f1|f1
                     ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,j7,f1]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with f6|f6
                      ·exfalso;linarith only[k0,high.eq,wax0,j7,f1,f6]
                      ·rcases step53 k (293) with f4|f4
                       ·exfalso;linarith only[k0,lm,high.eq,q0,wax0,j2,q2,f6,f4]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with f8|f8
                        ·linarith only[k3,k0,k5,k7,p2,p1,ut,high.eq,q0,wax0,wax1,wax2,q1,q2,f4,f8]
                        ·rcases splitMultiple53 hkpe (by decide) (77) with f7|f7
                         ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,f8,f7]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with g8|g8
                          ·linarith only[k3,k0,k5,p2,p1,ut,lm,high.w5,q0,wax0,wax1,wax2,q1,q2,f7,g8]
                          ·rcases splitMultiple53 hgap (by decide) (64) with g2|g2
                           ·linarith only[k3,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,q4,g8,g2]
                           ·rcases splitMultiple53 hkpe (by decide) (81) with g5|g5
                            ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,g2,g5]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with g9|g9
                             ·exfalso;linarith only[k0,wax0,g2,g5,g9]
                             ·rcases step53 w (533) with g6|g6
                              ·linarith only[k3,k0,k5,k7,p2,p1,ut,hg,high.eq,wax0,wax1,wax2,q1,q2,g9,g6]
                              ·rcases splitMultiple53 h.hd (by decide) (25) with g7|g7
                               ·linarith only[k3,k0,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,g6,g7]
                               ·rcases splitMultiple53 hkpe (by decide) (87) with y0|y0
                                ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,g7,y0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with y1|y1
                                 ·linarith only[k3,k0,k5,p2,p1,ut,lm,high.w5,q0,wax0,wax1,wax2,q1,q2,y0,y1]
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with y2|y2
                                  ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,y1,y2]
                                  ·linarith only[k3,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,q3,q4,y2]
                    ·linarith only[k3,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,q4,f0,j7]
             ·linarith only[k3,k5,p2,p1,ut,lm,high.eq,q0,wax0,wax1,wax2,q1,q2,q4,j3,j4]
           ·linarith only[k3,k5,p2,p1,ut,high.w5,q0,wax0,wax1,wax2,q1,q2,q4,q9,q8]
      ·exfalso;linarith only[k0,k7,lm,high.eq,high.w2,j2,q3]
     ·exfalso;linarith only[k0,k5,high.w2,g0,q2,q7]
    ·linarith only[k3,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,wax2,q1,j2,g0]
    ·linarith only[k3,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,wax2,q1,j2,g0]
   ·rcases se q0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·linarith only[k3,k4,k0,k5,p2,p1,av,hmin,lm,high.w5,q0,wax0,y7,q1,q2,q3]
       ·rcases h.cash67 with q6|⟨q6,y3⟩
        ·exfalso;linarith only[q1,q6]
        ·rcases splitMultiple53 hgre (by decide) (1) with q4|q4
         ·rcases step53 e (0) with j0|j0
          ·linarith only[k3,k4,k5,p2,p1,av,hmin,lm,high.eq,high.w2,q0,wax0,y7,q2,q3,j0]
          ·rcases h.uCases with q9|⟨q9,t1,o9,t8,t9⟩
           ·rcases step53 w (341) with q8|q8
            ·linarith only[k3,k4,k0,k5,k7,p2,p1,hmin,hg,high.eq,wax0,y7,q2,q3,q9,q8]
            ·rcases splitMultiple53 h.hd (by decide) (16) with j3|j3
             ·linarith only[k3,k4,k0,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q9,q8,j3]
             ·rcases splitMultiple53 hkpe (by decide) (74) with j4|j4
              ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,j3,j4]
              ·rcases splitMultiple53 h.hd (by decide) (17) with j8|j8
               ·linarith only[k3,k4,k0,k5,p2,p1,high.eq,high.w5,q0,wax0,y7,q2,q3,q9,j4,j8]
               ·rcases splitMultiple53 hrp (by decide) (-49) with f2|f2
                ·rcases splitMultiple53 h.hd (by decide) (18) with j9|j9
                 ·exfalso;linarith only[high.eq,q0,q4,f2,j9]
                 ·rcases step53 w (405) with g1|g1
                  ·linarith only[k3,k4,k0,k5,k7,p2,p1,hg,high.eq,wax0,y7,q2,q3,q9,j9,g1]
                  ·rcases splitMultiple53 h.hd (by decide) (19) with f5|f5
                   ·linarith only[k3,k4,k0,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q9,g1,f5]
                   ·rcases splitMultiple53 hrp (by decide) (-54) with f0|f0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with j7|j7
                     ·exfalso;linarith only[high.eq,q0,q4,f0,j7]
                     ·rcases splitMultiple53 hkpe (by decide) (91) with f1|f1
                      ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,j7,f1]
                      ·rcases splitMultiple53 hgap (by decide) (56) with f6|f6
                       ·linarith only[k3,k4,k0,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q9,f1,f6]
                       ·rcases splitMultiple53 h.hd (by decide) (21) with f4|f4
                        ·exfalso;linarith only[high.eq,q0,q4,f6,f4]
                        ·rcases step53 k (381) with f8|f8
                         ·linarith only[k3,k4,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q4,j0,q9,f4,f8]
                         ·rcases splitMultiple53 h.hd (by decide) (22) with f7|f7
                          ·linarith only[k3,k4,k0,k5,k7,p2,p1,high.eq,q0,eq7,y7,q2,q3,q9,f8,f7]
                          ·rcases splitMultiple53 hkpe (by decide) (100) with g8|g8
                           ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,f7,g8]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with g2|g2
                            ·linarith only[k3,k4,k0,k5,p2,p1,lm,high.w5,q0,wax0,y7,q2,q3,q9,g8,g2]
                            ·rcases splitMultiple53 hgap (by decide) (64) with g5|g5
                             ·linarith only[k3,k4,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,j0,q9,g2,g5]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with g9|g9
                              ·exfalso;linarith only[high.eq,q0,q4,g5,g9]
                              ·rcases step53 k (433) with g6|g6
                               ·linarith only[k3,k4,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q4,j0,q9,g9,g6]
                               ·rcases splitMultiple53 h.hd (by decide) (25) with g7|g7
                                ·linarith only[k3,k4,k0,k5,k7,p2,p1,high.eq,q0,eq7,y7,q2,q3,q9,g6,g7]
                                ·rcases splitMultiple53 hkpe (by decide) (113) with y0|y0
                                 ·exfalso;linarith only[high.eq,q0,wax0,q4,j0,g7,y0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with y1|y1
                                  ·linarith only[k3,k4,k0,k5,p2,p1,lm,high.w5,q0,wax0,y7,q2,q3,q9,y0,y1]
                                  ·rcases splitMultiple53 hgap (by decide) (72) with y2|y2
                                   ·linarith only[k3,k4,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,j0,q9,y1,y2]
                                   ·linarith only[k3,k4,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,q4,j0,q9,y2]
                    ·linarith only[k3,k4,k5,p2,p1,high.w5,q0,wax0,y7,q2,q3,j0,q9,f5,f0]
                ·linarith only[k3,k4,k5,p2,p1,lm,high.eq,q0,wax0,y7,q2,q3,j0,q9,j8,f2]
           ·linarith only[k3,k4,k5,p2,p1,um,hmin,high.eq,high.w5,q0,wax0,y7,q2,q3,j0,o9]
         ·linarith only[k3,k4,k0,k1,k7,p2,p1,av,hmin,high.eq,high.w2,q0,wax0,y7,q3,q4]
      ·exfalso;linarith only[q1,o4]
     ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
      ·rcases step53 e (0) with q3|q3
       ·linarith only[k3,k4,k5,k1,p2,p1,ut,hmin,high.eq,high.w2,q0,wax0,y7,q1,j2,q3]
       ·linarith only[k3,k4,k5,k7,p2,p1,ut,hmin,high.eq,q0,wax0,y7,q1,g0,q2,q3]
      ·linarith only[k4,k0,k5,p2,p1,b5,cm,hmin,high.eq,high.w2,q0,wax0,y7,q2,q7,o6]
     ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with q3|q3
       ·rcases step53 p (2108) with q6|q6
        ·rcases step53 k (277) with q4|q4
         ·exfalso;linarith only[k0,hmin,lm,high.eq,q0,wax0,j2,q2,q4]
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·linarith only[k3,k4,k0,k5,p2,p1,ut,high.eq,q0,eq7,y7,q1,f9,q2,q6,q4,j0]
          ·linarith only[k3,k4,k0,p2,p1,ut,high.eq,high.w5,q0,wax0,y7,q1,j2,f9,q2,q6,j0]
        ·rcases step53 e (0) with q4|q4
         ·exfalso;linarith only[k5,j2,q2,q4]
         ·rcases step53 k (277) with j0|j0
          ·exfalso;linarith only[k0,hmin,lm,high.eq,q0,wax0,j2,q2,j0]
          ·rcases splitMultiple53 h.hd (by decide) (16) with q9|q9
           ·linarith only[k3,k4,k0,k5,k7,p2,p1,ut,high.eq,q0,eq7,y7,q1,q2,j0,q9]
           ·rcases splitMultiple53 hkpe (by decide) (74) with q8|q8
            ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,q9,q8]
            ·rcases splitMultiple53 h.hd (by decide) (17) with j3|j3
             ·linarith only[k3,k4,k0,k5,p2,p1,ut,high.eq,high.w5,q0,wax0,y7,q1,q2,q8,j3]
             ·rcases splitMultiple53 hrp (by decide) (-49) with j4|j4
              ·rcases splitMultiple53 h.hd (by decide) (18) with j8|j8
               ·exfalso;linarith only[high.eq,q0,q3,j4,j8]
               ·rcases step53 w (405) with f2|f2
                ·linarith only[k3,k4,k0,k5,k7,p2,p1,ut,hg,high.eq,wax0,y7,q1,q2,j8,f2]
                ·rcases splitMultiple53 h.hd (by decide) (19) with j9|j9
                 ·linarith only[k3,k4,k0,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,f2,j9]
                 ·rcases splitMultiple53 hrp (by decide) (-54) with g1|g1
                  ·rcases splitMultiple53 h.hd (by decide) (20) with f5|f5
                   ·exfalso;linarith only[high.eq,q0,q3,g1,f5]
                   ·rcases splitMultiple53 hkpe (by decide) (91) with f0|f0
                    ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,f5,f0]
                    ·rcases splitMultiple53 hgap (by decide) (56) with j7|j7
                     ·linarith only[k3,k4,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,q4,f5,j7]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with f1|f1
                      ·exfalso;linarith only[high.eq,q0,q3,j7,f1]
                      ·rcases step53 k (381) with f6|f6
                       ·exfalso;linarith only[k0,lm,high.eq,q0,wax0,j2,q2,f1,f6]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with f4|f4
                        ·linarith only[k3,k4,k0,k5,k7,p2,p1,ut,high.eq,q0,eq7,y7,q1,q2,f6,f4]
                        ·rcases splitMultiple53 hkpe (by decide) (100) with f8|f8
                         ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,f4,f8]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with f7|f7
                          ·linarith only[k3,k4,k0,k5,p2,p1,ut,lm,high.w5,q0,wax0,y7,q1,q2,f8,f7]
                          ·rcases splitMultiple53 hgap (by decide) (64) with g8|g8
                           ·linarith only[k3,k4,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,q4,f7,g8]
                           ·rcases splitMultiple53 h.hd (by decide) (24) with g2|g2
                            ·exfalso;linarith only[high.eq,q0,q3,g8,g2]
                            ·rcases step53 k (433) with g5|g5
                             ·exfalso;linarith only[k0,lm,high.eq,q0,wax0,j2,q2,g2,g5]
                             ·rcases splitMultiple53 h.hd (by decide) (25) with g9|g9
                              ·linarith only[k3,k4,k0,k5,k7,p2,p1,ut,high.eq,q0,eq7,y7,q1,q2,g5,g9]
                              ·rcases splitMultiple53 hkpe (by decide) (113) with g6|g6
                               ·exfalso;linarith only[high.eq,q0,wax0,q3,q4,g9,g6]
                               ·rcases splitMultiple53 h.hd (by decide) (26) with g7|g7
                                ·linarith only[k3,k4,k0,k5,p2,p1,ut,lm,high.w5,q0,wax0,y7,q1,q2,g6,g7]
                                ·rcases splitMultiple53 hgap (by decide) (72) with y0|y0
                                 ·linarith only[k3,k4,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,q4,g7,y0]
                                 ·linarith only[k3,k4,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,q3,q4,y0]
                  ·linarith only[k3,k4,k5,p2,p1,ut,high.w5,q0,wax0,y7,q1,q2,q4,j9,g1]
              ·linarith only[k3,k4,k5,p2,p1,ut,lm,high.eq,q0,wax0,y7,q1,q2,q4,j3,j4]
       ·exfalso;linarith only[k0,k7,lm,high.eq,high.w2,j2,q3]
      ·exfalso;linarith only[k0,k5,high.w2,g0,q2,q7]
     ·linarith only[k3,k4,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,y7,q1,j2,g0]
     ·linarith only[k3,k4,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,y7,q1,j2,g0]
    ·linarith only[k3,k4,k0,k5,p2,p1,ut,uv,av,hmin,lm,high.eq,high.w2,q0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q0 with q1|⟨q1,j2⟩|q1
   ·linarith only[k4,k0,k5,k1,p3,p4,p1,ut,av,hmin,la,high.eq,q0,j5,y,q1]
   ·linarith only[k0,k5,k1,p3,p4,p1,ut,av,hmin,la,high.eq,q0,j5,y,q1,j2]
   ·rcases h.mains60 high with ⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6,o4⟩|⟨q2,q7,f3,j6,o4⟩
    ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·linarith only[k4,k5,p2,p1,av,hmin,lm,high.eq,high.w5,q0,j5,y,q1,q2,q3,q6]
      ·rcases h.cash67 with q4|⟨q4,o1⟩
       ·exfalso;linarith only[q2,q4]
       ·rcases step53 r (341) with j0|j0
        ·linarith only[k4,k0,k1,p2,p1,un,av,hmin,lm,high.w2,q0,j5,y,q1,q6,j0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with q9|q9
         ·rcases h.uCases with q8|⟨q8,w3,w8,m1,m2⟩
          ·linarith only[k4,k0,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,j0,q9,q8]
          ·linarith only[k4,k5,p2,p1,um,hmin,lm,high.eq,high.w5,q0,j5,y,q1,q3,q6,w8]
         ·rcases splitMultiple53 hgre (by decide) (1) with q8|q8
          ·rcases step53 e (0) with j3|j3
           ·linarith only[k4,k5,p2,p1,av,lm,high.eq,high.w2,q0,j5,y,q1,q3,q6,q9,j3]
           ·rcases h.uCases with j4|⟨j4,u2,m8,u3,u4⟩
            ·rcases step53 k (385) with j8|j8
             ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q9,q8,j3,j4,j8]
             ·rcases splitMultiple53 h.hd (by decide) (17) with f2|f2
              ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,q6,q8,j3,j4,j8,f2]
              ·rcases splitMultiple53 hgap (by decide) (96) with j9|j9
               ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,j3,j4,f2,j9]
               ·rcases splitMultiple53 h.hd (by decide) (18) with g1|g1
                ·exfalso;linarith only[high.eq,q0,q8,j9,g1]
                ·rcases splitMultiple53 hgap (by decide) (101) with f5|f5
                 ·linarith only[k4,k5,p2,p1,high.eq,high.w5,q0,j5,y,q1,q3,q6,j3,j4,g1,f5]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with f0|f0
                  ·exfalso;linarith only[high.eq,q0,q8,f5,f0]
                  ·rcases step53 p (1042) with j7|j7
                   ·rcases step53 k (453) with f1|f1
                    ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,f0,f1]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with f6|f6
                     ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,o1,q8,j3,j4,j7,f1,f6]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with f4|f4
                      ·exfalso;linarith only[high.eq,q0,q1,q8,j3,f6,f4]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with f8|f8
                       ·linarith only[k4,k0,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j4,j7,f4,f8]
                       ·rcases splitMultiple53 hgap (by decide) (117) with f7|f7
                        ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,j7,f8,f7]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with g8|g8
                         ·exfalso;linarith only[high.eq,q0,q8,f7,g8]
                         ·rcases step53 k (521) with g2|g2
                          ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,q8,j3,j4,j7,g8,g2]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with g5|g5
                           ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,o1,q8,j3,j4,j7,g2,g5]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with g9|g9
                            ·exfalso;linarith only[high.eq,q0,q1,q8,j3,g5,g9]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with g6|g6
                             ·linarith only[k4,k0,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j4,j7,g9,g6]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with g7|g7
                              ·rcases splitMultiple53 h.hd (by decide) (25) with y0|y0
                               ·exfalso;linarith only[high.eq,q0,q8,g7,y0]
                               ·rcases step53 k (589) with y1|y1
                                ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,q8,j3,j4,j7,y0,y1]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with y2|y2
                                 ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,o1,q8,j3,j4,j7,y1,y2]
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with y4|y4
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with y5|y5
                                   ·exfalso;linarith only[high.eq,q0,q8,y4,y5]
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with y8|y8
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with y9|y9
                                     ·exfalso;linarith only[high.eq,q0,q8,y8,y9]
                                     ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,q8,j3,j4,j7,y9]
                                    ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,j7,y5,y8]
                                  ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,j7,y2,y4]
                              ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,j7,g6,g7]
                   ·rcases step53 k (453) with f1|f1
                    ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,f0,f1]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with f6|f6
                     ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,q6,q8,j3,j4,f1,f6]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with f4|f4
                      ·exfalso;linarith only[high.eq,q0,q1,q8,j3,f6,f4]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with f8|f8
                       ·linarith only[k4,k0,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,j4,f4,f8]
                       ·rcases splitMultiple53 hgap (by decide) (117) with f7|f7
                        ·linarith only[k4,k5,p2,p1,high.eq,high.w5,q0,j5,y,q1,q3,q6,j3,j4,f8,f7]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with g8|g8
                         ·exfalso;linarith only[high.eq,q0,q8,f7,g8]
                         ·rcases step53 k (521) with g2|g2
                          ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,g8,g2]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with g5|g5
                           ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,q6,q8,j3,j4,g2,g5]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with g9|g9
                            ·exfalso;linarith only[high.eq,q0,q1,q8,j3,g5,g9]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with g6|g6
                             ·linarith only[k4,k0,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,j4,g9,g6]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with g7|g7
                              ·rcases splitMultiple53 h.hd (by decide) (25) with y0|y0
                               ·exfalso;linarith only[high.eq,q0,q8,g7,y0]
                               ·rcases step53 p (1362) with y1|y1
                                ·rcases step53 k (589) with y2|y2
                                 ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,y0,y2]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with y4|y4
                                  ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,o1,q8,j3,j4,y1,y2,y4]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with y5|y5
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with y8|y8
                                    ·exfalso;linarith only[high.eq,q0,q8,y5,y8]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with y9|y9
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with o2|o2
                                      ·exfalso;linarith only[high.eq,q0,q8,y9,o2]
                                      ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,q8,j3,j4,y1,o2]
                                     ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,y1,y8,y9]
                                   ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,o1,j3,j4,y1,y4,y5]
                                ·rcases step53 k (589) with y2|y2
                                 ·linarith only[k4,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,y0,y2]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with y4|y4
                                  ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q3,q6,q8,j3,j4,y2,y4]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with y5|y5
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with y8|y8
                                    ·exfalso;linarith only[high.eq,q0,q8,y5,y8]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with y9|y9
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with o2|o2
                                      ·exfalso;linarith only[high.eq,q0,q8,y9,o2]
                                      ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,q8,j3,j4,o2]
                                     ·linarith only[k4,k5,p2,p1,high.w5,q0,j5,y,q1,q3,q6,j3,j4,y8,y9]
                                   ·linarith only[k4,k5,p2,p1,lm,high.eq,q0,j5,y,q1,q3,q6,j3,j4,y4,y5]
                              ·linarith only[k4,k5,p2,p1,high.w5,q0,j5,y,q1,q3,q6,j3,j4,g6,g7]
            ·linarith only[k4,k5,p2,p1,um,high.eq,high.w5,q0,j5,y,q1,q3,q6,q9,j3,m8]
          ·linarith only[k4,k0,k7,p2,p1,av,lm,high.eq,q0,j5,y,q1,q3,q6,q9,q8]
     ·exfalso;linarith only[q2,o7]
    ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with q6|q6
      ·rcases splitMultiple53 hkpe (by decide) (91) with q4|q4
       ·linarith only[k4,k1,k7,p2,p1,ut,high.eq,high.w2,q0,j5,y,q1,q2,f3,q6,q4]
       ·rcases splitMultiple53 hrp (by decide) (-87) with j0|j0
        ·rcases splitMultiple53 hkpe (by decide) (92) with q9|q9
         ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q1,q7,j0,q9]
         ·rcases splitMultiple53 hrp (by decide) (-88) with q8|q8
          ·rcases splitMultiple53 h.hd (by decide) (16) with j3|j3
           ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q8,j3]
           ·rcases step53 e (0) with j4|j4
            ·linarith only[k4,k5,k1,p2,p1,ut,high.eq,high.w2,q0,j5,y,q1,q2,q7,j3,j4]
            ·linarith only[k4,k5,k7,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,q3,j3,j4]
          ·linarith only[k4,k5,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,f3,q3,q9,q8]
        ·linarith only[k4,k5,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,f3,q3,q4,j0]
      ·linarith only[k4,k5,p2,p1,ut,hmin,high.eq,q0,j5,y,q1,q2,q7,f3,q3,q6]
     ·linarith only[k4,k0,k5,p2,p1,b5,hmin,high.eq,high.w2,q0,j5,y,q1,q3,y6,t4]
    ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
     ·rcases step53 r (341) with q6|q6
      ·exfalso;linarith only[k0,k7,hmin,lm,q0,q7,q3,q6]
      ·rcases splitMultiple53 h.hd (by decide) (16) with q4|q4
       ·linarith only[k4,k0,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,q6,q4]
       ·rcases splitMultiple53 hgre (by decide) (1) with j0|j0
        ·rcases step53 p (428) with q9|q9
         ·rcases step53 k (385) with q8|q8
          ·exfalso;linarith only[k0,lm,high.eq,q0,q1,q7,q3,q4,q8]
          ·rcases splitMultiple53 h.hd (by decide) (17) with j3|j3
           ·linarith only[k4,k0,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q2,j6,q3,q9,q8,j3]
           ·linarith only[k4,k0,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,j6,q3,q9,j3]
         ·rcases step53 e (0) with q8|q8
          ·exfalso;linarith only[k5,q7,q3,q8]
          ·rcases step53 k (385) with j3|j3
           ·exfalso;linarith only[k0,lm,high.eq,q0,q1,q7,q3,q4,j3]
           ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
            ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q2,q3,j0,q8,j3,j4]
            ·rcases splitMultiple53 hgap (by decide) (96) with j8|j8
             ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,q8,j4,j8]
             ·rcases splitMultiple53 h.hd (by decide) (18) with f2|f2
              ·exfalso;linarith only[high.eq,q0,j0,j8,f2]
              ·rcases splitMultiple53 hgap (by decide) (101) with j9|j9
               ·linarith only[k4,k5,p2,p1,ut,high.eq,high.w5,q0,j5,y,q1,q2,q3,q8,f2,j9]
               ·rcases splitMultiple53 h.hd (by decide) (19) with g1|g1
                ·exfalso;linarith only[high.eq,q0,j0,j9,g1]
                ·rcases step53 k (453) with f5|f5
                 ·exfalso;linarith only[k0,lm,high.eq,q0,q1,q7,q3,g1,f5]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with f0|f0
                  ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q2,q3,j0,q8,f5,f0]
                  ·rcases splitMultiple53 hkpe (by decide) (119) with j7|j7
                   ·exfalso;linarith only[high.eq,q0,q1,j0,q8,f0,j7]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with f1|f1
                    ·linarith only[k4,k0,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,j7,f1]
                    ·rcases splitMultiple53 hgap (by decide) (117) with f6|f6
                     ·linarith only[k4,k5,p2,p1,ut,high.eq,high.w5,q0,j5,y,q1,q2,q3,q8,f1,f6]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with f4|f4
                      ·exfalso;linarith only[high.eq,q0,j0,f6,f4]
                      ·rcases step53 k (521) with f8|f8
                       ·exfalso;linarith only[k0,lm,high.eq,q0,q1,q7,q3,f4,f8]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with f7|f7
                        ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q2,q3,j0,q8,f8,f7]
                        ·rcases splitMultiple53 hkpe (by decide) (136) with g8|g8
                         ·exfalso;linarith only[high.eq,q0,q1,j0,q8,f7,g8]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with g2|g2
                          ·linarith only[k4,k0,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,g8,g2]
                          ·rcases splitMultiple53 hrp (by decide) (-134) with g5|g5
                           ·rcases splitMultiple53 h.hd (by decide) (25) with g9|g9
                            ·exfalso;linarith only[high.eq,q0,j0,g5,g9]
                            ·rcases step53 k (589) with g6|g6
                             ·exfalso;linarith only[k0,lm,high.eq,q0,q1,q7,q3,g9,g6]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with g7|g7
                              ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q2,q3,j0,q8,g6,g7]
                              ·rcases splitMultiple53 hrp (by decide) (-145) with y0|y0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with y1|y1
                                ·exfalso;linarith only[high.eq,q0,j0,y0,y1]
                                ·rcases splitMultiple53 hrp (by decide) (-150) with y2|y2
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with y4|y4
                                  ·exfalso;linarith only[high.eq,q0,j0,y2,y4]
                                  ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,j0,q8,y4]
                                 ·linarith only[k4,k5,p2,p1,ut,high.w5,q0,j5,y,q1,q2,q3,q8,y1,y2]
                               ·linarith only[k4,k5,p2,p1,ut,lm,high.eq,q0,j5,y,q1,q2,q3,q8,g7,y0]
                           ·linarith only[k4,k5,p2,p1,ut,high.w5,q0,j5,y,q1,q2,q3,q8,g2,g5]
        ·exfalso;linarith only[k0,k7,lm,high.eq,high.w2,q7,j0]
     ·exfalso;linarith only[k0,k5,high.w2,f3,q3,y6]
    ·linarith only[k4,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,y,q1,q2,q7,f3]
    ·linarith only[k4,k5,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,y,q1,q2,q7,f3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q0 with q1|⟨q1,j2,g0⟩|q1
   ·linarith only[k4,k0,k5,k1,p3,p4,p1,ut,av,cm,hmin,la,high.eq,q0,y,q1]
   ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
    ·rcases h.uCases with q3|⟨q3,y6,o5,g3,o7⟩
     ·linarith only[k0,k5,p3,p1,b5,cm,hmin,lm,la,high.eq,q0,y,q1,j2,q2,q3]
     ·linarith only[k0,k5,k1,p3,p4,p1,um,cm,hmin,high.eq,q0,y,q1,j2,y6,o5]
    ·linarith only[k0,k5,p2,p1,b5,cm,hmin,high.eq,high.w2,q0,y,q1,j2,q2,q7,o6]
   ·linarith only[k4,k0,k5,p2,p1,ut,uv,av,cm,hmin,lm,high.eq,high.w2,q0,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k4,k0,k5,p3,p4,p1,ut,av,hmin,lm,la,high.eq,high.w2,q0,j5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x478gen71s0r19
section ProofsLocalPay72PriceProofG25663x474taltr5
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
theorem pay72PriceProofG25663x474taltr5 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b7:=h.pay.floor;have b8:=h.pay.pos;have b9:=h.q.he.1;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k5:=h.q.hi;have k6:=h.q.hr;have k8:=h.q.hX;have p0:=h.limit;have p1:=h.cz;have p2:=h.bi;have p4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j1,o0,t3⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
  ·rcases h.zeros60 with ⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩
   ·linarith only[k3,k1,k6,p2,p4,p1,b8,un,ez,ezr,q5,j1,o0,q1]
   ·rcases step53 k (-1) with q2|q2
    ·linarith only[k3,b9,k1,k6,p4,p1,b8,ut,ez,q5,j1,o0,q1,q2]
    ·rcases step53 e (0) with q3|q3
     ·linarith only[k3,k6,p2,p1,b8,b5,un,ezr,erz,q5,j1,o0,q2,q3]
     ·linarith only[k3,k5,p2,p1,b8,re,ut,ez,erz,q5,j1,o0,q1,q3]
   ·linarith only[k3,h.q.he.2,k5,p2,p1,b8,ut,ez,erz,q5,j1,o0,q1,j2,g0]
   ·linarith only[k3,h.q.he.2,k5,p2,p1,b8,ut,ez,erz,q5,j1,o0,q1,j2,g0]
   ·linarith only[k3,h.q.he.2,k5,p2,p1,b8,ut,ez,erz,q5,j1,o0,q1,j2,g0]
   ·linarith only[k3,k1,p2,p1,b8,ut,ez,erz,q5,j1,o0,q1,j2,g0,f9]
   ·linarith only[k3,k1,p2,p4,p1,b8,ut,ez,q5,j1,o0,q1,j2,g0,f9]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,p4,hmin,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,b7,un,av,hmin,ez,ezr,hz.hw,q5,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,um,hmin,ezr,erz,az,hz.hw,q5,q1,q7]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,q1,q2,q7]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k4,k8,b9,k2,p2,p1,b5,re,un,hmin,ezr,q5,f3,j6,q3]
     ·rcases splitMultiple53 hwke (by decide) (426) with q6|q6
      ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,ut,hmin,ez,erz,q5,q2,q3,q6]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q4|q4
       ·linarith only[k3,k4,k8,k1,k2,p2,p1,b7,ut,ez,hz.hw,q5,q2,q3,q6,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with j0|j0
        ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,ut,ay,ez,erz,q5,q2,q3,q4,j0]
        ·rcases step53 a (690) with q9|q9
         ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,ut,ez,hz.hw,q5,q2,q3,q4,q9]
         ·rcases splitMultiple53 hwke (by decide) (430) with q8|q8
          ·linarith only[k3,k4,k8,k1,p2,p1,p0,ut,ez,erz,q5,q2,q3,q4,q9,q8]
          ·rcases splitGap53 h.q.hp (by decide) (172) with j3|j3
           ·linarith only[k3,k4,k8,k1,p2,p1,p0,ut,ez,erz,q5,q2,q3,q9,q8,j3]
           ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,b7,ut,ez,erz,q5,q2,q3,j3]
     ·linarith only[k3,k4,k8,b9,k1,k2,k6,p2,p1,p0,ut,hmin,q5,q2,q3,y6]
     ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,ut,hmin,erz,az,q5,q2,f3,q3]
     ·linarith only[k3,k4,k8,b9,k1,k2,k6,p2,p1,p0,ut,hmin,erz,q5,q2,q3]
     ·linarith only[k3,k4,k8,b9,k1,k2,k6,p2,p1,p0,ut,hmin,hz.hw,q5,q2,q3]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,q1,q2,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,ut,hmin,ez,az,hz.hw,q5,q2,f3,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,ut,hmin,ez,ezr,q5,q1,q2,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,q1,q2,j6]
  ·linarith only[k3,k4,k8,k1,k2,p2,p1,b7,un,av,rb,hmin,ezr,erz,hz.hw,q5]
  ·linarith only[k3,k4,k8,k1,k2,p2,p1,b7,un,rb,hmin,ez,ezr,az,hz.hw,q5]
  ·rcases h.cash67 with q1|⟨q1,j2⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q2|q2
    ·exfalso;linarith only[k1,ez,kwz,q2]
    ·rcases h.neg hz with q3|⟨q3,y6⟩
     ·rcases h.vCases with q6|⟨q6,y3,t0,t6,t7,w4⟩
      ·rcases h.zeros60 with ⟨q4,o1⟩|⟨q4,o1⟩|⟨q4,o1,o8,t2⟩|⟨q4,o1,o8,t2⟩|⟨q4,o1,o8,t2⟩|⟨q4,o1,o8,t2⟩|⟨q4,o1,o8,t2⟩
       ·exfalso;linarith only[q1,q4]
       ·rcases step53 k (-1) with j0|j0
        ·linarith only[k3,k4,k8,b9,k1,k2,p4,p1,b8,ut,hmin,q5,q1,q2,j0]
        ·rcases step53 e (0) with q9|q9
         ·linarith only[k3,k4,k8,k5,p2,p1,b8,ut,hmin,q5,q1,q3,q6,j0,q9]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
          ·linarith only[k3,k4,k8,k5,p2,p1,b8,ut,ay,hmin,q5,q1,q2,q6,o1,q9,q8]
          ·rcases step53 w (0) with j3|j3
           ·linarith only[k3,k4,k8,k5,p2,p1,b8,ut,hmin,q5,q1,q2,q6,q9,j3]
           ·linarith only[k3,k4,k8,k1,p2,p4,p1,b8,ut,hmin,ez,q5,q1,q9,j3]
       ·linarith only[k3,k4,k8,k1,k2,p2,p4,p1,b7,ut,hmin,ez,q5,q1,o1,o8]
       ·linarith only[k3,k4,k8,k1,k2,p2,p4,p1,ut,hmin,ez,q5,q1,o1,o8,t2]
       ·linarith only[k3,k4,k8,k1,k2,p2,p4,p1,b7,ut,hmin,ez,q5,q1,o1,o8]
       ·linarith only[k3,k4,k8,k1,k2,p2,p4,p1,ut,hmin,ez,q5,q1,o1,o8,t2]
       ·linarith only[k3,k4,k8,k1,k2,p2,p4,p1,ut,hmin,ez,q5,q1,o1,o8,t2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[k3,k4,k8,k5,p2,p1,b8,b5,hmin,q5,q3,q6,t6,w4,ve]
     ·rcases h.vCases with q6|⟨q6,y3,t0,t6,t7,w4⟩
      ·linarith only[k3,k4,k8,b9,k5,p2,p1,b8,ut,hmin,q5,q1,q2,q3,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[k3,k4,k8,k5,p2,p1,b8,b5,hmin,q5,q3,y6,q6,w4,ve]
   ·rcases h.uCases with q2|⟨q2,q7,f3,j6,o4⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with q3|q3
     ·exfalso;linarith only[k1,ez,kwz,q3]
     ·rcases h.vCases with q6|⟨q6,y3,t0,t6,t7,w4⟩
      ·linarith only[k3,k4,k8,k2,p2,p4,p1,b8,hmin,ez,q5,q1,q2,q3,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       exfalso;linarith only[q1,t7]
    ·rcases splitMultiple53 hwke (by decide) (-1) with q3|q3
     ·exfalso;linarith only[k1,ez,kwz,q3]
     ·linarith only[k3,k4,k8,k5,p2,p1,b8,uv,uk,hmin,ez,q5,j2,q2,f3,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b8:=h.pay.pos;have k0:=h.q.he.2;have k4:=h.q.hL;have k8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,o0⟩|⟨q5,j1,o0⟩|⟨q5,j1⟩
  ·linarith only[k4,k8,k0,h.bi,h.so,h.cz,b8,b5,ut,uv,cm,hmin,ie,gr,her,q5]
  ·linarith only[k4,k8,k0,h.bi,h.so,h.cz,b8,b5,ut,uv,cm,hmin,ie,gr,her,q5]
  ·linarith only[k4,k8,k0,h.bi,h.cz,b8,b5,un,uv,cm,hmin,ie,ef,gr,her,hw]
  ·linarith only[k4,k8,k0,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q5]
  ·linarith only[k4,k8,k0,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b8:=h.pay.pos;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have p1:=h.cz;have p2:=h.bi;have p4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q0|q0
  ·specialize eqn q0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,h.q.ha,p2,p4,p1,b8,b5,av,hmin,hg,ie,hk,hX,lmu,wax0,q1]
    ·linarith only[k3,k0,k1,p2,p4,p1,b8,um,ut,hmin,hg,ie,hk,hL,hX,wax0,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,h.q.ha,p2,p4,p1,b8,b5,av,hmin,hg,ie,hk,xmu,wax0,wax1,q1]
    ·linarith only[k3,k0,k1,k2,p2,p4,p1,b8,um,ut,hmin,hg,hk,xmu,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,h.q.ha,p2,p4,p1,b8,b5,av,hmin,hg,ie,hk,lmu,xmu,wax2,q1]
    ·linarith only[k3,k0,k1,p2,p4,p1,b8,um,ut,hmin,hg,ie,hk,lmu,wax0,wax2,q1]
   ·rcases h.vCases with q1|⟨q1,j2,g0,f9,o3,w9⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·rcases step53 w (1) with q3|q3
      ·rcases step53 e (0) with q6|q6
       ·linarith only[k3,h.q.hr,p2,p1,b8,ut,uk,hmin,ie,hs,q0,wax0,wax1,q1,q2,q6]
       ·linarith only[k3,p2,p4,p1,b8,re,ut,hmin,hk,q0,wax0,wax1,q1,q2,q3,q6]
      ·linarith only[k3,k0,k1,k2,p2,p4,p1,b8,ut,hmin,hk,q0,wax0,wax1,q2,q3]
     ·rcases h.uCases with q3|⟨q3,y6,o5,g3,o7⟩
      ·linarith only[k3,k0,k2,p2,p4,p1,b8,re,hmin,hk,q0,wax0,wax1,q1,q2,q3]
      ·rcases splitGap53 h.modT (by decide) (1) with q6|q6
       ·linarith only[k3,k0,k2,p2,p1,b8,uk,hmin,hk,q0,wax0,wax1,q1,q7,q3,o5,q6]
       ·linarith only[k3,k0,k1,k2,p2,p1,b8,uk,ue,hmin,hk,q0,wax0,wax1,q3,q6]
    ·have vr:=hv q1
     linarith only[k3,k0,k2,p2,p1,b8,b5,hmin,hk,hs,q0,wax0,wax1,q1,w9,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[k0,k1,k2,h.q.ha,p2,p4,p1,b8,b5,av,cm,hmin,hk,hX,lmu,xmu,q0,q1]
   ·linarith only[k0,p2,p4,p1,b8,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,q0,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b7:=h.pay.floor;have b8:=h.pay.pos;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k5:=h.q.hi;have k7:=h.q.ha;have k8:=h.q.hX;have p1:=h.cz;have p2:=h.bi;have p4:=h.so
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
  rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
  ·specialize one q0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hmin,hg,hw,high.eq,wax0]
   ·linarith only[k3,k8,k0,k1,p4,p1,b8,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1]
   ·linarith only[k3,k4,k8,k0,k1,k7,p2,p1,b8,b5,av,hmin,hg,ie,la,high.eq,wax0]
   ·linarith only[k3,k0,k1,k2,k7,p2,p1,b8,b5,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-101) with q1|q1
    ·rcases splitMultiple53 hkpe (by decide) (334) with q2|q2
     ·linarith only[k3,k4,k0,k1,k2,p2,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,q1,q2]
     ·rcases splitMultiple53 hgap (by decide) (309) with q3|q3
      ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,q2,q3]
      ·rcases splitMultiple53 hkpe (by decide) (335) with q6|q6
       ·exfalso;linarith only[k1,k7,h.b0,p4,ie,q1,q3,q6]
       ·rcases splitMultiple53 hgre (by decide) (-102) with q4|q4
        ·rcases splitMultiple53 hwke (by decide) (2023) with j0|j0
         ·rcases h.uCases with q9|⟨q9,t1,o9,t8,t9⟩
          ·rcases h.vCases with q8|⟨q8,w3,w8,m1,m2,m9⟩
           ·linarith only[k3,k4,k0,k2,p2,p1,b8,b5,hg,la,high.eq,wax0,wax1,q4,j0,q9,q8]
           ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,b5,hg,high.eq,wax0,wax1,q3,q9,q8,w3]
          ·linarith only[k3,k4,k0,k1,k2,p2,p4,p1,b8,um,hg,high.eq,wax0,wax1,q3,t1,o9]
         ·rcases step53 G (2076) with q9|q9
          ·linarith only[k3,k4,k0,p2,p4,p1,b8,ut,av,hg,ie,la,high.eq,wax0,wax1,j0,q9]
          ·rcases splitMultiple53 hwke (by decide) (2024) with q8|q8
           ·exfalso;linarith only[high.eq,q0,wax0,q4,q9,q8]
           ·rcases splitGap53 h.q.hp (by decide) (726) with j3|j3
            ·exfalso;linarith only[hg,high.eq,wax0,q4,q8,j3]
            ·rcases splitMultiple53 hgap (by decide) (312) with j4|j4
             ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,j3,j4]
             ·rcases splitMultiple53 hgre (by decide) (-103) with j8|j8
              ·linarith only[k3,k4,k0,k1,k2,k7,p2,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,j8]
              ·linarith only[k3,k4,k0,k1,k2,k7,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,j4,j8]
        ·linarith only[k3,k4,k0,k1,k2,k7,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,q6,q4]
    ·linarith only[k3,k4,k0,k1,k7,p1,b8,b5,av,hmin,hg,ie,la,high.eq,wax0,wax1,q1]
   ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases splitGap53 h.modT (by decide) (686) with q3|q3
      ·rcases h.uCases with q6|⟨q6,y3,t0,t6,t7⟩
       ·linarith only[k3,k8,k0,k1,p2,p1,hmin,ie,lm,high.eq,high.w2,q0,wax0,wax1,q7,q3,q6]
       ·rcases step53 r (1366) with q4|q4
        ·exfalso;linarith only[k1,k2,hmin,hg,ie,lm,t0,q4]
        ·linarith only[k3,k8,k1,k2,p2,p1,b7,um,ie,lm,high.eq,q0,wax0,wax1,q7,q3,q4]
      ·rcases splitMultiple53 h4 (by decide) (768) with q6|q6
       ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,high.w2,q0,wax0,wax1,q3,q6]
       ·rcases splitMultiple53 hgap (by decide) (342) with q4|q4
        ·rcases h.uCases with j0|⟨j0,m3,m4,x0,x1⟩
         ·linarith only[k3,k8,k0,k1,p2,p1,b7,ie,lm,high.eq,q0,wax0,wax1,q7,q6,q4,j0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with q9|q9
          ·linarith only[k3,k8,k1,p2,p1,b7,um,ie,lm,high.eq,q0,wax0,wax1,q3,q6,m4,q9]
          ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,q4,q9]
        ·rcases splitMultiple53 hwke (by decide) (2224) with j0|j0
         ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,q4,j0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with q9|q9
          ·exfalso;linarith only[k1,k7,ie,lm,high.eq,q0,wax0,q4,j0,q9]
          ·rcases splitMultiple53 hgap (by decide) (343) with q8|q8
           ·rcases h.uCases with j3|⟨j3,w0,w1,w6,t5⟩
            ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,lm,high.eq,q0,wax0,wax1,q7,q9,q8,j3]
            ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,q4,w1]
           ·rcases splitMultiple53 hkpe (by decide) (429) with j3|j3
            ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,q8,j3]
            ·rcases splitMultiple53 hgap (by decide) (344) with j4|j4
             ·rcases h.uCases with j8|⟨j8,x2,m0,x3,x4⟩
              ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,lm,high.eq,q0,wax0,wax1,q7,j3,j4,j8]
              ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,q8,m0]
             ·rcases splitMultiple53 hwke (by decide) (2237) with j8|j8
              ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,j4,j8]
              ·rcases splitMultiple53 h.hd (by decide) (129) with f2|f2
               ·exfalso;linarith only[high.eq,q0,wax0,j4,j8,f2]
               ·rcases splitMultiple53 hkpe (by decide) (433) with j9|j9
                ·exfalso;linarith only[h.q.he.1,k1,k7,ie,lm,high.eq,q0,wax0,f2,j9]
                ·rcases splitMultiple53 hgap (by decide) (347) with g1|g1
                 ·rcases h.uCases with f5|⟨f5,u5,x5,u6,u7⟩
                  ·linarith only[k3,k8,k1,k2,p2,p1,b7,ie,lm,high.eq,q0,wax0,wax1,q7,f2,g1,f5]
                  ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,f2,x5]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with f5|f5
                  ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,g1,f5]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with j7|j7
                    ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,wax0,f0,j7]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with f1|f1
                     ·exfalso;linarith only[q0,wax0,f0,j7,f1]
                     ·rcases splitGap53 h.modT (by decide) (702) with f6|f6
                      ·linarith only[k3,k8,k1,k2,p2,p1,b7,av,ie,lm,high.eq,q0,wax0,wax1,q7,f1,f6]
                      ·rcases splitMultiple53 h4 (by decide) (786) with f4|f4
                       ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,high.w2,q0,wax0,wax1,f6,f4]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with f8|f8
                        ·exfalso;linarith only[h.q.he.1,k1,k7,ie,lm,high.eq,q0,wax0,f4,f8]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with f7|f7
                         ·exfalso;linarith only[k0,hg,high.eq,wax0,f4,f8,f7]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with g8|g8
                          ·rcases h.uCases with g2|⟨g2,u8,x6,u9,b1⟩
                           ·linarith only[k3,k8,k1,k2,p2,p1,b7,ie,lm,high.eq,q0,wax0,wax1,q7,f7,g8,g2]
                           ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,f7,x6]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with g2|g2
                           ·linarith only[k3,k8,k1,p2,p1,b7,av,yn,ya,ie,high.eq,high.w2,q0,wax0,wax1,f6,g8,g2]
                           ·rcases splitMultiple53 hgap (by decide) (351) with g5|g5
                            ·linarith only[k3,k8,k0,k1,p2,p1,b7,av,ie,lm,high.eq,q0,wax0,wax1,q7,g2,g5]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with g9|g9
                             ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,g5,g9]
                             ·rcases splitMultiple53 hgap (by decide) (352) with g6|g6
                              ·linarith only[k3,k8,k0,k1,p2,p1,b7,av,ie,lm,high.eq,q0,wax0,wax1,q7,g9,g6]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with g7|g7
                               ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,g6,g7]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with y0|y0
                                ·exfalso;linarith only[high.eq,q0,wax0,g6,g7,y0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with y1|y1
                                 ·linarith only[k3,k8,k0,k1,p2,p1,b7,av,ie,lm,high.eq,q0,wax0,wax1,q7,y0,y1]
                                 ·linarith only[k3,k8,k0,k1,p2,p1,b7,av,ie,lm,high.eq,high.w2,q0,wax0,wax1,q7,y1]
                   ·rcases h.uCases with j7|⟨j7,b2,x7,b3,b4⟩
                    ·linarith only[k3,k8,k0,k1,p2,p1,b7,ie,lm,high.eq,q0,wax0,wax1,q7,f5,f0,j7]
                    ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,q7,g1,x7]
    ·rcases step53 p (6773) with q2|q2
     ·linarith only[k3,k8,k1,k2,p2,p1,ut,hmin,ie,high.eq,q0,wax0,wax1,q1,g0,f9,q2]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q3|q3
      ·linarith only[k3,k8,k0,k7,p2,p1,ut,av,ie,lm,q0,wax0,wax1,q1,g0,q2,q3]
      ·linarith only[k3,k8,k1,k2,k7,p2,p1,ut,ie,high.eq,q0,wax0,wax1,q1,g0,f9,q3]
    ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
     ·rcases h.highCash64 high with ⟨q3,y6⟩|q3|⟨q3,y6,o5,g3⟩|⟨q3,y6,o5,g3⟩
      ·exfalso;linarith only[q1,q3]
      ·linarith only[k3,k8,k0,p2,p1,ut,hmin,lm,high.eq,q0,wax0,wax1,q1,j2,f9,q2,q3]
      ·linarith only[k3,k8,k0,p2,p1,ut,hmin,high.eq,q0,wax0,wax1,q1,j2,q2,y6,o5,g3]
      ·rcases step53 b (0) with q6|q6
       ·rcases step53 i (0) with q4|q4
        ·rcases splitMultiple53 hkpe (by decide) (582) with j0|j0
         ·rcases step53 p (2770) with q9|q9
          ·linarith only[k3,k8,p1,ut,hmin,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j0,q9]
          ·rcases step53 k (1768) with q8|q8
           ·rcases splitMultiple53 hkpe (by decide) (580) with j3|j3
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with j4|j4
             ·rcases splitMultiple53 hgap (by decide) (189) with j8|j8
              ·exfalso;linarith only[k5,ay,hmin,wax0,j2,q2,q8,j4,j8]
              ·rcases step53 p (2848) with f2|f2
               ·rcases splitMultiple53 hwke (by decide) (2370) with j9|j9
                ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,j8,f2,j9]
                ·exfalso;linarith only[high.eq,high.w5,q0,wax0,q2,g3,q4,q8,j8,f2,j9]
               ·rcases step53 a (546) with j9|j9
                ·rcases splitMultiple53 htri (by decide) (454) with g1|g1
                 ·rcases splitMultiple53 hgap (by decide) (190) with f5|f5
                  ·exfalso;linarith only[k5,hmin,hg,high.eq,j2,q2,g1,f5]
                  ·rcases step53 p (2874) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2369) with j7|j7
                    ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f5,f0,j7]
                    ·rcases splitMultiple53 hgre (by decide) (-452) with f1|f1
                     ·exfalso;linarith only[high.eq,high.w5,q0,wax0,j2,q2,q4,q8,f5,f1]
                     ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f0,j7,f1]
                   ·rcases splitMultiple53 htri (by decide) (451) with j7|j7
                    ·rcases splitMultiple53 hrp (by decide) (-192) with f1|f1
                     ·rcases step53 p (2900) with f6|f6
                      ·rcases splitMultiple53 hwke (by decide) (2368) with f4|f4
                       ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f1,f6,f4]
                       ·rcases splitMultiple53 hgre (by decide) (-449) with f8|f8
                        ·exfalso;linarith only[high.eq,high.w5,q0,wax0,q2,g3,q4,q8,f1,f6,f8]
                        ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f6,f4,f8]
                      ·rcases step53 k (1766) with f4|f4
                       ·rcases splitMultiple53 hkpe (by decide) (575) with f8|f8
                        ·linarith only[k3,k8,k0,p1,ut,hmin,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f8]
                        ·exfalso;linarith only[hmin,high.eq,high.w5,q0,wax0,j2,q2,q4,f4,f8]
                       ·rcases splitMultiple53 hwke (by decide) (2368) with f8|f8
                        ·rcases splitMultiple53 h4 (by decide) (768) with f7|f7
                         ·linarith only[k3,k8,k0,k5,p1,ut,hg,high.eq,wax1,q1,q2,g3,q6,f1,f4,f8,f7]
                         ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f8,f7]
                        ·rcases splitGap53 h.q.hp (by decide) (832) with f7|f7
                         ·rcases splitMultiple53 h4 (by decide) (768) with g8|g8
                          ·exfalso;linarith only[f8,f7,g8]
                          ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,q8,f8,g8]
                         ·exfalso;linarith only[high.w5,q0,wax0,j2,q2,q4,q8,f1,f7]
                     ·exfalso;linarith only[k5,hmin,hg,j2,q2,j7,f1]
                    ·rcases splitMultiple53 h.hd (by decide) (128) with f1|f1
                     ·linarith only[k3,k8,k0,k5,p1,ut,high.w5,q0,wax0,wax1,q1,q2,q6,f0,j7,f1]
                     ·exfalso;linarith only[ie,high.w5,q0,wax0,j2,q4,q8,j7,f1]
                 ·linarith only[k3,k8,k0,k5,p1,ut,hmin,high.eq,q0,wax0,wax1,q1,q2,g3,q6,j9,g1]
                ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,q8,f2,j9]
             ·rcases step53 p (2822) with j8|j8
              ·linarith only[k3,k8,p1,ut,hmin,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j3,j8]
              ·rcases step53 k (1767) with f2|f2
               ·exfalso;linarith only[ya,hmin,high.eq,high.w5,q0,wax0,j2,q2,q4,j4,f2]
               ·rcases splitMultiple53 h.hd (by decide) (128) with j9|j9
                ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,q0,wax0,wax1,q1,q2,g3,q6,j3,f2,j9]
                ·exfalso;linarith only[ya,ie,high.eq,high.w5,q0,wax0,j2,q4,q8,j4,j9]
            ·exfalso;linarith only[hmin,high.eq,high.w5,q0,wax0,j2,q2,q4,q8,j3]
           ·rcases splitMultiple53 hwke (by decide) (2373) with j3|j3
            ·rcases splitMultiple53 h4 (by decide) (768) with j4|j4
             ·linarith only[k3,k8,k0,k5,p1,ut,hmin,hg,high.eq,wax1,q1,q2,g3,q6,q8,j3,j4]
             ·rcases splitMultiple53 hgre (by decide) (-455) with j8|j8
              ·exfalso;linarith only[hg,high.eq,wax0,j3,j4,j8]
              ·rcases splitMultiple53 hkpe (by decide) (579) with f2|f2
               ·rcases splitMultiple53 htri (by decide) (453) with j9|j9
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with g1|g1
                 ·rcases splitMultiple53 hgap (by decide) (191) with f5|f5
                  ·linarith only[k3,k8,k5,p1,ut,ay,hg,high.eq,wax1,q1,j2,q2,g3,q6,j4,j9,g1,f5]
                  ·rcases splitMultiple53 htri (by decide) (450) with f0|f0
                   ·rcases splitMultiple53 h.hd (by decide) (128) with j7|j7
                    ·exfalso;linarith only[wax0,j4,j7]
                    ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j3,j7]
                   ·rcases splitMultiple53 hkpe (by decide) (578) with j7|j7
                    ·exfalso;linarith only[high.eq,q0,wax0,j3,f5,f0,j7]
                    ·exfalso;linarith only[k0,hg,high.eq,wax0,j3,f5,j7]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with f5|f5
                  ·exfalso;linarith only[wax0,j4,f5]
                  ·exfalso;linarith only[k0,ya,hg,high.eq,high.w5,wax0,q4,j3,g1,f5]
                ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j4,f2,j9]
               ·exfalso;linarith only[k0,hg,high.eq,wax0,j3,j8,f2]
            ·rcases splitMultiple53 hrp (by decide) (-188) with j4|j4
             ·rcases splitMultiple53 hkpe (by decide) (581) with j8|j8
              ·rcases splitMultiple53 htri (by decide) (459) with f2|f2
               ·rcases splitMultiple53 h.hd (by decide) (128) with j9|j9
                ·exfalso;linarith only[k5,q0,wax0,j2,q2,j3,f2,j9]
                ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j8,j9]
               ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j3,j8,f2]
              ·rcases splitMultiple53 htri (by decide) (462) with f2|f2
               ·rcases splitGap53 h.q.hp (by decide) (837) with j9|j9
                ·exfalso;linarith only[k0,hg,high.eq,wax0,j8,f2,j9]
                ·rcases step53 p (2840) with g1|g1
                 ·rcases splitMultiple53 h.hd (by decide) (128) with f5|f5
                  ·exfalso;linarith only[q0,j4,j9,f5]
                  ·exfalso;linarith only[high.eq,high.w5,q0,wax0,j2,q2,g3,q4,j0,g1,f5]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with f5|f5
                  ·exfalso;linarith only[q0,j4,j9,f5]
                  ·rcases step53 p (2910) with f0|f0
                   ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j0,f5,f0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with j7|j7
                    ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,j8,f0,j7]
                    ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j0,j7]
               ·exfalso;linarith only[k5,high.eq,q0,wax0,j2,q2,j0,j4,f2]
             ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j0,j3,j4]
         ·rcases splitMultiple53 hgre (by decide) (-465) with q9|q9
          ·rcases splitMultiple53 hkpe (by decide) (583) with q8|q8
           ·linarith only[k3,k8,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,q9,q8]
           ·rcases splitMultiple53 htri (by decide) (466) with j3|j3
            ·rcases splitMultiple53 hgap (by decide) (187) with j4|j4
             ·exfalso;linarith only[k0,hg,high.eq,wax0,q8,j3,j4]
             ·rcases splitMultiple53 hwke (by decide) (2384) with j8|j8
              ·exfalso;linarith only[high.eq,q0,wax0,q9,j4,j8]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with f2|f2
               ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,q9,j8,f2]
               ·exfalso;linarith only[k0,ya,high.eq,high.w5,q4,j3,f2]
            ·rcases splitMultiple53 hkpe (by decide) (584) with j4|j4
             ·linarith only[k3,k8,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j3,j4]
             ·rcases splitMultiple53 hgap (by decide) (187) with j8|j8
              ·linarith only[k3,k8,k0,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,q4,j4,j8]
              ·rcases splitMultiple53 hkpe (by decide) (585) with f2|f2
               ·exfalso;linarith only[k5,high.eq,q0,wax0,j2,q2,j3,j8,f2]
               ·rcases splitMultiple53 hgre (by decide) (-467) with j9|j9
                ·rcases splitMultiple53 hwke (by decide) (2389) with g1|g1
                 ·exfalso;linarith only[high.eq,q0,wax0,j8,j9,g1]
                 ·rcases splitMultiple53 hkpe (by decide) (586) with f5|f5
                  ·exfalso;linarith only[k5,high.eq,q0,wax0,j2,q2,j9,g1,f5]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with f0|f0
                   ·linarith only[k3,k8,k0,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,q4,f5,f0]
                   ·rcases splitMultiple53 hrp (by decide) (-190) with j7|j7
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with f1|f1
                     ·rcases splitMultiple53 hgre (by decide) (-470) with f6|f6
                      ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,f0,f1,f6]
                      ·rcases splitMultiple53 hgap (by decide) (190) with f4|f4
                       ·exfalso;linarith only[hg,high.eq,f0,f6,f4]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with f8|f8
                        ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,j9,f0,f8]
                        ·rcases step53 p (2842) with f7|f7
                         ·rcases splitMultiple53 hwke (by decide) (2409) with g8|g8
                          ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f4,f7,g8]
                          ·rcases splitMultiple53 htri (by decide) (468) with g2|g2
                           ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f7,g8,g2]
                           ·rcases splitMultiple53 hwke (by decide) (2411) with g5|g5
                            ·exfalso;linarith only[k0,high.eq,q0,wax0,f4,g2,g5]
                            ·rcases splitMultiple53 h.hd (by decide) (130) with g9|g9
                             ·exfalso;linarith only[high.eq,q0,wax0,f4,g5,g9]
                             ·exfalso;linarith only[k0,ay,high.eq,high.w5,q0,wax0,q2,g3,q4,f1,f7,g9]
                         ·rcases splitMultiple53 h.hd (by decide) (130) with g8|g8
                          ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,j9,f7,g8]
                          ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f6,g8]
                     ·rcases splitMultiple53 hwke (by decide) (2410) with f6|f6
                      ·exfalso;linarith only[k0,ya,high.eq,high.w5,q0,wax0,q4,j7,f1,f6]
                      ·rcases splitMultiple53 hgre (by decide) (-471) with f4|f4
                       ·rcases splitMultiple53 hwke (by decide) (2412) with f8|f8
                        ·exfalso;linarith only[high.eq,q0,wax0,j7,f4,f8]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with f7|f7
                         ·exfalso;linarith only[q0,wax0,j7,f8,f7]
                         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (285) with g8|g8
                          ·rcases splitMultiple53 hgre (by decide) (-475) with g2|g2
                           ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,f7,g8,g2]
                           ·rcases splitMultiple53 hkpe (by decide) (595) with g5|g5
                            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (283) with g9|g9
                             ·rcases splitMultiple53 hgap (by decide) (192) with g6|g6
                              ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,f7,g9,g6]
                              ·exfalso;linarith only[k5,high.eq,q0,wax0,j2,q2,f4,g5,g6]
                             ·rcases step53 p (2852) with g6|g6
                              ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f7,g5,g6]
                              ·rcases step53 k (1809) with g7|g7
                               ·exfalso;linarith only[ya,high.eq,high.w5,q0,wax0,j2,q2,q4,f7,g9,g7]
                               ·rcases splitMultiple53 h.hd (by decide) (131) with y0|y0
                                ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,q0,wax0,wax1,q1,q2,g3,q6,g5,g7,y0]
                                ·exfalso;linarith only[h.q.he.1,ya,ie,high.eq,high.w5,q0,wax0,j2,g5,g9,y0]
                            ·rcases splitMultiple53 hrp (by decide) (-192) with g9|g9
                             ·rcases splitMultiple53 htri (by decide) (474) with g6|g6
                              ·rcases splitGap53 h.q.hp (by decide) (857) with g7|g7
                               ·exfalso;linarith only[k0,hg,high.eq,wax0,g5,g6,g7]
                               ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,g6,g7]
                              ·rcases splitMultiple53 hkpe (by decide) (596) with g7|g7
                               ·exfalso;linarith only[high.eq,q0,wax0,g2,g9,g6,g7]
                               ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,g2,g7]
                             ·exfalso;linarith only[hg,high.eq,f7,g2,g9]
                          ·rcases splitMultiple53 h.hd (by decide) (131) with g2|g2
                           ·rcases splitMultiple53 hgre (by decide) (-476) with g5|g5
                            ·linarith only[k3,k8,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,g2,g5]
                            ·exfalso;linarith only[k0,ya,high.eq,high.w5,q4,g8,g5]
                           ·linarith only[k3,k8,k0,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,g2]
                       ·exfalso;linarith only[k0,ya,high.eq,high.w5,q4,f1,f4]
                    ·linarith only[k3,k8,p1,b7,ut,high.eq,high.w5,q0,wax0,wax1,q1,j2,q2,q6,q4,f0,j7]
                ·rcases splitMultiple53 hgap (by decide) (188) with g1|g1
                 ·exfalso;linarith only[k0,hg,high.eq,wax0,f2,j9,g1]
                 ·rcases splitMultiple53 hwke (by decide) (2393) with f5|f5
                  ·exfalso;linarith only[k0,high.eq,q0,wax0,j3,g1,f5]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with f0|f0
                   ·exfalso;linarith only[high.eq,q0,wax0,j9,f5,f0]
                   ·rcases splitMultiple53 hkpe (by decide) (589) with j7|j7
                    ·exfalso;linarith only[high.eq,q0,wax0,j3,j9,f0,j7]
                    ·rcases splitMultiple53 hgap (by decide) (191) with f1|f1
                     ·exfalso;linarith only[hg,high.eq,j9,f0,f1]
                     ·rcases splitMultiple53 hkpe (by decide) (590) with f6|f6
                      ·exfalso;linarith only[high.eq,q0,wax0,j3,j9,f1,f6]
                      ·rcases splitMultiple53 hgap (by decide) (192) with f4|f4
                       ·exfalso;linarith only[k0,hg,high.eq,wax0,j9,f6,f4]
                       ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j3,f4]
          ·rcases splitGap53 h.q.hp (by decide) (838) with q8|q8
           ·exfalso;linarith only[k0,hg,high.eq,wax0,j0,q9,q8]
           ·rcases splitMultiple53 hgap (by decide) (187) with j3|j3
            ·exfalso;linarith only[q9,q8,j3]
            ·rcases splitMultiple53 hwke (by decide) (2379) with j4|j4
             ·exfalso;linarith only[high.eq,q0,wax0,q8,j3,j4]
             ·rcases splitMultiple53 hkpe (by decide) (583) with j8|j8
              ·rcases step53 p (2814) with f2|f2
               ·rcases splitMultiple53 h.hd (by decide) (128) with j9|j9
                ·exfalso;linarith only[high.eq,q0,wax0,j3,j4,j9]
                ·exfalso;linarith only[high.eq,high.w5,q0,wax0,j2,q2,g3,q4,j8,f2,j9]
               ·rcases splitMultiple53 h.hd (by decide) (128) with j9|j9
                ·exfalso;linarith only[high.eq,q0,wax0,j3,j4,j9]
                ·rcases step53 p (2884) with g1|g1
                 ·linarith only[k3,k8,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j8,j9,g1]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with f5|f5
                  ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,j0,g1,f5]
                  ·linarith only[k3,k8,k0,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,j8,f5]
              ·rcases step53 p (2788) with f2|f2
               ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,q9,j3,f2]
               ·rcases splitMultiple53 h.hd (by decide) (128) with j9|j9
                ·exfalso;linarith only[high.eq,q0,wax0,j3,j4,j9]
                ·rcases splitMultiple53 hgap (by decide) (189) with g1|g1
                 ·exfalso;linarith only[hg,high.eq,q9,j9,g1]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with f5|f5
                  ·rcases splitMultiple53 hgap (by decide) (190) with f0|f0
                   ·linarith only[k3,k8,k5,p1,ut,ay,high.eq,q0,wax0,wax1,q1,j2,q2,g3,q6,j9,f5,f0]
                   ·rcases step53 p (2858) with j7|j7
                    ·rcases splitMultiple53 hwke (by decide) (2389) with f1|f1
                     ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f0,j7,f1]
                     ·rcases splitMultiple53 hgre (by decide) (-460) with f6|f6
                      ·rcases splitMultiple53 hwke (by decide) (2391) with f4|f4
                       ·exfalso;linarith only[high.eq,q0,wax0,f0,f6,f4]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with f8|f8
                        ·exfalso;linarith only[ay,high.eq,high.w5,q0,wax0,j2,q2,g3,j7,f6,f4,f8]
                        ·rcases splitMultiple53 h.hd (by decide) (129) with f7|f7
                         ·exfalso;linarith only[high.eq,q0,wax0,f0,f4,f7]
                         ·exfalso;linarith only[k0,ay,high.eq,high.w5,q0,wax0,q2,g3,q4,f5,j7,f7]
                      ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,j7,f1,f6]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with f1|f1
                     ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,high.w5,q0,wax0,wax1,q1,q2,q6,j8,j7,f1]
                     ·linarith only[k3,k8,k0,p1,ut,ay,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f5,f1]
                  ·rcases step53 p (2832) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2390) with j7|j7
                    ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,g1,f0,j7]
                    ·rcases splitMultiple53 hgre (by decide) (-463) with f1|f1
                     ·rcases splitMultiple53 hwke (by decide) (2392) with f6|f6
                      ·exfalso;linarith only[high.eq,q0,wax0,g1,f1,f6]
                      ·rcases splitMultiple53 h.hd (by decide) (129) with f4|f4
                       ·exfalso;linarith only[high.eq,q0,wax0,g1,f6,f4]
                       ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,q9,f0,f4]
                     ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,f0,j7,f1]
                   ·rcases step53 k (1781) with j7|j7
                    ·exfalso;linarith only[ya,high.eq,high.w5,q0,wax0,j2,q2,q4,j9,f5,j7]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with f1|f1
                     ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,q0,wax0,wax1,q1,q2,g3,q6,g1,j7,f1]
                     ·rcases step53 p (2868) with f6|f6
                      ·exfalso;linarith only[k0,high.eq,high.w5,q0,wax0,q2,g3,q4,q9,f1,f6]
                      ·rcases step53 a (558) with f4|f4
                       ·rcases splitMultiple53 htri (by decide) (464) with f8|f8
                        ·rcases splitMultiple53 hgap (by decide) (192) with f7|f7
                         ·exfalso;linarith only[k5,hg,high.eq,j2,q2,f1,f8,f7]
                         ·linarith only[k3,k8,k0,p1,ut,ya,high.eq,high.w5,q0,wax0,wax1,q1,q2,g3,q6,q4,f5,f7]
                        ·linarith only[k3,k8,k0,k5,p1,ut,high.eq,q0,wax0,wax1,q1,q2,g3,q6,f1,f4,f8]
                       ·exfalso;linarith only[k0,high.eq,high.w5,q4,q9,f4]
        ·exfalso;linarith only[k0,j2,q2,q4]
       ·exfalso;linarith only[k0,p2,j2,q2,q6]
     ·exfalso;linarith only[k0,k5,high.w2,g0,q2,q7]
    ·linarith only[k3,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,q1,j2,f9]
    ·linarith only[k3,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,q1,j2,f9]
   ·rcases se q0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·linarith only[k3,k4,k8,k0,k1,p2,p1,b7,av,hmin,ie,lm,high.eq,high.w2,q0,wax0,j2]
     ·linarith only[k3,k4,k8,k1,k2,k7,p2,p1,ut,hmin,ie,high.eq,q0,wax0,q1,g0,f9]
     ·linarith only[k3,k4,k8,k0,p2,p1,b7,ut,hmin,ie,high.eq,high.w5,q0,wax0,q1,j2,f9]
     ·linarith only[k3,k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,q1,j2,f9]
     ·linarith only[k3,k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,q1,j2,f9]
    ·linarith only[k3,k4,k8,k0,k1,p2,p1,b7,ut,av,hmin,ie,lm,high.eq,high.w2,q0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q0 with q1|⟨q1,j2⟩|q1
   ·linarith only[k4,k8,k0,k1,k7,p2,p1,b8,b5,av,hmin,ie,la,high.eq,q0,j5,q1]
   ·linarith only[k8,k0,k1,k7,p2,p1,b8,b5,av,hmin,ie,la,high.eq,q0,j5,q1,j2]
   ·rcases h.mains60 high with ⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6,o4⟩|⟨q2,q7,f3,j6,o4⟩
    ·rcases h.cash67 with q3|⟨q3,y6⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[k4,k8,k0,k1,p2,p1,b7,av,hmin,ie,lm,high.eq,high.w2,q0,j5,q1,y6]
    ·linarith only[k4,k8,k1,k2,k7,p2,p1,ut,hmin,ie,high.eq,q0,j5,q1,q2,f3,j6]
    ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
     ·linarith only[k4,k8,k0,p2,p1,b7,ut,hmin,high.eq,high.w5,q0,j5,q1,q2,q7,j6,q3]
     ·exfalso;linarith only[k0,k5,high.w2,f3,q3,y6]
    ·linarith only[k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,q1,q2,q7,j6]
    ·linarith only[k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,q1,q2,q7,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q0 with q1|⟨q1,j2,g0⟩|q1
   ·linarith only[k4,k8,k0,k1,k7,p2,p1,b8,b5,av,cm,hmin,ie,la,high.eq,q0,q1]
   ·linarith only[k0,k1,k2,k7,p2,p1,b8,b5,av,cm,hmin,la,high.eq,q0,q1,j2,g0]
   ·linarith only[k4,k8,k0,k1,p2,p1,b7,ut,av,cm,hmin,ie,lm,high.eq,high.w2,q0,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k4,k8,k0,k1,p2,p1,b8,b5,ut,av,cm,hmin,ie,la,high.eq,high.w2,j5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x474taltr5
section ProofsLocalPay72PriceProofG25663x398taltr7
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
theorem pay72PriceProofG25663x398taltr7 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b7:=h.pay.floor;have b8:=h.pay.pos;have b9:=h.q.he.1;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k6:=h.q.hr;have k8:=h.q.hX;have p0:=h.limit;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j1,o0,t3⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
  ·linarith only[k3,h.q.hs,p2,p1,b8,b5,re,un,ue,ezr,kwz,q5,j1,o0,t3]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,hmin,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k4,k8,b9,k1,k2,k6,h.q.ha,p2,p1,b7,hmin,ezr,erz,q5,j1,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·rcases h.cash67 with q3|⟨q3,y6⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,av,hmin,ezr,erz,az,q5,j1,q1,y6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,b5,ut,hmin,ez,ezr,q5,j1,q1,q7]
    ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,ut,hmin,ez,erz,q5,j1,q1,q2,j6]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,q5,j1,q2,j6,q3]
     ·linarith only[b8,k3,k4,k8,k1,k2,k6,p2,p1,p0,b5,hmin,ezr,q5,j1,j6,y6]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,re,ut,hmin,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
    ·linarith only[b8,k3,k4,k8,k1,k2,k6,p2,p1,ut,hmin,erz,q5,j1,q2,f3,j6]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,p0,ut,hmin,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,q5,j1,q2,q3,y6]
     ·linarith only[k3,k4,k8,b9,k1,k2,k6,p2,p1,ut,hmin,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,p0,ut,hmin,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,q5,j1,q2,q3,y6]
     ·linarith only[b8,k3,k4,k8,k1,k2,k6,p2,p1,ut,hmin,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
     ·linarith only[k3,k4,k8,k1,k2,k6,p2,p1,p0,re,ut,hmin,hz.hw,q5,j1,q2,q3]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,hmin,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k4,k8,b9,k1,k2,k6,h.q.ha,p2,p1,b7,hmin,ezr,erz,q5,j1,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,um,hmin,ezr,erz,az,q5,j1,q1,q7]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,b5,ut,hmin,ez,ezr,q5,j1,q1,q7]
    ·linarith only[k3,k4,k8,b9,k1,p2,p1,p0,ut,hmin,ez,erz,q5,j1,q1,q2,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,j1,q1,q2,j6]
    ·linarith only[b8,k3,k4,k8,k1,k2,k6,p2,p1,ut,hmin,erz,q5,j1,q2,f3,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k4,k8,k1,k2,p2,p1,p0,re,ut,hmin,ez,q5,j1,q1,q2,j6]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,hmin,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k4,k8,b9,k1,k2,k6,h.q.ha,p2,p1,b7,hmin,ezr,erz,q5,j1,q7]
   ·linarith only[k3,k4,k8,b9,k1,k2,p2,p1,ut,av,hmin,ezr,erz,az,q5,j1,q1]
  ·linarith only[k3,k4,k8,h.q.he.2,p2,p1,b8,um,ut,uv,uk,hmin,ez,kwz,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b7:=h.pay.floor;have b8:=h.pay.pos;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k8:=h.q.hX;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,o0⟩|⟨q5,j1,o0⟩|⟨q5,j1⟩
  ·rcases hf with q1|q1
   ·by_cases tt:0<T
    ·linarith only[k3,k4,k8,k0,k2,h.q.ha,h.q.hK,p2,h.so,p1,b8,ut,uk,hmin,hg,j1,q1,(h.pay.fixed67 tt)]
    ·linarith only[k3,k4,k8,k0,k1,k2,p2,p1,b7,ut,av,uk,hmin,hg,lf,j1,q1,(le_of_not_gt tt)]
   ·linarith only[k3,k4,k8,k0,k1,k2,h.q.ha,p2,h.so,p1,b8,h.pay.pole.1,av,hmin,hg,q5,j1,q1]
  ·rcases hf with q1|q1
   ·linarith only[k3,k4,k8,k0,k2,p2,h.so,p1,b8,um,ut,uv,hmin,hg,q5,j1,q1]
   ·linarith only[k3,k4,k8,k0,k1,k2,h.q.ha,p2,h.so,p1,b8,h.pay.pole.1,av,hmin,hg,q5,j1,q1]
  ·linarith only[k4,k8,k0,h.q.hi,k2,p2,h.so,p1,b8,ut,uv,cm,hmin,gr,her,q5,o0]
  ·linarith only[k4,k8,k0,k1,k2,p2,p1,b7,um,ut,av,cm,hmin,gr,her,hw,q5,o0]
  ·linarith only[k4,k8,k0,k1,k2,p2,p1,b7,um,ut,av,cm,hmin,gr,her,hw,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b8:=h.pay.pos;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q0|q0
  ·specialize eqn q0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,k2,h.q.ha,p2,h.so,p1,b8,b5,av,hmin,hg,hk,hX,lmu,wax0,wax1,q1]
    ·linarith only[k3,k0,k2,p2,h.so,p1,b8,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,k2,h.q.ha,p2,h.so,p1,b8,b5,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q1]
    ·linarith only[k3,k0,k2,p2,h.so,p1,b8,um,ut,uv,hmin,hg,hk,xmu,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,k0,k1,k2,h.q.ha,p2,h.so,p1,b8,b5,av,hmin,hg,hk,lmu,wax0,wax2,wax3,q1]
    ·linarith only[k3,k0,k2,p2,h.so,p1,b8,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,j2,g0,f9,o3,w9⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·linarith only[k3,h.q.hr,h.q.hs,p2,p1,b8,re,ut,ue,hmin,hk,q0,wax0,wax1,wax2,q1,q2]
     ·rcases h.uCases with q3|⟨q3,y6,o5,g3,o7⟩
      ·linarith only[k3,h.q.hr,h.q.hs,p2,p1,b8,re,ue,hmin,hk,q0,wax0,wax1,wax2,q1,q2,q3]
      ·rcases splitGap53 h.modT (by decide) (1) with q6|q6
       ·rcases step53 r (1) with q4|q4
        ·linarith only[k3,k0,k2,p2,p1,um,hmin,hk,q0,wax0,wax1,wax2,q1,q7,o5,o7,q6,q4]
        ·linarith only[k3,k0,k2,p2,p1,b8,uk,hmin,hk,q0,wax0,wax1,wax2,q1,q7,q3,o5,q4]
       ·linarith only[k3,k2,p2,p1,b8,uk,ur,ue,hmin,hk,q0,wax0,wax1,wax2,q1,q3,q6]
    ·have vr:=hv q1
     linarith only[k3,k0,h.q.hi,p2,p1,b8,b5,hmin,hk,hs,q0,wax0,wax1,wax2,q1,w9,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[k0,k1,k2,h.q.ha,p2,h.so,p1,b8,b5,av,cm,hmin,hk,hX,lmu,xmu,q0,y,q1]
   ·linarith only[k0,k2,p2,p1,b8,ut,uv,uk,ur,ue,cm,hmin,hk,lmu,xmu,q0,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b7:=h.pay.floor;have b8:=h.pay.pos;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k4:=h.q.hL;have k7:=h.q.ha;have k8:=h.q.hX;have p1:=h.cz;have p2:=h.bi;have p4:=h.so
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
  rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
  ·specialize one q0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hmin,hg,hw,high.eq,wax0]
   ·linarith only[k3,k8,k0,k1,k2,p1,b8,b5,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[k3,k4,k8,k0,k1,k2,k7,p2,p1,b8,b5,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[k3,k0,k1,k2,k7,p2,p1,b8,b5,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hgre (by decide) (-101) with q1|q1
    ·rcases splitMultiple53 hkpe (by decide) (334) with q2|q2
     ·linarith only[k3,k4,k0,k1,k2,p2,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
     ·rcases splitMultiple53 hgap (by decide) (309) with q3|q3
      ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,wax2,q2,q3]
      ·rcases splitMultiple53 hkpe (by decide) (335) with q6|q6
       ·exfalso;linarith only[k1,k7,h.b0,p4,ie,q1,q3,q6]
       ·rcases splitMultiple53 hgre (by decide) (-102) with q4|q4
        ·rcases splitMultiple53 hwke (by decide) (2023) with j0|j0
         ·rcases h.uCases with q9|⟨q9,t1,o9,t8,t9⟩
          ·rcases h.vCases with q8|⟨q8,w3,w8,m1,m2,m9⟩
           ·linarith only[k3,k4,k0,k7,p2,p1,b8,b5,hg,la,high.eq,wax0,wax1,wax2,q4,j0,q9,q8]
           ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,b5,hg,high.eq,wax0,wax1,wax2,q3,q9,q8,w3]
          ·linarith only[k3,k4,k0,k1,k2,p2,p4,p1,b8,um,hg,high.eq,wax0,wax1,wax2,q3,t1,o9]
         ·rcases step53 G (2076) with q9|q9
          ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,wax2,j0,q9]
          ·rcases splitMultiple53 hwke (by decide) (2024) with q8|q8
           ·exfalso;linarith only[high.eq,q0,wax0,q4,q9,q8]
           ·rcases splitGap53 h.q.hp (by decide) (726) with j3|j3
            ·exfalso;linarith only[hg,high.eq,wax0,q4,q8,j3]
            ·rcases splitMultiple53 hgap (by decide) (312) with j4|j4
             ·linarith only[k3,k4,k0,k2,p2,p4,p1,b8,ut,av,hg,la,high.eq,wax0,wax1,wax2,j3,j4]
             ·rcases splitMultiple53 hgre (by decide) (-103) with j8|j8
              ·linarith only[k3,k4,k0,k1,k2,k7,p2,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,wax2,j8]
              ·linarith only[k3,k4,k0,k1,k2,k7,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,wax2,j4,j8]
        ·linarith only[k3,k4,k0,k1,k2,k7,p1,b8,b5,av,hg,la,high.eq,wax0,wax1,wax2,q6,q4]
    ·linarith only[k3,k4,k0,k1,k2,k7,p1,b8,b5,av,hmin,hg,la,high.eq,wax0,wax1,wax2,q1]
   ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases splitGap53 h.modT (by decide) (686) with q3|q3
      ·linarith only[b8,k3,k8,k2,p2,p1,b7,av,hmin,ie,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q7,q3]
      ·rcases splitMultiple53 h4 (by decide) (768) with q6|q6
       ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q3,q6]
       ·rcases splitMultiple53 hgap (by decide) (342) with q4|q4
        ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,q6,q4]
        ·rcases splitMultiple53 hwke (by decide) (2224) with j0|j0
         ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,q4,j0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with q9|q9
          ·exfalso;linarith only[k1,k7,ie,lm,high.eq,q0,wax0,q4,j0,q9]
          ·rcases splitMultiple53 hgap (by decide) (343) with q8|q8
           ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,q9,q8]
           ·rcases splitMultiple53 hkpe (by decide) (429) with j3|j3
            ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,q8,j3]
            ·rcases splitMultiple53 hgap (by decide) (344) with j4|j4
             ·rcases h.uCases with j8|⟨j8,x2,m0,x3,x4⟩
              ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,lm,high.eq,q0,wax0,wax1,wax2,q7,j3,j4,j8]
              ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,um,lm,high.eq,q0,wax0,wax1,wax2,q7,q8,m0]
             ·rcases splitMultiple53 hwke (by decide) (2237) with j8|j8
              ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,j4,j8]
              ·rcases splitMultiple53 h.hd (by decide) (129) with f2|f2
               ·exfalso;linarith only[high.eq,q0,wax0,j4,j8,f2]
               ·rcases splitMultiple53 hkpe (by decide) (433) with j9|j9
                ·exfalso;linarith only[h.q.he.1,k1,k7,ie,lm,high.eq,q0,wax0,f2,j9]
                ·rcases splitMultiple53 hgap (by decide) (347) with g1|g1
                 ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,f2,g1]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with f5|f5
                  ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,g1,f5]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with f0|f0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with j7|j7
                    ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,wax0,f0,j7]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with f1|f1
                     ·exfalso;linarith only[q0,wax0,f0,j7,f1]
                     ·rcases splitGap53 h.modT (by decide) (702) with f6|f6
                      ·linarith only[b8,k3,k8,k2,p2,p1,b7,av,ie,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q7,f1,f6]
                      ·rcases splitMultiple53 h4 (by decide) (786) with f4|f4
                       ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,high.w2,q0,wax0,wax1,wax2,f6,f4]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with f8|f8
                        ·exfalso;linarith only[h.q.he.1,k1,k7,ie,lm,high.eq,q0,wax0,f4,f8]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with f7|f7
                         ·exfalso;linarith only[k0,hg,high.eq,wax0,f4,f8,f7]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with g8|g8
                          ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,f7,g8]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with g2|g2
                           ·linarith only[k3,k8,k1,k7,p2,p1,b7,av,ie,high.eq,high.w2,q0,wax0,wax1,wax2,f6,g8,g2]
                           ·rcases splitMultiple53 hgap (by decide) (351) with g5|g5
                            ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,g2,g5]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with g9|g9
                             ·exfalso;linarith only[k1,k2,k7,ie,lm,high.eq,q0,wax0,g5,g9]
                             ·rcases splitMultiple53 hgap (by decide) (352) with g6|g6
                              ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,g9,g6]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with g7|g7
                               ·exfalso;linarith only[k0,k1,k2,k7,lm,high.eq,q0,wax0,g6,g7]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with y0|y0
                                ·exfalso;linarith only[high.eq,q0,wax0,g6,g7,y0]
                                ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q7,y0]
                   ·linarith only[k3,k8,k0,k1,k2,p2,p1,b7,av,lm,high.eq,q0,wax0,wax1,wax2,q7,f5,f0]
    ·rcases step53 p (6773) with q2|q2
     ·linarith only[k3,k8,k1,k2,p2,p1,ut,hmin,high.eq,q0,wax0,wax1,wax2,q1,j2,g0,f9,q2]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q3|q3
      ·linarith only[k3,k8,k0,k2,k7,p2,p1,ut,lm,high.eq,high.w2,q0,wax0,wax1,wax2,q1,q2,q3]
      ·linarith only[k3,k8,k0,k1,k2,p2,p1,ut,high.eq,high.w2,q0,wax0,wax1,wax2,q1,g0,f9,q3]
    ·rcases h.vCases with q2|⟨q2,q7,f3,j6,o4,o6⟩
     ·linarith only[k3,k8,k0,p2,p1,ut,hmin,lm,high.eq,high.w5,q0,wax0,wax1,wax2,q1,j2,f9,q2]
     ·exfalso;linarith only[k0,h.q.hi,high.w2,g0,q2,q7]
    ·linarith only[k3,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,wax2,q1,j2,f9]
    ·linarith only[k3,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,wax1,wax2,q1,j2,f9]
   ·rcases se q0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·rcases h.cash67 with q2|⟨q2,q7⟩
      ·exfalso;linarith only[q1,q2]
      ·linarith only[k3,k4,k8,k0,k1,k2,p2,p1,b7,av,hmin,lm,high.eq,high.w2,q0,wax0,y7,q7]
     ·linarith only[k3,k4,k8,k0,k1,k2,p2,p1,ut,hmin,high.eq,high.w2,q0,wax0,y7,q1,g0,f9]
     ·linarith only[k3,k4,k8,k0,k2,p2,p1,ut,hmin,lm,high.eq,high.w5,q0,wax0,y7,q1,j2,f9]
     ·linarith only[k3,k4,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,y7,q1,j2,f9]
     ·linarith only[k3,k4,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax0,y7,q1,j2,f9]
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·rcases h.cash67 with q2|⟨q2,q7⟩
      ·exfalso;linarith only[q1,q2]
      ·linarith only[k3,k4,k8,k0,k1,k2,p2,p1,b7,av,hmin,lm,high.eq,high.w2,q0,wax1,ge8,q7]
     ·linarith only[k3,k4,k8,k0,k1,k2,p2,p1,ut,hmin,high.eq,high.w2,q0,wax1,ge8,q1,g0,f9]
     ·linarith only[k3,k4,k8,k0,k2,p2,p1,ut,hmin,lm,high.eq,high.w5,q0,wax1,ge8,q1,j2,f9]
     ·linarith only[k3,k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax1,ge8,q1,j2,f9]
     ·linarith only[k3,k4,k8,k0,k1,p2,p1,ut,hmin,ie,lm,high.eq,q0,wax1,ge8,q1,j2,f9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q0 with q1|⟨q1,j2⟩|q1
   ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,b8,b5,av,hmin,la,high.eq,q0,j5,y,q1]
   ·linarith only[k8,k0,k1,k2,k7,p2,p1,b8,b5,av,hmin,la,high.eq,q0,j5,y,q1,j2]
   ·rcases h.mains60 high with ⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6,o4⟩|⟨q2,q7,f3,j6,o4⟩
    ·rcases h.cash67 with q3|⟨q3,y6⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[k4,k8,k0,k1,k2,p2,p1,b7,av,hmin,lm,high.eq,high.w2,q0,j5,y,q1,y6]
    ·rcases splitMultiple53 hrp (by decide) (-684) with q3|q3
     ·rcases splitMultiple53 hkpe (by decide) (726) with q6|q6
      ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q1,q7,q3,q6]
      ·rcases splitMultiple53 hgap (by decide) (684) with q4|q4
       ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,j6,q6,q4]
       ·rcases splitMultiple53 hkpe (by decide) (727) with j0|j0
        ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,q4,j0]
        ·rcases splitMultiple53 hgap (by decide) (685) with q9|q9
         ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,j6,j0,q9]
         ·rcases splitMultiple53 hkpe (by decide) (728) with q8|q8
          ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,q9,q8]
          ·rcases splitMultiple53 hgap (by decide) (686) with j3|j3
           ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,j6,q8,j3]
           ·rcases splitMultiple53 hkpe (by decide) (729) with j4|j4
            ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,j3,j4]
            ·rcases splitMultiple53 hgap (by decide) (687) with j8|j8
             ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,j6,j4,j8]
             ·rcases splitMultiple53 hkpe (by decide) (730) with f2|f2
              ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,j8,f2]
              ·rcases splitMultiple53 hrp (by decide) (-689) with j9|j9
               ·rcases splitMultiple53 hkpe (by decide) (731) with g1|g1
                ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q1,q7,j9,g1]
                ·rcases splitGap53 h.q.hp (by decide) (1376) with f5|f5
                 ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q2,f3,j6,j9,g1,f5]
                 ·rcases splitMultiple53 hgap (by decide) (689) with f0|f0
                  ·linarith only[k4,k8,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,f3,j6,f5,f0]
                  ·rcases splitMultiple53 hwke (by decide) (4221) with j7|j7
                   ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,f0,j7]
                   ·rcases step53 G (4136) with f1|f1
                    ·linarith only[k4,k8,k1,k2,p2,p1,ut,yn,ya,high.eq,q0,j5,y,q2,f3,j6,f0,j7,f1]
                    ·rcases splitMultiple53 hwke (by decide) (4222) with f6|f6
                     ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q1,f1,f6]
                     ·rcases splitGap53 h.q.hp (by decide) (1378) with f4|f4
                      ·exfalso;linarith only[k0,k1,k2,k7,lm,f1,f4]
                      ·rcases splitMultiple53 hgap (by decide) (690) with f8|f8
                       ·linarith only[k4,k8,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,f3,j6,f4,f8]
                       ·rcases splitMultiple53 hwke (by decide) (4227) with f7|f7
                        ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,f8,f7]
                        ·rcases step53 k (2933) with g8|g8
                         ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,f7,g8]
                         ·rcases splitGap53 h.q.hp (by decide) (1380) with g2|g2
                          ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,ut,lm,high.w2,q0,j5,y,q2,j6,g8,g2]
                          ·rcases splitMultiple53 hgap (by decide) (691) with g5|g5
                           ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,j6,g2,g5]
                           ·rcases step53 k (2937) with g9|g9
                            ·exfalso;linarith only[k0,k7,high.eq,q0,q1,q7,g5,g9]
                            ·rcases splitMultiple53 hwke (by decide) (4234) with g6|g6
                             ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,ut,high.eq,q0,j5,y,q2,j6,g5,g9,g6]
                             ·rcases splitGap53 h.q.hp (by decide) (1382) with g7|g7
                              ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,ut,lm,high.w2,q0,j5,y,q2,j6,g6,g7]
                              ·rcases splitMultiple53 hgap (by decide) (692) with y0|y0
                               ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,q7,j6,g7,y0]
                               ·rcases step53 p (3408) with y1|y1
                                ·exfalso;linarith only[k0,k1,k2,high.eq,q0,q1,q7,j6,y0,y1]
                                ·rcases splitMultiple53 hwke (by decide) (4240) with y2|y2
                                 ·rcases splitMultiple53 hb0 (by omega) (11) with y4|y4
                                  ·rcases splitMultiple53 h.hd (by decide) (129) with y5|y5
                                   ·exfalso;linarith only[high.eq,q0,g6,y0,y4,y5]
                                   ·exfalso;linarith only[k0,k1,k2,k7,lm,q0,q1,y2,y5]
                                  ·exfalso;linarith only[hmin,g7,y2,y4]
                                 ·rcases splitGap53 h.q.hp (by decide) (1384) with y4|y4
                                  ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,ut,lm,high.w2,q0,j5,y,q2,j6,y2,y4]
                                  ·rcases splitMultiple53 hgap (by decide) (693) with y5|y5
                                   ·linarith only[k4,k8,k2,p2,p1,ut,ie,high.eq,q0,j5,y,q1,q2,f3,j6,y1,y4,y5]
                                   ·rcases step53 p (3413) with y8|y8
                                    ·exfalso;linarith only[k0,k1,k2,high.eq,q0,q1,q7,j6,y5,y8]
                                    ·rcases splitMultiple53 hwke (by decide) (4246) with y9|y9
                                     ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,ut,lm,high.w2,q0,j5,y,q2,y5,y8,y9]
                                     ·rcases splitMultiple53 h.hd (by decide) (130) with o2|o2
                                      ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q2,q7,j6,y5,y9,o2]
                                      ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,high.w2,q0,j5,y,q1,q2,f3,j6,o2]
               ·linarith only[k4,k8,k0,k1,k2,p2,p1,ut,high.eq,q0,j5,y,q1,q2,f3,j6,f2,j9]
     ·linarith only[k4,k8,k1,k2,p2,p1,ut,hmin,high.eq,q0,j5,y,q1,q2,q7,f3,j6,q3]
    ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
     ·linarith only[k4,k8,k0,p2,p1,ut,hmin,lm,high.eq,high.w5,q0,j5,y,q1,q2,q7,j6,q3]
     ·exfalso;linarith only[k0,h.q.hi,high.w2,f3,q3,y6]
    ·linarith only[k4,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,y,q1,q2,q7,j6]
    ·linarith only[k4,k8,k1,k2,p2,p1,ut,hmin,ie,lm,high.eq,q0,j5,y,q1,q2,q7,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q0 with q1|⟨q1,j2,g0⟩|q1
   ·linarith only[k4,k8,k0,k1,k2,k7,p2,p1,b8,b5,av,cm,hmin,la,high.eq,q0,y,q1]
   ·linarith only[k0,k1,k2,k7,p2,p1,b8,b5,av,cm,hmin,la,high.eq,q0,y,q1,j2,g0]
   ·linarith only[k4,k8,k0,k1,k2,p2,p1,b5,b7,av,cm,hmin,lm,high.eq,high.w2,q0,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k4,k8,k0,k1,k2,k7,p2,p1,b8,b5,b7,av,hmin,lm,high.w2,q0,j5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x398taltr7
section ProofsLocalPay71PriceProofG25663x354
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
theorem pay71PriceProofG25663x354:MixRules62 .skip 256 ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b7:=h.pay.floor;have b9:=h.q.he.1;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k6:=h.q.hr;have k8:=h.q.hX;have p0:=h.limit;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j1,o0,t3⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
  ·linarith only[k3,b9,h.q.hi,k6,p2,h.so,p1,h.pay.pos,h.pay.pole.1,un,ezr,q5,o0,t3]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,b7,av,ezr,erz,q5,j1,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·rcases h.cash67 with q3|⟨q3,y6⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[k3,k8,k1,k2,p2,p1,um,ezr,erz,az,hz.hw,q5,j1,q1,y6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,q7]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k8,b9,k6,p2,p1,h.pay.pole.1,un,ezr,erz,q5,j1,f3,j6,q3]
     ·rcases step53 p (351) with q6|q6
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·exfalso;linarith only[b9,k1,k2,p0,hz.hw,q5,q3,q6,q4]
       ·linarith only[k3,k8,b9,k1,p2,p1,b7,ut,ez,erz,az,q5,j1,q2,q4]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
       ·linarith only[k3,k8,b9,k1,p2,p1,p0,ut,ez,erz,q5,j1,q2,q3,q4]
       ·linarith only[k3,k8,b9,p2,p1,b7,ut,ez,erz,az,q5,j1,q2,q6,q4]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,erz,q5,j1,q2,y6]
     ·linarith only[k3,k8,b9,k1,k2,p2,p1,ut,erz,az,q5,j1,q2,f3,q3]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,hz.hw,q5,j1,q2,q3]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,erz,q5,j1,q2,q3]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,b9,k1,k2,p2,p1,ut,erz,az,q5,j1,q2,f3,j6]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,y6⟩|q3|q3|q3
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q7,q3]
     ·linarith only[k3,k8,b9,k1,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6,q3]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,hz.hw,q5,j1,q2,y6]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,ut,hz.hw,q5,j1,q2,j6,q3]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,hz.hw,q5,j1,q2,q3]
     ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,p0,ut,hz.hw,q5,j1,q2,q3]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k8,b9,k1,k2,k6,p2,p1,b7,av,ezr,erz,q5,j1,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·linarith only[k3,k8,b9,k1,p2,p1,um,ez,ezr,erz,az,q5,j1,q1,q7]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,q7]
    ·linarith only[k3,k8,b9,k1,k2,p2,p1,b7,ut,erz,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,b9,k1,k2,p2,p1,ut,erz,az,q5,j1,q2,f3,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
  ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
   ·exfalso;linarith only[b9,k1,k2,h.b0,h.so,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[k3,k8,b9,k1,k6,p2,p1,b7,av,ez,ezr,erz,q5,j1,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩|⟨q2,q7,f3,j6⟩
    ·linarith only[k3,k8,b9,k1,p2,p1,um,ez,ezr,erz,az,q5,j1,q1,q7]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,q7]
    ·linarith only[k3,k8,b9,k1,k2,p2,p1,b7,ut,erz,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,b9,k1,k2,p2,p1,ut,erz,az,q5,j1,q2,f3,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
    ·linarith only[k3,k8,k1,k2,k6,p2,p1,p0,ut,ez,q5,j1,q1,q2,j6]
  ·linarith only[k3,k8,b9,p2,p1,h.pay.pos,um,ut,uv,uk,ez,kwz,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b7:=h.pay.floor;have b8:=h.pay.pos;have b9:=h.q.he.1;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k7:=h.q.ha;have k8:=h.q.hX;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,o0⟩|⟨q5,j1,o0⟩|⟨q5,j1⟩
  ·rcases h.fix with q1|⟨q1,j2,g0⟩
   ·rcases hf with q2|q2
    ·rcases step53 p (10189) with q3|q3
     ·rcases step53 w (-2566) with q6|q6
      ·exfalso;linarith only[k1,k2,k7,h.q.hK,b7,ie,q3,q6]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q4|q4
       ·linarith only[k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,cm,ie,j1,q1,q2,q6,q4]
       ·linarith only[k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,cm,hg,ie,j1,q1,q2,q4]
     ·rcases h.bucket hg with q6|⟨q6,y3⟩|⟨q6,y3⟩|⟨q6,y3⟩
      ·rcases step53 w (-2566) with q4|q4
       ·rcases step53 r (511) with j0|j0
        ·rcases step53 p (10193) with q9|q9
         ·exfalso;linarith only[k1,k2,h.q.hK,uk,lf,q1,q4,j0,q9]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with q8|q8
          ·linarith only[k3,k8,k1,k2,h.q.hK,p2,p1,ut,ie,lf,j1,q1,q6,j0,q8]
          ·linarith only[k3,k8,k1,k2,p2,p1,ut,hg,ie,lf,j1,q1,q2,q4,q8]
        ·linarith only[k3,k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,ie,lf,j1,q1,q6,j0]
       ·rcases h.vCases with j0|⟨j0,m3,m4,x0,x1,x8⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
         ·linarith only[k3,k8,k2,h.q.hK,p2,p1,ut,ie,j1,q1,q3,q6,q4,j0,q9]
         ·linarith only[k3,k8,k2,h.q.hK,p2,p1,ut,hg,ie,j1,q1,q2,q3,j0,q9]
        ·linarith only[k3,k8,k2,p2,p1,b7,uk,hg,ie,lf,j1,q1,q2,j0,m3,x8]
      ·linarith only[k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,ie,lf,j1,q1,q2,q6,y3]
      ·linarith only[k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,ie,lf,j1,q1,q2,q6,y3]
      ·linarith only[k8,k1,k2,k7,h.q.hK,p2,p1,b7,ut,ie,lf,j1,q1,q2,q6,y3]
    ·linarith only[k8,b9,h.q.hi,k7,p2,h.so,p1,b8,ut,cm,hg,ie,q5,j1,q1,q2]
   ·rcases hf with q2|q2
    ·linarith only[k8,k1,k2,h.q.hK,p2,p1,b8,b7,av,uk,cm,hg,ie,j1,g0,q2]
    ·linarith only[k8,b9,k7,p2,h.so,p1,b8,av,cm,hg,ie,q5,j1,q1,j2,q2]
  ·rcases hf with q1|q1
   ·linarith only[k8,k2,p2,h.so,p1,b8,um,ut,uv,cm,hg,ie,q5,j1,q1]
   ·linarith only[k8,b9,h.q.hi,k7,p2,h.so,p1,b8,h.pay.pole.1,av,cm,hg,ie,q5,j1,q1]
  ·linarith only[k8,b9,h.q.hi,p2,p1,b8,ut,uv,cm,hg,ie,ef,gr,q5,o0]
  ·linarith only[k8,k1,k2,p2,p1,b7,um,ut,av,cm,ie,gr,her,hw,q5,o0]
  ·linarith only[k8,k1,k2,p2,p1,b7,um,ut,av,cm,ie,gr,her,hw,q5,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b8:=h.pay.pos;have b9:=h.q.he.1;have k1:=h.q.hv.1;have k3:=h.q.hc;have p1:=h.cz;have p2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q0|q0
  ·specialize eqn q0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[k3,b9,k1,h.q.ha,p2,p1,b8,b5,av,hg,ie,hk,hs,hX,wax0,wax1,q1]
    ·linarith only[k3,h.q.hv.2,p2,h.so,p1,b8,um,ut,uv,hg,ie,hk,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,b9,k1,h.q.ha,p2,p1,b8,b5,av,hg,ie,hk,hs,wax0,wax2,wax3,q1]
    ·linarith only[k3,h.q.hv.2,p2,h.so,p1,b8,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[k3,b9,k1,h.q.ha,p2,p1,b8,b5,av,hg,ie,hk,hs,wax0,wax2,wax3,q1]
    ·linarith only[k3,h.q.hv.2,p2,h.so,p1,b8,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,q1]
   ·linarith only[k3,b9,h.q.hi,p2,p1,b8,b5,ur,ie,hk,hs,rv,q0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[b9,k1,h.q.ha,p2,p1,b8,b5,av,cm,ie,hk,hs,hX,xmu,q0,y,q1]
   ·linarith only[h.q.hi,p2,p1,b8,un,ut,ur,cm,ie,hk,hs,rv,xmu,q0,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b5:=h.pay.pole.1;have b7:=h.pay.floor;have b8:=h.pay.pos;have b9:=h.q.he.1;have k0:=h.q.he.2;have k1:=h.q.hv.1;have k2:=h.q.hv.2;have k3:=h.q.hc;have k5:=h.q.hi;have k7:=h.q.ha;have k8:=h.q.hX;have p1:=h.cz;have p2:=h.bi;have p4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
  ·have extra:=mainY q0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hg,hw,high.eq,wax0]
   ·linarith only[k3,k8,k1,k7,p4,p1,b8,b5,av,hg,ie,la,hw,high.eq,wax0,wax2]
   ·rcases step53 r (230) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (114) with q2|q2
     ·exfalso;linarith only[k0,k1,k2,k7,h.b0,p4,hg,high.eq,wax0,q2]
     ·exfalso;linarith only[k1,k7,h.b0,p4,hg,ie,high.eq,wax0,q1,q2]
    ·rcases h.uCases with q2|⟨q2,q7,f3,j6,o4⟩
     ·rcases h.vCases with q3|⟨q3,y6,o5,g3,o7,t4⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q6|q6
       ·linarith only[k3,k8,k5,p2,p4,p1,b8,b5,q0,wax0,wax1,q1,q2,q3,q6]
       ·linarith only[k3,k8,b9,k5,p2,p4,p1,b8,b5,q0,wax0,wax1,q2,q3,q6]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q6|q6
       ·exfalso;linarith only[k0,hg,high.eq,wax0,y6,g3,q6]
       ·linarith only[k3,k8,k5,p2,p1,b5,b7,ie,high.eq,q0,wax0,wax1,q2,q3,y6,q6]
     ·linarith only[k3,k8,b9,p2,p4,p1,b8,um,uv,hg,ie,high.eq,wax0,wax1,q7,f3]
   ·rcases splitGap53 h.q.hp (by decide) (102) with q1|q1
    ·rcases step53 k (153) with q2|q2
     ·rcases step53 r (204) with q3|q3
      ·exfalso;linarith only[k1,k2,k7,h.b0,p4,hg,high.eq,wax0,q3]
      ·linarith only[k3,k1,k2,p1,b8,ut,av,hg,la,high.eq,wax0,wax2,wax3,q1,q2,q3]
     ·linarith only[k3,k0,k5,p2,p1,b8,b5,un,av,hg,high.eq,wax0,wax2,wax3,q1,q2]
    ·rcases h.uCases with q2|⟨q2,q7,f3,j6,o4⟩
     ·linarith only[k3,b9,k5,p2,p4,p1,b8,b5,ie,q0,wax0,wax2,wax3,q1,q2]
     ·linarith only[k3,b9,p2,p4,p1,b8,um,uv,hg,ie,high.eq,wax0,wax2,wax3,q7,f3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q1|q1
    ·linarith only[k3,k1,k7,p2,p1,b8,b5,av,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.uCases with q2|⟨q2,q7,f3,j6,o4⟩
     ·linarith only[k3,b9,k5,p2,p4,p1,b8,b5,ie,q0,wax0,wax1,wax2,q1,q2]
     ·linarith only[k3,b9,p2,p4,p1,b8,um,uv,hg,ie,high.eq,wax0,wax1,wax2,q7,f3]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·rcases h.cash67 with q2|⟨q2,q7⟩
      ·exfalso;linarith only[q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (84) with q3|q3
       ·exfalso;linarith only[k0,k1,k2,k7,hg,lm,q3]
       ·rcases h.uCases with q6|⟨q6,y3,t0,t6,t7⟩
        ·rcases splitGap53 h.modT (by decide) (215) with q4|q4
         ·rcases step53 w (341) with j0|j0
          ·linarith only[k3,k8,k5,k7,p2,p1,av,hg,ie,high.eq,wax0,y7,q7,q6,q4,j0]
          ·rcases step53 e (0) with q9|q9
           ·rcases step53 T (853) with q8|q8
            ·linarith only[k3,k8,b9,k5,p2,p1,ie,lm,high.eq,q0,wax0,y7,q7,q6,j0,q8]
            ·linarith only[k3,k8,k1,p2,p1,b7,ie,lm,high.eq,q0,wax0,y7,q6,j0,q9,q8]
           ·linarith only[k3,k8,k2,p2,p1,lm,high.eq,high.w2,q0,wax0,y7,q7,q3,q6,q4,q9]
         ·rcases step53 a (0) with j0|j0
          ·rcases step53 r (170) with q9|q9
           ·exfalso;linarith only[k1,k7,hg,ie,lm,q3,q9]
           ·linarith only[k3,k8,p2,p1,b7,un,av,ie,high.eq,q0,wax0,y7,q7,q4,j0,q9]
          ·rcases splitGap53 h.modT (by decide) (216) with q9|q9
           ·rcases step53 e (0) with q8|q8
            ·linarith only[k3,k8,k1,p2,p1,b7,ie,lm,high.eq,q0,wax0,y7,q6,q4,j0,q8]
            ·rcases h.vCases with j3|⟨j3,w0,w1,w6,t5,w7⟩
             ·linarith only[k3,k8,p2,p1,ie,lm,high.eq,q0,wax0,y7,q7,q3,q6,q9,q8,j3]
             ·exfalso;linarith only[un,q4,t5]
           ·rcases step53 k (276) with q8|q8
            ·exfalso;linarith only[k1,k2,ie,lm,high.eq,q0,wax0,q8]
            ·rcases h.vCases with j3|⟨j3,w0,w1,w6,t5,w7⟩
             ·rcases step53 p (789) with j4|j4
              ·rcases step53 T (868) with j8|j8
               ·rcases step53 a (1) with f2|f2
                ·exfalso;linarith only[k1,b7,un,ie,high.eq,q0,eq7,q7,q8,j4,j8,f2]
                ·linarith only[k3,k8,p2,p1,b7,hg,ie,high.eq,eq7,y7,q7,q6,q9,q8,j3,f2]
               ·rcases splitGap53 h.modT (by decide) (217) with f2|f2
                ·exfalso;linarith only[q6,j8,f2]
                ·linarith only[k3,k8,k1,k2,p2,p1,b7,hg,ie,high.eq,eq7,y7,q6,j0,q8,f2]
              ·rcases step53 e (0) with j8|j8
               ·linarith only[k3,k8,k1,p2,p1,b7,ie,lm,high.eq,q0,wax0,y7,q6,j0,q9,j8]
               ·rcases step53 b (0) with f2|f2
                ·linarith only[k3,k8,p1,b7,high.eq,q0,eq7,y7,q7,q3,q6,q9,q8,j3,j8,f2]
                ·linarith only[k3,k8,p2,p1,q0,eq7,y7,q7,q3,q6,j0,q8,j3,j4,j8,f2]
             ·exfalso;linarith only[un,q9,t5]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
         ·exfalso;linarith only[k0,k1,k2,hg,lm,t0,q4]
         ·rcases splitGap53 h.modT (by decide) (213) with j0|j0
          ·rcases step53 p (817) with q9|q9
           ·rcases step53 k (277) with q8|q8
            ·exfalso;linarith only[k1,ie,lm,high.eq,high.w5,q0,wax0,q7,q6,j0,q9,q8]
            ·linarith only[k3,k8,b9,k5,p2,p1,uv,high.eq,q0,eq7,y7,q7,q6,j0,q9,q8]
           ·rcases step53 k (277) with q8|q8
            ·linarith only[k3,k8,k1,p2,p1,um,ie,high.eq,high.w5,q0,wax0,y7,q7,q4,j0,q8]
            ·linarith only[k3,k8,b9,k5,p2,p1,uv,high.eq,q0,eq7,y7,q7,q6,t0,j0,q8]
          ·rcases step53 a (3) with q9|q9
           ·rcases step53 k (277) with q8|q8
            ·exfalso;linarith only[k1,ie,lm,high.eq,q0,wax0,q4,q9,q8]
            ·linarith only[k3,k8,b9,p2,p1,b7,uv,ie,high.eq,q0,eq7,y7,q7,q6,t0,q8]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
            ·exfalso;linarith only[ay,q9,q8]
            ·rcases step53 r (172) with j3|j3
             ·exfalso;linarith only[k1,hg,ie,lm,q4,q9,j3]
             ·linarith only[k3,k8,k1,k2,p2,p1,b7,um,ie,high.eq,high.w5,q0,wax0,y7,q7,j3]
     ·linarith only[k3,k8,k0,k7,p2,p1,ut,ie,high.eq,high.w2,q0,wax0,y7,q1,j2,f9]
     ·linarith only[k3,k8,k0,p2,p1,ut,ie,lm,high.eq,high.w5,q0,wax0,y7,q1,j2,f9]
     ·linarith only[k3,k8,k1,k2,p2,p1,ut,ie,lm,high.eq,q0,wax0,y7,q1,j2,f9]
     ·linarith only[k3,k8,k0,k1,p2,p1,ut,ie,lm,high.eq,q0,wax0,y7,q1,j2,f9]
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9⟩|⟨q1,j2,g0,f9,o3⟩|⟨q1,j2,g0,f9,o3⟩
     ·rcases h.cash67 with q2|⟨q2,q7⟩
      ·exfalso;linarith only[q1,q2]
      ·linarith only[k3,k8,k1,k2,p2,p1,b7,av,ie,lm,high.eq,high.w2,q0,wax1,ge8,q7]
     ·linarith only[k3,k8,k1,k2,p2,p1,ut,ie,high.eq,high.w2,q0,wax1,ge8,q1,g0,f9]
     ·linarith only[k3,k8,k0,p2,p1,ut,ie,lm,high.eq,high.w5,q0,wax1,ge8,q1,j2,f9]
     ·linarith only[k3,k8,k1,k2,p2,p1,ut,ie,lm,high.eq,q0,wax1,ge8,q1,j2,f9]
     ·linarith only[k3,k8,k0,k1,p2,p1,ut,ie,lm,high.eq,q0,wax1,ge8,q1,j2,f9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,k1,k2,p2,p1,b8,b5,b7,av,ie,lm,high.eq,high.w2,q0,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q0 with q1|⟨q1,j2,g0⟩|q1
   ·linarith only[k8,b9,k5,k7,p2,p4,p1,b8,b5,av,ie,high.eq,q0,j5,y,q1]
   ·linarith only[b9,p2,p1,b8,b5,un,av,ie,lm,high.eq,high.w2,q0,j5,y,q1,g0]
   ·linarith only[k8,k1,k2,p2,p1,b5,b7,av,ie,lm,high.eq,high.w2,q0,j5,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[k8,k1,k2,p2,p1,b8,b5,b7,av,cm,ie,lm,high.eq,high.w2,j5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x354
